#!/usr/bin/env python3
"""Summarize merger logs offline.

Usage: python3 tools/merger_report.py vlog.txt [merger_out.txt|status.txt]
Inputs can be full logs or the tails published on merger-state. Times are UTC
clock times, with relative day prefixes after midnight; analyze one run at a
time. Counts are observed in the supplied logs, not a repository-wide rate.
"""

import argparse
from collections import Counter, defaultdict
import math
from pathlib import Path
import re

CLOCK = re.compile(r"^(\d{2}):(\d{2}):(\d{2})(?=\s)")
VERDICT = re.compile(
    r"\s+#(?P<pr>[1-9]\d*) run (?P<run>\S+): \d+s\s"
    r".*?\bTphases=(?P<phases>.*?)\s*exit (?P<exit>\d+)"
    r"(?:\s+(?P<result>.*))?$"
)
PHASE = re.compile(r"([a-z_][a-z_0-9]*)=(\d+)")
GROUP = re.compile(
    r"\bgroup commit: ([1-9]\d*) merges "
    r"fetch=(\d*\.?\d+)s build=(\d*\.?\d+)s push=(\d*\.?\d+)s\b"
)
OCCUPANCY = re.compile(r"\bbusy (\d+|\?)/([1-9]\d*)\s*$")
HOUR = 3600
DAY = 24 * HOUR


def timed_lines(lines):
    """Unwrap midnight without treating short concurrent logging disorder as rollover."""
    latest = None
    for line in lines:
        line = line.rstrip()
        match = CLOCK.match(line)
        if match is None:
            continue
        hh, mm, ss = map(int, match.groups())
        if hh >= 24 or mm >= 60 or ss >= 60:
            continue
        now = hh * HOUR + mm * 60 + ss
        if latest is not None:
            now += latest // DAY * DAY
            if now - latest > DAY // 2:
                now -= DAY
            elif latest - now > DAY // 2:
                now += DAY
        latest = now if latest is None else max(latest, now)
        yield now, line[match.end():]


def phase_durations(phase_text):
    pairs = [PHASE.fullmatch(field) for field in phase_text.split()]
    if not pairs or None in pairs or pairs[-1][1] != "end":
        return None
    previous = 0
    durations = {}
    for pair in pairs:
        name, elapsed = pair[1], int(pair[2])
        if elapsed < previous or name in durations:
            return None
        durations[name] = elapsed - previous
        previous = elapsed
    return durations, previous


def parse_verdicts(lines):
    timings = defaultdict(list)
    groups = []
    merges = {}
    seen = set()
    malformed = 0
    observed = []
    for now, line in timed_lines(lines):
        observed.append(now)
        if "Tphases=" not in line:
            continue  # Ignore chatter and unprefixed worker-log copies.
        verdict = VERDICT.fullmatch(line)
        parsed = phase_durations(verdict["phases"]) if verdict else None
        if parsed is None:
            malformed += 1
            continue
        if (now, line) in seen:
            continue
        seen.add((now, line))
        pr = int(verdict["pr"])
        durations, total = parsed
        for name, seconds in durations.items():
            timings[name].append(seconds)
        timings["total"].append(total)
        result = verdict["result"] or ""
        merged = verdict["exit"] == "0" and "merged" in durations and (
            result == "merged by git" or result == "ACCEPTED" or not result
        )
        if merged:
            merges[pr] = min(now, merges.get(pr, now))
        if "group commit:" in line:
            group = GROUP.search(line)
            if group is None:
                malformed += 1
                continue
            groups.append(int(group[1]))
            for phase, seconds in zip(("fetch", "build", "push"), group.groups()[1:]):
                # Group phases already contain individual durations, unlike Tphases.
                timings[f"group.{phase}"].append(float(seconds))
    return timings, merges, observed, groups, malformed


def parse_occupancy(lines):
    samples, malformed = {}, 0
    for now, line in timed_lines(lines):
        if not line.startswith(" budget ") or ", busy " not in line:
            continue
        match = OCCUPANCY.search(line)
        if match is None or match[1] == "?":
            malformed += 1
            continue
        # A cap can drop below the number of in-flight workers.
        samples[now] = (int(match[1]), int(match[2]))
    return sorted(samples.items()), malformed


def percentile(values, percent):
    ordered = sorted(values)
    return ordered[math.ceil(len(ordered) * percent / 100) - 1]


def clock_label(seconds):
    day, seconds = divmod(seconds, DAY)
    hh, seconds = divmod(seconds, HOUR)
    mm, ss = divmod(seconds, 60)
    prefix = f"day{day:+d} " if day else ""
    return f"{prefix}{hh:02d}:{mm:02d}:{ss:02d}"


def report(verdict_log, occupancy_log=()):
    timings, merges, observed, groups, bad_verdict = parse_verdicts(verdict_log)
    occupancy, bad_occupancy = parse_occupancy(occupancy_log)
    output = [
        "Phase durations (seconds; p50/p95 are nearest rank; includes failed attempts)",
        "phase                         samples        p50        p95",
    ]
    for name, values in sorted(timings.items()):
        p50, p95 = (percentile(values, p) for p in (50, 95))
        output.append(f"{name:28} {len(values):8d} {p50:10.3f} {p95:10.3f}")
    if not timings:
        output.append("(no valid verdict timings)")
    output += ["", "Busy slots over time (UTC clock; relative day within supplied occupancy log)"]
    output.extend(f"{clock_label(now)}  {busy}/{cap}" for now, (busy, cap) in occupancy)
    if not occupancy:
        output.append("(no valid occupancy samples)")
    output += ["", "Observed merged PRs by UTC clock hour (deduplicated; not extrapolated)"]
    if observed:
        first, last = min(observed), max(observed)
        counts = Counter(now // HOUR for now in merges.values())
        for hour in range(first // HOUR, last // HOUR + 1):
            start = hour * HOUR
            partial = " (partial window)" if first > start or last < start + HOUR else ""
            output.append(f"{clock_label(start)}  {counts[hour]}{partial}")
        output.append(f"Verdict-log timestamps: {clock_label(first)} to {clock_label(last)}")
    else:
        output.append("(no valid timestamps)")
    output += [
        f"Individual merge evidence: {len(merges)} distinct PRs.",
        f"Group observations: {len(groups)} batches, {sum(groups)} reported merges "
        "(not added to the PR counts; grouped PRs already appear in worker verdicts).",
        "Counts reflect only captured successful verdicts; missing or truncated logs can undercount.",
        f"Skipped malformed timing/occupancy rows: {bad_verdict}/{bad_occupancy}",
    ]
    return "\n".join(output)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("verdict_log", type=Path)
    parser.add_argument("occupancy_log", type=Path, nargs="?")
    args = parser.parse_args()
    try:
        with args.verdict_log.open(encoding="utf-8", errors="replace") as log:
            if args.occupancy_log is None:
                print(report(log))
            else:
                with args.occupancy_log.open(encoding="utf-8", errors="replace") as occupancy:
                    print(report(log, occupancy))
    except OSError as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
