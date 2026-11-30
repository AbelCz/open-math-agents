"""Run with: python3 -m unittest discover -s tests -p test_merger_report.py."""

from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from tools import merger_report as report


VERDICTS = """14:00:01 #10 run b10-123456abc123.3: 21s group commit: 2 merges fetch=.5s build=1.1s push=4.2s builder=group slot=3 requests=2 Tphases=pr=0 refs=5 decide=6 premerge=7 merged=20 end=21exit 0 merged by git
14:00:02 #11 run 46435721935.1: 22s Tphases=pr=1 refs=6 decide=7 merged=20 end=21exit 0
14:00:03 #12 run b12-abcdef123456.3: 18s Tphases=pr=0 refs=5 decide=7 lint=8 end=18exit 0 REJECTED
14:00:04 #13 run b13-abcdef123456.3: 7s Tphases=pr=0 refs=3 decide=4 end=7exit 0 ACCEPTED
14:00:05 #14 run b14-abcdef123456.3: 7s Tphases=pr=0 refs=3 end=7exit 0 already on main
14:00:06 #15 run b15-abcdef123456.3: 7s Tphases=pr=0 refs=3 end=7exit 1
    Tphases=pr=0 refs=3 end=7
14:00:07 #16 run b16-abcdef123456.3: 2s Tphases=pr=3 refs=2 end=2exit 0 merged by git
14:00:08 #17 run b17-abcdef123456.3: 12s Tphases=pr=0 refs=3 merged=10 end=12exit 0 ACCEPTED
14:00:09 #10 run b10-999999abc123.3: 22s Tphases=pr=0 refs=8 decide=9 merged=20 end=22exit 0 merged by git
"""

OCCUPANCY = """14:00:02 budget (App token, limit 15000): core 12908, graphql 9990, queue 31627, busy 24/54
14:00:03 budget pace: 85 calls/min, 26 min to reset, slots allowed 54
14:00:04 budget (App token, limit 15000): core 12907, graphql 9990, queue 31628, busy ?/54
14:00:06 budget (App token, limit 15000): core 12906, graphql 9990, queue 31629, busy 54/53
"""


class MergerReportTests(unittest.TestCase):
    def test_merge_evidence_and_group_do_not_double_count(self):
        rows = VERDICTS.splitlines()
        phases, merges, _, groups, malformed = report.parse_verdicts(rows + rows[:1])
        self.assertEqual(merges, {10: 50401, 11: 50402, 17: 50408})
        self.assertEqual(groups, [2])
        self.assertEqual(phases["group.fetch"], [0.5])
        self.assertEqual(phases["premerge"], [1])
        self.assertEqual(phases["merged"], [13, 13, 7, 11])
        self.assertEqual(malformed, 1)

    def test_timing_delta_and_nearest_rank(self):
        self.assertEqual(report.phase_durations("pr=1 refs=6 end=7"), (
            {"pr": 1, "refs": 5, "end": 1}, 7))
        self.assertIsNone(report.phase_durations("pr=1 pr=2 end=4"))
        self.assertIsNone(report.phase_durations("pr=1 refs=2"))
        self.assertIsNone(report.phase_durations("pr=1 refs=? end=4"))
        self.assertEqual(report.percentile(list(range(1, 21)), 50), 10)
        self.assertEqual(report.percentile(list(range(1, 21)), 95), 19)

    def test_occupancy_and_partial_window(self):
        samples, bad = report.parse_occupancy(OCCUPANCY.splitlines())
        self.assertEqual(samples, [(50402, (24, 54)), (50406, (54, 53))])
        self.assertEqual(bad, 1)
        result = report.report(VERDICTS.splitlines(), OCCUPANCY.splitlines())
        self.assertIn("14:00:00  3 (partial window)", result)
        self.assertIn("14:00:02  24/54", result)

    def test_midnight_and_concurrent_log_disorder(self):
        lines = ["23:59:58 a", "00:00:01 b", "23:59:59 c", "00:00:02 d"]
        self.assertEqual([t for t, _ in report.timed_lines(lines)],
                         [86398, 86401, 86399, 86402])

    def test_cli(self):
        script = Path(report.__file__)
        with tempfile.TemporaryDirectory() as tmp:
            vlog, slots = (Path(tmp) / basename for basename in ("vlog.txt", "status.txt"))
            vlog.write_text(VERDICTS, encoding="utf-8")
            slots.write_text(OCCUPANCY, encoding="utf-8")
            result = subprocess.run([sys.executable, str(script), str(vlog), str(slots)],
                                    check=True, capture_output=True, text=True)
            self.assertIn("14:00:00  3 (partial window)", result.stdout)
            self.assertIn("Group observations: 1 batches, 2 reported merges", result.stdout)


if __name__ == "__main__":
    unittest.main()
