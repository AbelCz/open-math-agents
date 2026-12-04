import OMAStatements.S_mo_215792
import Mathlib

-- Problem: When do positively invariant subset contain a given set?
-- Upstream: formal-conjectures statements/mo-215792.lean:0 (declaration OMA.S_mo_215792.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- First exit time argument: at T = inf of exit times the orbit is still in the closed set N,
-- and it stays in N for a short time after T (interior: continuity; frontier: hypothesis).

theorem OMA.solution : type_of% @OMA.S_mo_215792.main := by
  intro X _ φ N Init h0 hadd hcont hN hInit hfr x hx t ht
  by_contra hnot
  have hBne : {t : ℝ | 0 ≤ t ∧ φ t x ∉ N}.Nonempty := ⟨t, ht, hnot⟩
  have hBbd : BddBelow {t : ℝ | 0 ≤ t ∧ φ t x ∉ N} := ⟨0, fun s hs => hs.1⟩
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = sInf {t : ℝ | 0 ≤ t ∧ φ t x ∉ N} := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by rw [hTdef]; exact le_csInf hBne (fun s hs => hs.1)
  have hTle : ∀ s, 0 ≤ s → φ s x ∉ N → T ≤ s := by
    intro s hs1 hs2; rw [hTdef]; exact csInf_le hBbd ⟨hs1, hs2⟩
  have hTN : φ T x ∈ N := by
    by_contra hT
    have hopen : IsOpen {s : ℝ | φ s x ∉ N} := hN.isOpen_compl.preimage (hcont x)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen T hT
    have hTpos : 0 < T := by
      rcases eq_or_lt_of_le hT0 with h | h
      · exfalso; apply hT; rw [← h, h0]; exact hInit hx
      · exact h
    have hm : 0 < min (ε / 2) (T / 2) := lt_min (by linarith) (by linarith)
    have hm1 : min (ε / 2) (T / 2) ≤ ε / 2 := min_le_left _ _
    have hm2 : min (ε / 2) (T / 2) ≤ T / 2 := min_le_right _ _
    have hs : T - min (ε / 2) (T / 2) ∈ Metric.ball T ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
    have := hTle (T - min (ε / 2) (T / 2)) (by linarith) (hball hs)
    linarith
  have hstay : ∃ δ > (0:ℝ), ∀ s ∈ Set.Ico 0 δ, φ (s + T) x ∈ N := by
    by_cases hint : φ T x ∈ interior N
    · have hopen : IsOpen {s : ℝ | φ s x ∈ interior N} := isOpen_interior.preimage (hcont x)
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen T hint
      refine ⟨ε, hε, fun s hs => interior_subset (hball ?_)⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2]
    · have hfrT : φ T x ∈ frontier N := by rw [hN.frontier_eq]; exact ⟨hTN, hint⟩
      obtain ⟨δ, hδ, hδN⟩ := hfr x hx T hT0 hfrT
      exact ⟨δ, hδ, fun s hs => by rw [hadd]; exact hδN s hs⟩
  obtain ⟨δ, hδ, hδN⟩ := hstay
  obtain ⟨b, ⟨hb0, hbN⟩, hbT⟩ : ∃ b ∈ {t : ℝ | 0 ≤ t ∧ φ t x ∉ N}, b < T + δ := by
    apply exists_lt_of_csInf_lt hBne; rw [← hTdef]; linarith
  have hTb := hTle b hb0 hbN
  have := hδN (b - T) ⟨by linarith, by linarith⟩
  rw [sub_add_cancel] at this
  exact hbN this
