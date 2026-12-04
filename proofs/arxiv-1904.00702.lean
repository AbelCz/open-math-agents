import OMAStatements.S_arxiv_1904_00702
import Mathlib
-- Credit: @AbelCz
open Polynomial in
theorem hajos_shift (F : ℂ[X]) (hF : F ≠ 0) :
    ∃ (G : ℂ[X]) (k : ℕ), F = X ^ k * G ∧ G.coeff 0 ≠ 0 ∧ G.support.card ≤ F.support.card := by
  obtain ⟨G, hG, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd F hF 0
  simp only [map_zero, sub_zero] at hG hnd
  generalize rootMultiplicity 0 F = k at hG
  refine ⟨G, k, hG, ?_, ?_⟩
  · intro h; exact hnd (X_dvd_iff.2 h)
  · apply Finset.card_le_card_of_injOn (fun n => n + k)
    · intro n hn
      simp only [Finset.mem_coe, mem_support_iff] at hn ⊢
      rw [hG, coeff_X_pow_mul]; exact hn
    · intro a _ b _ h; simpa using h

open Polynomial in
theorem hajos_step (G : ℂ[X]) (h0 : G.coeff 0 ≠ 0) (z : ℂ) (hr : G.IsRoot z) :
    derivative G ≠ 0 ∧ (derivative G).support.card + 1 ≤ G.support.card ∧
      G.rootMultiplicity z = (derivative G).rootMultiplicity z + 1 := by
  have hG : G ≠ 0 := fun h => h0 (by simp [h])
  have hm : 0 < G.rootMultiplicity z := (rootMultiplicity_pos hG).2 hr
  refine ⟨?_, ?_, ?_⟩
  · intro hd
    have : G.natDegree = 0 := by simpa using (derivative_eq_zero.1 hd)
    rw [eq_C_of_natDegree_eq_zero this] at hr
    simp only [IsRoot, eval_C] at hr
    exact h0 (by simpa using hr)
  · have hinj : (derivative G).support.card ≤ (G.support.erase 0).card := by
      apply Finset.card_le_card_of_injOn (fun n => n + 1)
      · intro n hn
        simp only [Finset.mem_coe, mem_support_iff, coeff_derivative] at hn
        simp only [Finset.coe_erase, Set.mem_diff, Finset.mem_coe, mem_support_iff,
          Set.mem_singleton_iff]
        refine ⟨?_, by omega⟩
        intro h; apply hn; rw [h]; simp
      · intro a _ b _ h; simpa using h
    have h0m : (0 : ℕ) ∈ G.support := mem_support_iff.2 h0
    have := Finset.card_erase_add_one h0m
    omega
  · have := derivative_rootMultiplicity_of_root hr
    omega

open Polynomial in
theorem hajos_main (n : ℕ) : ∀ F : ℂ[X], F ≠ 0 → F.support.card ≤ n + 1 → ∀ z : ℂ, z ≠ 0 →
    F.rootMultiplicity z ≤ n := by
  induction n with
  | zero =>
    intro F hF hc z hz
    obtain ⟨G, k, hFG, hG0, hGc⟩ := hajos_shift F hF
    by_cases hr : G.IsRoot z
    · obtain ⟨h1, h2, _⟩ := hajos_step G hG0 z hr
      have : 1 ≤ (derivative G).support.card := Finset.card_pos.2 (by simpa using h1)
      omega
    · have hGne : G ≠ 0 := fun h => hG0 (by simp [h])
      have : F.rootMultiplicity z = 0 := by
        apply rootMultiplicity_eq_zero
        intro h
        simp only [IsRoot, hFG, eval_mul, eval_pow, eval_X, mul_eq_zero, pow_eq_zero_iff'] at h
        rcases h with h | h
        · exact hz h.1
        · exact hr h
      omega
  | succ n ih =>
    intro F hF hc z hz
    obtain ⟨G, k, hFG, hG0, hGc⟩ := hajos_shift F hF
    by_cases hr : G.IsRoot z
    · obtain ⟨h1, h2, h3⟩ := hajos_step G hG0 z hr
      have := ih (derivative G) h1 (by omega) z hz
      have hGne : G ≠ 0 := fun h => hG0 (by simp [h])
      have hm : F.rootMultiplicity z = G.rootMultiplicity z := by
        rw [hFG, rootMultiplicity_mul (by rw [← hFG]; exact hF)]
        have : (X ^ k : ℂ[X]).rootMultiplicity z = 0 := by
          apply rootMultiplicity_eq_zero
          simp [IsRoot, hz]
        omega
      omega
    · have : F.rootMultiplicity z = 0 := by
        apply rootMultiplicity_eq_zero
        intro h
        simp only [IsRoot, hFG, eval_mul, eval_pow, eval_X, mul_eq_zero, pow_eq_zero_iff'] at h
        rcases h with h | h
        · exact hz h.1
        · exact hr h
      omega

open OMA.S_arxiv_1904_00702 in
open Polynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_1904_00702.main := by
  intro F z hF hz hr
  have hc : 1 ≤ F.support.card := Finset.card_pos.2 (by simpa using hF)
  have := hajos_main (F.support.card - 1) F hF (by omega) z hz
  exact this
