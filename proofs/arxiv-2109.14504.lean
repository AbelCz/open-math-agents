import OMAStatements.S_arxiv_2109_14504
import Mathlib

open scoped NNReal ENNReal

open OMA.S_arxiv_2109_14504 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2109_14504.main := by
  classical
  intro m n K N q CK CX hCK hCX hsymm hadd hq0 hhom htri
  have hneg : ∀ x, q (-x) = q x := by
    intro x
    have := hhom (-1) x
    simpa using this
  constructor
  · unfold recoveryError
    refine le_iInf fun φ => ?_
    set S : ℝ≥0∞ := ⨆ (x : V m) (_ : x ∈ K), (q (x - φ (N x)) : ℝ≥0∞) with hS
    rw [ENNReal.inv_mul_le_iff (by exact_mod_cast hCX.ne') ENNReal.coe_ne_top]
    unfold sectionRadius
    refine iSup₂_le fun x hx => ?_
    obtain ⟨hxK, hxN⟩ := hx
    have hNx : N x = 0 := hxN
    have hA : (q (x - φ 0) : ℝ≥0∞) ≤ S := by
      have := le_iSup₂ (f := fun (x : V m) (_ : x ∈ K) => (q (x - φ (N x)) : ℝ≥0∞)) x hxK
      simpa [hNx] using this
    have hB : (q (x + φ 0) : ℝ≥0∞) ≤ S := by
      have := le_iSup₂ (f := fun (x : V m) (_ : x ∈ K) => (q (x - φ (N x)) : ℝ≥0∞)) (-x)
        (hsymm x hxK)
      have e : q (-x - φ (N (-x))) = q (x + φ 0) := by
        rw [map_neg, hNx, neg_zero, ← hneg]
        congr 1
        abel
      rw [← e]
      exact this
    have h2 : (2 : ℝ≥0) * q x ≤ CX * (q (x - φ 0) + q (x + φ 0)) := by
      have e1 : q ((2 : ℝ) • x) = 2 * q x := by
        rw [hhom]; simp
      have e2 : (2 : ℝ) • x = (x - φ 0) + (x + φ 0) := by
        rw [two_smul]; abel
      rw [← e1, e2]
      exact htri _ _
    have h3 : (2 : ℝ≥0∞) * (q x : ℝ≥0∞) ≤ 2 * ((CX : ℝ≥0∞) * S) := by
      calc (2 : ℝ≥0∞) * (q x : ℝ≥0∞) = (((2 : ℝ≥0) * q x : ℝ≥0) : ℝ≥0∞) := by push_cast; rfl
        _ ≤ ((CX * (q (x - φ 0) + q (x + φ 0)) : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast h2
        _ = (CX : ℝ≥0∞) * ((q (x - φ 0) : ℝ≥0∞) + (q (x + φ 0) : ℝ≥0∞)) := by push_cast; rfl
        _ ≤ (CX : ℝ≥0∞) * (S + S) := by gcongr
        _ = 2 * ((CX : ℝ≥0∞) * S) := by ring
    have h4 : (2 : ℝ≥0∞)⁻¹ * (2 * (q x : ℝ≥0∞)) ≤ 2⁻¹ * (2 * ((CX : ℝ≥0∞) * S)) := by gcongr
    rwa [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul,
      one_mul] at h4
  · unfold recoveryError
    let φ : V n → V m := fun y => if h : ∃ x' ∈ K, N x' = y then h.choose else 0
    refine (iInf_le _ φ).trans ?_
    refine iSup₂_le fun x hxK => ?_
    have hex : ∃ x' ∈ K, N x' = N x := ⟨x, hxK, rfl⟩
    have hφ : φ (N x) = hex.choose := dif_pos hex
    obtain ⟨hx'K, hx'N⟩ := hex.choose_spec
    rw [hφ]
    set x' := hex.choose with hx'
    obtain ⟨z, hzK, hz⟩ := hadd x hxK (-x') (hsymm x' hx'K)
    have hCK0 : (CK : ℝ) ≠ 0 := by
      have : (2 : ℝ) ≤ CK := by exact_mod_cast hCK
      linarith
    have hNz : N z = 0 := by
      have h1 : N (x + -x') = (CK : ℝ) • N z := by rw [hz, map_smul]
      rw [map_add, map_neg, hx'N, add_neg_cancel] at h1
      exact (smul_eq_zero.mp h1.symm).resolve_left hCK0
    have e : q (x - x') = CK * q z := by
      rw [sub_eq_add_neg, hz, hhom]
      congr 1
      ext
      simp
    rw [e]
    have hz' : (q z : ℝ≥0∞) ≤ sectionRadius K N q :=
      le_iSup₂ (f := fun (x : V m) (_ : x ∈ K ∩ (N.ker : Set (V m))) => (q x : ℝ≥0∞)) z
        ⟨hzK, hNz⟩
    push_cast
    gcongr
