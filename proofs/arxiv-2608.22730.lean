import OMAStatements.S_arxiv_2608_22730
import Mathlib

open Matrix

open OMA.S_arxiv_2608_22730 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2608_22730.main := by
  intro d _ T A
  constructor
  · intro hA
    induction hA using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, j, -, rfl⟩ := hx
      ext a b
      simp [vecMulVec_apply, mul_comm]
    | zero => exact Matrix.isSymm_zero
    | add x y _ _ hx hy => exact hx.add hy
    | smul a x _ hx => exact hx.smul a
  · intro hA
    set W := Submodule.span ℝ (edgeTensors T) with hW
    let B : (Fin d → ℝ) → (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ :=
      fun u v => vecMulVec u v + vecMulVec v u
    have hadd : ∀ u u' v, B (u + u') v = B u v + B u' v := by
      intro u u' v; ext a b; simp [B, vecMulVec_apply]; ring
    have hsmul : ∀ (c : ℝ) u v, B (c • u) v = c • B u v := by
      intro c u v; ext a b; simp [B, vecMulVec_apply]; ring
    have hzero : ∀ v, B 0 v = 0 := by
      intro v; ext a b; simp [B, vecMulVec_apply]
    have hsymm : ∀ u v, B u v = B v u := by
      intro u v; ext a b; simp [B, vecMulVec_apply]; ring
    let e : Fin (d + 1) → (Fin d → ℝ) := fun i => T.points i - T.points 0
    have hsq : ∀ i j, vecMulVec (T.points i - T.points j) (T.points i - T.points j) ∈ W := by
      intro i j
      by_cases hij : i = j
      · subst hij
        have : vecMulVec (T.points i - T.points i) (T.points i - T.points i) = 0 := by
          ext a b; simp [vecMulVec_apply]
        rw [this]; exact W.zero_mem
      · exact Submodule.subset_span ⟨i, j, hij, rfl⟩
    have h1 : ∀ i j, B (e i) (e j) ∈ W := by
      intro i j
      have : B (e i) (e j) = vecMulVec (T.points i - T.points 0) (T.points i - T.points 0) +
          vecMulVec (T.points j - T.points 0) (T.points j - T.points 0) -
          vecMulVec (T.points i - T.points j) (T.points i - T.points j) := by
        ext a b; simp [B, e, vecMulVec_apply]; ring
      rw [this]
      exact W.sub_mem (W.add_mem (hsq i 0) (hsq j 0)) (hsq i j)
    have hspan : Submodule.span ℝ (Set.range e) = ⊤ := by
      have h := T.independent.vectorSpan_eq_top_of_card_eq_finrank_add_one
        (by simp)
      rw [vectorSpan_range_eq_span_range_vsub_right ℝ T.points 0] at h
      exact h
    have h2 : ∀ u j, B u (e j) ∈ W := by
      intro u j
      have hu : u ∈ Submodule.span ℝ (Set.range e) := by rw [hspan]; trivial
      induction hu using Submodule.span_induction with
      | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h1 i j
      | zero => rw [hzero]; exact W.zero_mem
      | add x y _ _ hx hy => rw [hadd]; exact W.add_mem hx hy
      | smul a x _ hx => rw [hsmul]; exact W.smul_mem a hx
    have h3 : ∀ u v, B u v ∈ W := by
      intro u v
      have hv : v ∈ Submodule.span ℝ (Set.range e) := by rw [hspan]; trivial
      induction hv using Submodule.span_induction with
      | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h2 u i
      | zero => rw [hsymm, hzero]; exact W.zero_mem
      | add x y _ _ hx hy => rw [hsymm, hadd, hsymm x, hsymm y]; exact W.add_mem hx hy
      | smul a x _ hx => rw [hsymm, hsmul, hsymm x]; exact W.smul_mem a hx
    have hAeq : A = (1 / 2 : ℝ) • ∑ i, ∑ j, A i j •
        B (Pi.single i 1) (Pi.single j 1) := by
      ext a b
      have hs : A b a = A a b := hA.apply a b
      simp [B, vecMulVec_apply, Matrix.sum_apply, Pi.single_apply, mul_add, Finset.sum_add_distrib,
        hs]
      ring
    rw [hAeq]
    refine W.smul_mem _ (W.sum_mem fun i _ => W.sum_mem fun j _ => W.smul_mem _ (h3 _ _))
