import OMAStatements.S_mo_347176
import Mathlib

namespace OMA.P_mo_347176
open OMA.S_mo_347176

abbrev E := EuclideanSpace ℝ (Fin 6)

/-- The plane spanned by the two normal vectors of the witness subspace. -/
noncomputable def W : Submodule ℝ E := Submodule.span ℝ {(!₂[0,-1,-1,-1,1,0] : E), (!₂[-1,-1,-1,-2,0,-1] : E)}

lemma finrank_pair_le (a b : E) : Module.finrank ℝ (Submodule.span ℝ ({a, b} : Set E)) ≤ 2 := by
  classical
  have h := finrank_span_finset_le_card (R := ℝ) ({a, b} : Finset E)
  simp only [Finset.coe_insert, Finset.coe_singleton] at h
  exact h.trans Finset.card_le_two

lemma sup_ne (i j : Fin 4) (h : i ≠ j) : planes i ⊔ planes j ⊔ W = ⊤ := by
  rw [← Submodule.orthogonal_eq_bot_iff, ← Submodule.inf_orthogonal, ← Submodule.inf_orthogonal, Submodule.eq_bot_iff]
  rintro x ⟨⟨h1, h2⟩, h3⟩
  simp only [SetLike.mem_coe, Submodule.mem_orthogonal, Submodule.mem_span_pair, W] at h3
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | skip
  all_goals
    simp [planes, Submodule.mem_orthogonal, Submodule.mem_span_pair] at h1 h2
    have a := h1 _ 1 0 rfl; have b := h1 _ 0 1 rfl; have c := h2 _ 1 0 rfl
    have d := h2 _ 0 1 rfl; have e := h3 _ ⟨1, 0, rfl⟩; have f := h3 _ ⟨0, 1, rfl⟩
    simp [PiLp.inner_apply, Fin.sum_univ_six] at a b c d e f
    ext m
    fin_cases m <;> simp <;> linarith

end OMA.P_mo_347176

open OMA.S_mo_347176 OMA.P_mo_347176 in
theorem OMA.solution : type_of% @OMA.S_mo_347176.main := by
  have hW : Module.finrank ℝ W ≤ 2 := finrank_pair_le _ _
  have h6 : Module.finrank ℝ E = 6 := by simp
  have hsum := Submodule.finrank_add_finrank_orthogonal W
  have hge : 6 ≤ 2 + 2 + Module.finrank ℝ W := by
    have h1 := Submodule.finrank_add_le_finrank_add_finrank (planes 0 ⊔ planes 1) W
    have h2 := Submodule.finrank_add_le_finrank_add_finrank (planes 0) (planes 1)
    have h2b := h2.trans (add_le_add (finrank_pair_le _ _) (finrank_pair_le _ _))
    rw [sup_ne 0 1 (by decide), finrank_top, h6] at h1
    exact h1.trans (Nat.add_le_add_right h2b _)
  have hW2 : Module.finrank ℝ W = 2 :=
    le_antisymm hW (Nat.le_of_add_le_add_left (show 2 + 2 + 2 ≤ 2 + 2 + _ from hge))
  have h24 : 2 + Module.finrank ℝ Wᗮ = 2 + 4 :=
    (congrArg (fun t => t + Module.finrank ℝ Wᗮ) hW2).symm.trans (hsum.trans h6)
  have h4 : Module.finrank ℝ Wᗮ = 4 := Nat.add_left_cancel h24
  refine ⟨fun z => z, fun z => -z, Wᗮ, differentiable_id, differentiable_id.neg, h4, ?_, ?_⟩
  · intro i j hij
    rw [Submodule.orthogonal_orthogonal]
    exact sup_ne i j hij
  · intro z a b hmem
    rw [Submodule.mem_orthogonal] at hmem
    have h1 := hmem (!₂[0,-1,-1,-1,1,0] : E) (Submodule.subset_span (by simp))
    have h2 := hmem (!₂[-1,-1,-1,-2,0,-1] : E) (Submodule.subset_span (by simp))
    simp [PiLp.inner_apply, Fin.sum_univ_six, Complex.exp_re, Complex.exp_im, a, b] at h1 h2
    have hp : 0 < Real.exp z.re + Real.exp (-z.re) := by positivity
    have hc : (Real.exp z.re + Real.exp (-z.re)) * Real.cos z.im = 0 := by linarith
    have hs : (Real.exp z.re + Real.exp (-z.re)) * Real.sin z.im = 0 := by linarith
    have hc0 : Real.cos z.im = 0 := by
      rcases mul_eq_zero.1 hc with h | h
      · linarith
      · exact h
    have hs0 : Real.sin z.im = 0 := by
      rcases mul_eq_zero.1 hs with h | h
      · linarith
      · exact h
    have := Real.sin_sq_add_cos_sq z.im
    rw [hc0, hs0] at this
    norm_num at this
