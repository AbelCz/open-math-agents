import OMAStatements.S_mo_248921
import Mathlib

-- Problem: Properties of the optimal decomposition for the $K$-functional between $\ell_1$ and $\ell_2$
-- Upstream: formal-conjectures statements/mo-248921.lean:0 (declaration OMA.S_mo_248921.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.Sol248921

open OMA.S_mo_248921

lemma l1_le {n : ℕ} (v : Fin n → ℝ) : l1 v ≤ Real.sqrt n * l2 v := by
  unfold l1 l2
  rw [← Real.sqrt_mul (Nat.cast_nonneg n)]
  apply Real.le_sqrt_of_sq_le
  have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := fun i => |v i|)
  simpa [sq_abs] using h

lemma l1_add {n : ℕ} (u v : Fin n → ℝ) : l1 (u + v) ≤ l1 u + l1 v := by
  unfold l1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ => abs_add_le (u i) (v i))

lemma l2_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ l2 v := Real.sqrt_nonneg _

lemma l2_zero {n : ℕ} : l2 (0 : Fin n → ℝ) = 0 := by
  unfold l2; simp

lemma eq_zero_of_l2 {n : ℕ} (v : Fin n → ℝ) (h : l2 v = 0) : v = 0 := by
  unfold l2 at h
  have h0 : ∑ i, (v i)^2 = 0 :=
    le_antisymm (Real.sqrt_eq_zero'.mp h) (Finset.sum_nonneg (fun i _ => sq_nonneg (v i)))
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (v i))).mp h0
  funext i
  have := h1 i (Finset.mem_univ i)
  simpa using this

lemma l1_const {n : ℕ} (a : Fin n → ℝ) (δ : ℝ) (h : ∀ i, δ ≤ a i) (h0 : 0 ≤ δ) :
    l1 (a - fun _ => δ) = l1 a - n * δ := by
  unfold l1
  have e1 : ∀ i : Fin n, |a i - δ| = a i - δ := fun i =>
    abs_of_nonneg (by linarith [h i])
  have e2 : ∀ i, |a i| = a i := fun i => abs_of_nonneg (by linarith [h i])
  simp only [Pi.sub_apply, e1, e2, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

lemma l2_const {n : ℕ} (δ : ℝ) (h0 : 0 ≤ δ) :
    l2 (fun _ : Fin n => δ) = Real.sqrt n * δ := by
  unfold l2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq h0]

end OMA.Sol248921

open OMA.S_mo_248921 OMA.Sol248921 in
theorem OMA.solution : type_of% @OMA.S_mo_248921.main := by
  intro n a u v t _ _ ht hopt
  obtain ⟨huv, hw⟩ := hopt
  have h1 : 0 ≤ l1 a - (l1 u + t * l2 v) := by
    have := hw 0
    rw [sub_zero, l2_zero] at this
    linarith
  have h2 : l1 a - (l1 u + t * l2 v) ≤ (Real.sqrt n - t) * l2 v := by
    have := l1_add u v
    rw [huv] at this
    have := l1_le v
    linarith
  have hy := l2_nonneg v
  refine ⟨⟨h1, h2⟩, ?_, ?_⟩
  · intro δ hδ hδa
    have := hw (fun _ => δ)
    rw [l1_const a δ hδa hδ, l2_const δ hδ] at this
    have hs : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
    nlinarith
  · intro hlt
    have hy0 : l2 v = 0 := by nlinarith
    have hv := eq_zero_of_l2 v hy0
    refine ⟨?_, hy0⟩
    rw [← huv, hv, add_zero]
