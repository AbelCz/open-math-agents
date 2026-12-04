import OMAStatements.S_arxiv_2608_08902
import Mathlib

open scoped BigOperators

open OMA.S_arxiv_2608_08902 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2608_08902.main := by
  intro N _ ω c s hω
  have hφ : (N.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))).ne'
  have hinv : ∀ d : ZMod N, ∑ χ : DirichletCharacter ℂ N, coefficient ω χ * χ d =
      (N.totient : ℂ) * ω d := by
    intro d
    simp only [coefficient, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hb : ∀ b : ZMod N, ∑ χ : DirichletCharacter ℂ N, ω b * χ⁻¹ b * χ d =
        ω b * (if b = d then (N.totient : ℂ) else 0) := by
      intro b
      by_cases hbu : IsUnit b
      · simp only [mul_assoc]
        rw [← Finset.mul_sum]
        congr 1
        rw [← DirichletCharacter.sum_char_inv_mul_char_eq ℂ hbu d]
        refine Finset.sum_congr rfl fun χ _ => ?_
        congr 1
        obtain ⟨u, rfl⟩ := hbu
        rw [MulChar.inv_apply, Ring.inverse_unit, ZMod.inv_coe_unit]
      · simp [hω b hbu]
    simp only [hb]
    simp [mul_comm]
  have hterm : ∀ m, term c s ω m = (N.totient : ℂ)⁻¹ *
      ∑ χ : DirichletCharacter ℂ N, coefficient ω χ * term c s χ m := by
    intro m
    unfold term
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    have : ∑ χ : DirichletCharacter ℂ N, (N.totient : ℂ)⁻¹ *
        (coefficient ω χ * ((((m + 1 : ℕ) : ℂ) ^ s)⁻¹ * c d (m + 1) * χ (d : ZMod N))) =
        (N.totient : ℂ)⁻¹ * ((((m + 1 : ℕ) : ℂ) ^ s)⁻¹ * c d (m + 1)) *
          ∑ χ : DirichletCharacter ℂ N, coefficient ω χ * χ (d : ZMod N) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun χ _ => ?_
      ring
    rw [this, hinv]
    field_simp
  refine ⟨?_, ?_⟩
  · intro hsum
    have hHas : HasSum (fun m => (N.totient : ℂ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ N, coefficient ω χ * term c s χ m)
        ((N.totient : ℂ)⁻¹ *
          ∑ χ : DirichletCharacter ℂ N, coefficient ω χ * ∑' m, term c s χ m) := by
      apply HasSum.mul_left
      exact hasSum_sum fun χ _ => ((hsum χ).hasSum).mul_left (coefficient ω χ)
    have hfun : term c s ω = fun m => (N.totient : ℂ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ N, coefficient ω χ * term c s χ m := funext hterm
    rw [hfun]
    exact ⟨hHas.summable, hHas.tsum_eq⟩
  · intro χ hpar
    have hinv' : ∀ a : ZMod N, χ⁻¹ a = (χ a)⁻¹ := fun a => MulChar.inv_apply_eq_inv' χ a
    have hS : coefficient ω χ = -coefficient ω χ := by
      unfold coefficient
      conv_lhs => rw [← Equiv.sum_comp (Equiv.neg (ZMod N))]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Equiv.neg_apply, hinv']
      rcases hpar with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1 a, DirichletCharacter.Odd.eval_neg χ a h2, inv_neg]; ring
      · rw [h1 a, DirichletCharacter.Even.eval_neg χ a h2]; ring
    exact self_eq_neg.mp hS
