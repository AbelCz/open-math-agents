import OMAStatements.S_arxiv_1804_08475
import Mathlib

private lemma grp_aux {P : Type*} [Group P] (A L M At Lt Mt Ls : P)
    (h1 : M * Lt = Ls * M) (h : At * (M⁻¹ * L * M) = (M⁻¹ * L * M) * At) :
    A * L * M * (At * Lt * Mt) = A * (M * At * M⁻¹) * (L * Ls) * (M * Mt) := by
  have e : Ls = M * Lt * M⁻¹ := eq_mul_inv_of_mul_eq h1.symm
  subst e
  symm
  calc A * (M * At * M⁻¹) * (L * (M * Lt * M⁻¹)) * (M * Mt)
      = A * M * (At * (M⁻¹ * L * M)) * Lt * Mt := by group
    _ = A * M * ((M⁻¹ * L * M) * At) * Lt * Mt := by rw [h]
    _ = A * L * M * (At * Lt * Mt) := by group

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_08475.main := by
  intro Γ G Y _ _ σ μ l hcompat c a hcomm
  have hFF : ∀ s t, (a s * l (c s) * μ s) * (a t * l (c t) * μ t) =
      a s * (μ s * a t * (μ s)⁻¹) * l (c s * σ s (c t)) * μ (s * t) := by
    intro s t
    rw [map_mul, map_mul]
    have h := grp_aux (a s) (l (c s)) (μ s) (a t) (l (c t)) (μ t) (l (σ s (c t)))
      (hcompat s (c t)) (by
        have h2 := hcompat s ((σ s).symm (c s))
        rw [MulEquiv.apply_symm_apply] at h2
        have h3 : (μ s)⁻¹ * l (c s) * μ s = l ((σ s).symm (c s)) := by
          rw [mul_assoc, ← h2]; group
        rw [h3]
        exact (hcomm t _).eq)
    rw [h]
  have key : ∀ s t, (a (s * t) * l (c (s * t)) * μ (s * t) =
      (a s * l (c s) * μ s) * (a t * l (c t) * μ t)) ↔
      a s * (μ s * a t * (μ s)⁻¹) *
        l (c s * σ s (c t) * (c (s * t))⁻¹) * (a (s * t))⁻¹ = 1 := by
    intro s t
    rw [hFF, map_mul (f := l) (c s * σ s (c t)), map_inv]
    generalize a s * (μ s * a t * (μ s)⁻¹) = P
    generalize l (c s * σ s (c t)) = X
    generalize l (c (s * t)) = U
    generalize a (s * t) = Q
    generalize μ (s * t) = W
    constructor
    · intro h
      have h' : Q * U = P * X := mul_right_cancel h
      have : P * (X * U⁻¹) * Q⁻¹ = (P * X) * U⁻¹ * Q⁻¹ := by group
      rw [this, ← h']
      group
    · intro h
      have h' : P * X = Q * U := by
        have : P * X = (P * (X * U⁻¹) * Q⁻¹) * (Q * U) := by group
        rw [this, h, one_mul]
      rw [h']
  constructor
  · rintro ⟨μ₀, h⟩ s t
    rw [← key, ← h, ← h, ← h, map_mul]
  · intro h
    exact ⟨MonoidHom.mk' (fun s => a s * l (c s) * μ s) (fun s t => (key s t).mpr (h s t)),
      fun s => rfl⟩
