import OMAStatements.S_arxiv_2409_15691
import Mathlib

open OMA.S_arxiv_2409_15691 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2409_15691.main) := by
  intro h
  have h1 := h 1 (fun _ => 0) (fun _ _ _ => le_rfl) (fun _ => 1)
  have e0 : ∀ j : ℕ, MvPolynomial.eval (fun _ : Fin (1 + 1) => (1 : ℚ))
      (MvPolynomial.esymm (Fin (1 + 1)) ℚ j) = (Nat.choose 2 j : ℚ) := by
    intro j
    simp [MvPolynomial.esymm]
  have m1 : ∀ e : Fin (1 + 1) → ℕ, m e (fun _ => (1 : ℚ)) =
      ((Finset.univ.image (fun σ : Equiv.Perm (Fin (1 + 1)) => e ∘ ⇑σ)).card : ℚ) := by
    intro e
    simp [m]
  have c0 : (Finset.univ.image (fun σ : Equiv.Perm (Fin (1 + 1)) =>
      (Fin.cons 0 (fun _ : Fin 1 => 0) : Fin (1 + 1) → ℕ) ∘ ⇑σ)).card = 1 := by decide
  have c1 : (Finset.univ.image (fun σ : Equiv.Perm (Fin (1 + 1)) =>
      (Fin.cons 1 (fun _ : Fin 1 => 0) : Fin (1 + 1) → ℕ) ∘ ⇑σ)).card = 2 := by decide
  have c2 : (Finset.univ.image (fun σ : Equiv.Perm (Fin (1 + 1)) =>
      (Fin.cons 2 (fun _ : Fin 1 => 0) : Fin (1 + 1) → ℕ) ∘ ⇑σ)).card = 2 := by decide
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h1
  simp only [e0, m1, c0, c1, c2] at h1
  norm_num at h1
