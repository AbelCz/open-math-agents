import OMAStatements.S_arxiv_2404_17458

-- Problem: Pullback of symplectic forms to the space of circle patterns
-- Upstream: formal-conjectures statements/arxiv-2404.17458.lean:0 (declaration OMA.S_arxiv_2404_17458.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_arxiv_2404_17458 in
lemma OMA.fab_key {F E : Type*} [Fintype F] [Fintype E] (edge : F × Fin 3 ≃ E × Bool)
    (c d : E → ℝ) : ∑ e : E, c e * shear edge d e =
      ∑ f : F, ∑ j : Fin 3, c (edge (f, j)).1 *
        (d (edge (f, j + 2)).1 - d (edge (f, j + 1)).1) := by
  let G : E × Bool → ℝ := fun p => c p.1 *
    (d (edge ((edge.symm p).1, (edge.symm p).2 + 2)).1 -
      d (edge ((edge.symm p).1, (edge.symm p).2 + 1)).1)
  calc ∑ e : E, c e * shear edge d e = ∑ e : E, ∑ side : Bool, G (e, side) := by
        unfold shear
        simp only [Finset.mul_sum]
        rfl
    _ = ∑ p : E × Bool, G p := (Fintype.sum_prod_type G).symm
    _ = ∑ q : F × Fin 3, G (edge q) := (Equiv.sum_comp edge G).symm
    _ = ∑ f : F, ∑ j : Fin 3, G (edge (f, j)) := Fintype.sum_prod_type _
    _ = _ := by simp [G]

open OMA.S_arxiv_2404_17458 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2404_17458.main := by
  intro F E _ _ edge a b
  have h01 : (0 : Fin 3) + 1 = 1 := rfl
  have h02 : (0 : Fin 3) + 2 = 2 := rfl
  have h11 : (1 : Fin 3) + 1 = 2 := rfl
  have h12 : (1 : Fin 3) + 2 = 0 := rfl
  have h21 : (2 : Fin 3) + 1 = 0 := rfl
  have h22 : (2 : Fin 3) + 2 = 1 := rfl
  constructor
  · rw [OMA.fab_key]
    unfold faceForm
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f _
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [h01, h02, h11, h12, h21, h22]
    ring
  · rw [OMA.fab_key]
    unfold faceForm
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f _
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [h01, h02, h11, h12, h21, h22]
    ring
