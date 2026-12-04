import OMAStatements.S_arxiv_2302_00352

open OMA.S_arxiv_2302_00352 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2302_00352.main := by
  intro V _ G r
  have flipC : ∀ (G H : SimpleGraph V) (k : ℕ), IsFlip G H k → IsFlip Gᶜ H k := by
    rintro G H k ⟨part, T, hs, h⟩
    refine ⟨part, fun a b => ¬ T a b, ⟨fun a b h' hba => h' (hs.symm _ _ hba)⟩, ?_⟩
    intro v w hvw
    rw [h v w hvw, SimpleGraph.compl_adj]
    simp only [ne_eq, hvw, not_false_eq_true, true_and, not_not]
    tauto
  have flipIff : ∀ (H : SimpleGraph V) (k : ℕ), IsFlip Gᶜ H k ↔ IsFlip G H k := by
    intro H k
    constructor
    · intro h
      have := flipC Gᶜ H k h
      rwa [compl_compl] at this
    · exact flipC G H k
  have gen : ∀ (G1 G2 : SimpleGraph V) (k : ℕ),
      (∀ v, Wins (fun H ↦ IsFlip G1 H k) r G1 v) → ∀ v, Wins (fun H ↦ IsFlip G1 H k) r G2 v := by
    intro G1 G2 k h v
    obtain ⟨_, _, H, hH, _⟩ := h v
    obtain ⟨part, -, -, -⟩ := hH
    refine Wins.move G2 v G1 ⟨part, fun _ _ => False, ⟨fun _ _ h => h⟩, ?_⟩ (fun w _ _ => h w)
    intro v w _
    simp
  have legalEq : ∀ k : ℕ, (fun H : SimpleGraph V ↦ IsFlip Gᶜ H k) = (fun H ↦ IsFlip G H k) := by
    intro k; funext H; exact propext (flipIff H k)
  unfold flipWidth
  congr 1
  ext k
  simp only [Set.mem_setOf_eq]
  constructor
  · intro h
    have := gen Gᶜ G k h
    rwa [legalEq] at this
  · intro h
    rw [legalEq]
    exact gen G Gᶜ k h
