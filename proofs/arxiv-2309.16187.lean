import OMAStatements.S_arxiv_2309_16187

-- Problem: Rationality problem for norm one tori for small non-Galois extensions: Symmetric, alternating and linear group cases including stably rational ${\rm PSL}_2(\mathbb{F}_{2^d})$ cases with $d=1,2,3$
-- Upstream: formal-conjectures statements/arxiv-2309.16187.lean:0 (declaration OMA.S_arxiv_2309_16187.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_arxiv_2309_16187 in
lemma OMA.fab_aug (n : ℕ) (x : Fin n → ℤ) : augmentation n x = ∑ i, x i := rfl

open OMA.S_arxiv_2309_16187 in
noncomputable def OMA.fab_e (m : ℕ) : (augmentation (m + 1)).ker ≃ₗ[ℤ] (Fin m → ℤ) where
  toFun x := fun i => x.1 (Fin.castSucc i)
  map_add' x y := rfl
  map_smul' c x := rfl
  invFun y := ⟨Fin.snoc (α := fun _ => ℤ) y (-∑ i, y i), by
    rw [LinearMap.mem_ker, OMA.fab_aug, Fin.sum_univ_castSucc]
    simp⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    have hx : ∑ i, x.1 i = 0 := by
      have := x.2
      rw [LinearMap.mem_ker, OMA.fab_aug] at this
      exact this
    rw [Fin.sum_univ_castSucc] at hx
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]
      linarith
    · simp only [Fin.snoc_castSucc]
  right_inv y := by
    funext i
    simp only [Fin.snoc_castSucc]

open OMA.S_arxiv_2309_16187 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2309_16187.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e2 : Module.Dual ℤ (augmentation (m + 1)).ker ≃ₗ[ℤ] (Fin m → ℤ) :=
    (Module.Basis.ofEquivFun (OMA.fab_e m)).dualBasis.equivFun
  refine ⟨⟨e2⟩, ?_⟩
  rw [e2.finrank_eq]
  simp
