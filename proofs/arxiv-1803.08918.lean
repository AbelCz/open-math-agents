import OMAStatements.S_arxiv_1803_08918

open MvPolynomial OMA.S_arxiv_1803_08918 in
theorem aux {n : ℕ} (l : Bool → MvPolynomial (Fin n) ℂ) :
    Nonempty ((MvPolynomial (Fin n) ℂ ⧸ smallIdeal l) ≃ₐ[ℂ]
      (MvPolynomial (Fin n ⊕ Bool) ℂ ⧸ largeIdeal l)) := by
  classical
  let f0 : MvPolynomial (Fin n) ℂ →ₐ[ℂ] (MvPolynomial (Fin n ⊕ Bool) ℂ ⧸ largeIdeal l) :=
    aeval (fun i => Ideal.Quotient.mk _ (X (Sum.inl i)))
  let g0 : MvPolynomial (Fin n ⊕ Bool) ℂ →ₐ[ℂ] (MvPolynomial (Fin n) ℂ ⧸ smallIdeal l) :=
    aeval (Sum.elim (fun i => Ideal.Quotient.mk _ (X i)) (fun b => Ideal.Quotient.mk _ (l b)))
  have hfl : ∀ p : MvPolynomial (Fin n) ℂ, f0 p = Ideal.Quotient.mk _ (rename Sum.inl p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp [f0]; rfl
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp, f0]
  have hX : ∀ b, (Ideal.Quotient.mk (largeIdeal l)) (X (Sum.inr b)) =
      Ideal.Quotient.mk _ (rename Sum.inl (l b)) := by
    intro b
    symm
    rw [Ideal.Quotient.eq]
    exact Ideal.subset_span (Or.inr ⟨b, rfl⟩)
  let f : (MvPolynomial (Fin n) ℂ ⧸ smallIdeal l) →ₐ[ℂ]
      (MvPolynomial (Fin n ⊕ Bool) ℂ ⧸ largeIdeal l) :=
    Ideal.Quotient.liftₐ _ f0 (by
      intro a ha
      refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
      · rintro x (⟨i, rfl⟩ | ⟨b, rfl⟩)
        · simp only [map_pow, f0, aeval_X]
          rw [← map_pow]
          exact (Ideal.Quotient.eq_zero_iff_mem).2 (Ideal.subset_span (Or.inl ⟨Sum.inl i, rfl⟩))
        · rw [map_pow, hfl, ← hX, ← map_pow]
          exact (Ideal.Quotient.eq_zero_iff_mem).2 (Ideal.subset_span (Or.inl ⟨Sum.inr b, rfl⟩))
      · simp
      · intro x y _ _ hx hy; simp [hx, hy]
      · intro a x _ hx; simp [smul_eq_mul, hx])
  let g : (MvPolynomial (Fin n ⊕ Bool) ℂ ⧸ largeIdeal l) →ₐ[ℂ]
      (MvPolynomial (Fin n) ℂ ⧸ smallIdeal l) :=
    Ideal.Quotient.liftₐ _ g0 (by
      intro a ha
      refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
      · rintro x (⟨i, rfl⟩ | ⟨b, rfl⟩)
        · rcases i with i | b
          · simp only [map_pow, g0, aeval_X, Sum.elim_inl]
            rw [← map_pow]
            exact (Ideal.Quotient.eq_zero_iff_mem).2 (Ideal.subset_span (Or.inl ⟨i, rfl⟩))
          · simp only [map_pow, g0, aeval_X, Sum.elim_inr]
            rw [← map_pow]
            exact (Ideal.Quotient.eq_zero_iff_mem).2 (Ideal.subset_span (Or.inr ⟨b, rfl⟩))
        · have : g0 (rename Sum.inl (l b)) = Ideal.Quotient.mk _ (l b) := by
            induction l b using MvPolynomial.induction_on with
            | C a => simp [g0]; rfl
            | add p q hp hq => simp [hp, hq]
            | mul_X p i hp => simp [hp, g0]
          simp [this, g0]
      · simp
      · intro x y _ _ hx hy; simp [hx, hy]
      · intro a x _ hx; simp [smul_eq_mul, hx])
  have hfm : ∀ p, f (Ideal.Quotient.mk _ p) = f0 p := fun p => rfl
  have hgm : ∀ p, g (Ideal.Quotient.mk _ p) = g0 p := fun p => rfl
  have hg1 : ∀ p : MvPolynomial (Fin n) ℂ, g0 (rename Sum.inl p) = Ideal.Quotient.mk _ p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp [g0]; rfl
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp, g0]
  refine ⟨AlgEquiv.ofAlgHom f g ?_ ?_⟩
  · apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    rintro (i | b)
    · show f (g (Ideal.Quotient.mk _ (X (Sum.inl i)))) = Ideal.Quotient.mk _ (X (Sum.inl i))
      have : g0 (X (Sum.inl i)) = Ideal.Quotient.mk _ (X i) := by simp [g0]
      rw [hgm, this, hfm]
      simp [f0]
    · show f (g (Ideal.Quotient.mk _ (X (Sum.inr b)))) = Ideal.Quotient.mk _ (X (Sum.inr b))
      have : g0 (X (Sum.inr b)) = Ideal.Quotient.mk _ (l b) := by simp [g0]
      rw [hgm, this, hfm, hfl, hX]
  · apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro i
    show g (f (Ideal.Quotient.mk _ (X i))) = Ideal.Quotient.mk _ (X i)
    rw [hfm, hfl, rename_X, hgm]
    simp [g0]

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_08918.main := by
  intro n l
  exact aux _
