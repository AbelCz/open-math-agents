import OMAStatements.S_mo_452110

open OMA.S_mo_452110 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_452110.main := by
  intro K _ _ m n
  classical
  let G : Matrix (Fin m) (Fin n) (MvPolynomial (Fin m × Fin n) K) := Matrix.of fun i j => X (i, j)
  let Ax : ((Fin m × Fin n) → K) → Matrix (Fin m) (Fin n) K := fun x => Matrix.of fun i j => x (i, j)
  have key : ∀ (x : (Fin m × Fin n) → K) (k : ℕ) (rows : Fin k ↪ Fin m) (cols : Fin k ↪ Fin n),
      eval x ((G.submatrix rows cols).det) = ((Ax x).submatrix rows cols).det := by
    intro x k rows cols
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [G, Ax]
  let P : MvPolynomial (Fin m × Fin n) K :=
    ∏ k ∈ Finset.range (m + 1), ∏ rows : Fin k ↪ Fin m, ∏ cols : Fin k ↪ Fin n,
      (G.submatrix rows cols).det
  have hnz : ∀ (k : ℕ) (rows : Fin k ↪ Fin m) (cols : Fin k ↪ Fin n),
      (G.submatrix rows cols).det ≠ 0 := by
    intro k rows cols h
    let x : (Fin m × Fin n) → K := fun p => if ∃ t, rows t = p.1 ∧ cols t = p.2 then 1 else 0
    have h1 := key x k rows cols
    rw [h, map_zero] at h1
    have h2 : (Ax x).submatrix rows cols = 1 := by
      ext s t
      simp only [Ax, x, Matrix.submatrix_apply, Matrix.of_apply, Matrix.one_apply]
      by_cases hst : s = t
      · subst hst; simp
      · rw [if_neg hst, if_neg]
        rintro ⟨u, hu1, hu2⟩
        exact hst ((rows.injective hu1).symm.trans (cols.injective hu2))
    rw [h2, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hP : P ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro k _
    apply Finset.prod_ne_zero_iff.mpr
    intro rows _
    apply Finset.prod_ne_zero_iff.mpr
    intro cols _
    exact hnz k rows cols
  have hex : ∃ x : (Fin m × Fin n) → K, eval x P ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    apply hP
    apply MvPolynomial.funext
    intro x
    rw [hcon x, map_zero]
  obtain ⟨x, hx⟩ := hex
  refine ⟨Ax x, fun k rows cols => ?_⟩
  have hk : k ≤ m := by
    have := Fintype.card_le_of_embedding rows
    simpa using this
  rw [← key x k rows cols]
  simp only [P, map_prod] at hx
  intro h0
  apply hx
  apply Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  apply Finset.prod_eq_zero (Finset.mem_univ rows)
  apply Finset.prod_eq_zero (Finset.mem_univ cols)
  exact h0
