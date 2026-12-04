import OMAStatements.S_mo_458470

open Matrix

section
variable {k : Type} [Field k] {n : ℕ}

lemma equivariant_of_eigen (hn : (n : k) ≠ 0) (M : Matrix (Fin n) (Fin n) k) (a b : k)
    (h1 : M.mulVec (fun _ => (1 : k)) = a • (fun _ => (1 : k)))
    (h2 : ∀ v : Fin n → k, ∑ i, v i = 0 → M.mulVec v = b • v)
    (σ : Equiv.Perm (Fin n)) (v : Fin n → k) : M.mulVec (v ∘ σ) = (M.mulVec v) ∘ σ := by
  set c : k := (∑ i, v i) / n with hc
  set w : Fin n → k := v - c • (fun _ => (1 : k)) with hw
  have hwsum : ∑ i, w i = 0 := by
    simp only [hw, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hc]; field_simp; ring
  have hwσ : ∑ i, (w ∘ σ) i = 0 := by
    rw [← hwsum]; exact Equiv.sum_comp σ w
  have hv : v = c • (fun _ => (1 : k)) + w := by rw [hw]; abel
  have hvσ : v ∘ σ = c • (fun _ => (1 : k)) + w ∘ σ := by
    funext i; simp [hw]
  rw [hvσ, Matrix.mulVec_add, Matrix.mulVec_smul, h1, h2 _ hwσ]
  conv_rhs => rw [hv, Matrix.mulVec_add, Matrix.mulVec_smul, h1, h2 _ hwsum]
  funext i; simp

lemma entry_perm (M : Matrix (Fin n) (Fin n) k)
    (h : ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → k), M.mulVec (v ∘ σ) = (M.mulVec v) ∘ σ)
    (σ : Equiv.Perm (Fin n)) (i j : Fin n) : M (σ i) (σ j) = M i j := by
  have := congrFun (h σ (Pi.single (σ j) 1)) i
  have e : (Pi.single (σ j) (1 : k)) ∘ σ = Pi.single j 1 := by
    funext x
    by_cases hx : x = j
    · subst hx; simp
    · simp [hx]
  rw [e] at this
  simp only [Matrix.mulVec_single, Function.comp_apply, MulOpposite.op_one, one_smul] at this
  simpa using this.symm
end

theorem OMA.solution : type_of% @OMA.S_mo_458470.main := by
  intro k _ n hn2 hn
  have key : ∀ (c d : k) (v : Fin n → k),
      (Matrix.of fun i j : Fin n => if i = j then d + c else c).mulVec v =
        d • v + (c * ∑ i, v i) • (fun _ => (1 : k)) := by
    intro c d v
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, mul_one]
    have : ∀ j, (if i = j then d + c else c) * v j = (if i = j then d * v j else 0) + c * v j := by
      intro j; split_ifs <;> ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Finset.mul_sum]
  have hB : ∀ a b : k, ∃ M : Matrix (Fin n) (Fin n) k,
      M.mulVec (fun _ => (1 : k)) = a • (fun _ => (1 : k)) ∧
      ∀ v : Fin n → k, ∑ i, v i = 0 → M.mulVec v = b • v := by
    intro a b
    refine ⟨Matrix.of fun i j : Fin n => if i = j then b + (a - b) / n else (a - b) / n, ?_, ?_⟩
    · rw [key]
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp; ring
    · intro v hv
      rw [key, hv]; simp
  refine ⟨fun M => ⟨fun h => ?_, ?_⟩, fun a b => ?_⟩
  · -- structure of M
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    have hdiag : ∀ i, M i i = M i0 i0 := by
      intro i
      have := entry_perm M h (Equiv.swap i0 i) i0 i0
      simpa using this
    have hoff : ∀ i j, i ≠ j → M i j = M i0 i1 := by
      intro i j hij
      -- first move i0 to i
      have s1 := entry_perm M h (Equiv.swap i0 i) i0 i1
      rw [Equiv.swap_apply_left] at s1
      set j1 := Equiv.swap i0 i i1 with hj1
      have hj1i : j1 ≠ i := by
        intro e
        have : Equiv.swap i0 i i1 = Equiv.swap i0 i i0 := by rw [← hj1, e, Equiv.swap_apply_left]
        exact h01 ((Equiv.swap i0 i).injective this).symm
      have s2 := entry_perm M h (Equiv.swap j1 j) i j1
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hj1i.symm hij] at s2
      rw [s2, s1]
    have hM : ∃ α β : k, M = Matrix.of fun i j : Fin n => if i = j then (α - β) + β else β := by
      refine ⟨M i0 i0, M i0 i1, ?_⟩
      ext i j
      simp only [Matrix.of_apply]
      split_ifs with hij
      · subst hij; rw [hdiag]; ring
      · exact hoff i j hij
    obtain ⟨α, β, hM⟩ := hM
    refine ⟨(α - β) + β * n, α - β, ?_, ?_⟩
    · rw [hM, key]
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    · intro v hv
      rw [hM, key, hv]; simp
  · rintro ⟨a, b, h1, h2⟩ σ v
    exact equivariant_of_eigen hn M a b h1 h2 σ v
  · obtain ⟨M, h1, h2⟩ := hB a b
    exact ⟨M, fun σ v => equivariant_of_eigen hn M a b h1 h2 σ v, h1, h2⟩
