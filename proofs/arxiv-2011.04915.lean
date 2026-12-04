import OMAStatements.S_arxiv_2011_04915

open scoped BigOperators Polynomial in
open OMA.S_arxiv_2011_04915 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2011_04915.main := by
  intro V W E F _ _ _ _ K _ G H _ _ hG hH k
  classical
  have hmul : (G.disjointUnion H).partition = G.partition * H.partition := by
    unfold Decoration.partition
    rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    apply Finset.sum_equiv (Equiv.sumArrowEquivProdArrow V W (Fin K))
    · intro φ; simp only [Finset.mem_univ]
    intro φ _
    simp only [Fintype.prod_sum_type, Decoration.disjointUnion, Sum.elim_inl, Sum.elim_inr,
      Equiv.sumArrowEquivProdArrow_apply_fst, Equiv.sumArrowEquivProdArrow_apply_snd,
      Function.comp]
    ring
  have hG0 : G.partition ≠ 0 := fun h => hG (by rw [h]; simp)
  have hH0 : H.partition ≠ 0 := fun h => hH (by rw [h]; simp)
  unfold inverseRootSum
  rw [hmul, Polynomial.roots_mul (mul_ne_zero hG0 hH0), Multiset.map_add, Multiset.sum_add]
