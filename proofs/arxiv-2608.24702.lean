import OMAStatements.S_arxiv_2608_24702

open OMA.S_arxiv_2608_24702 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2608_24702.main := by
  intro n k hn hk f hf x
  congr 1
  unfold hilbertSchmidtSq
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k + 1) => Fin n)), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [iteratedFDeriv_succ_apply_left]
  have h1 : (fun a : Fin (k + 1) => (PiLp.single 2 ((Fin.cons i j : Fin (k + 1) → Fin n) a) (1:ℝ) : E n)) 0
      = PiLp.single 2 i 1 := by
    simp
  have h2 : Fin.tail (fun a : Fin (k + 1) => (PiLp.single 2 ((Fin.cons i j : Fin (k + 1) → Fin n) a) (1:ℝ) : E n))
      = fun a => PiLp.single 2 (j a) 1 := by
    funext a
    simp [Fin.tail]
  show (fderiv ℝ (iteratedFDeriv ℝ k f) x)
      ((fun a : Fin (k + 1) => (PiLp.single 2 ((Fin.cons i j : Fin (k + 1) → Fin n) a) (1:ℝ) : E n)) 0)
      (Fin.tail (fun a : Fin (k + 1) => (PiLp.single 2 ((Fin.cons i j : Fin (k + 1) → Fin n) a) (1:ℝ) : E n))) ^ 2 = _
  rw [h1, h2]
