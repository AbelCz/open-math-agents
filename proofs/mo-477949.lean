import OMAStatements.S_mo_477949

open OMA.S_mo_477949

theorem OMA.solution : type_of% @OMA.S_mo_477949.main := by
  intro g B p hB x w e
  have hBR : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  have h1 : ∀ s : Fin g, ∑ _i : Fin B, ∑ j : Fin p, w j * ((∑ k : Fin B, x (e (s, k)) j) / B)
      = ∑ j : Fin p, w j * ∑ k : Fin B, x (e (s, k)) j := by
    intro s
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  unfold cost
  rw [Finset.sum_congr rfl (fun s _ => h1 s)]
  have h2 : ∑ s : Fin g, ∑ j : Fin p, w j * ∑ k : Fin B, x (e (s, k)) j
      = ∑ q : Fin g × Fin B, ∑ j : Fin p, w j * x (e q) j := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  rw [h2]
  exact Equiv.sum_comp e (fun i => ∑ j : Fin p, w j * x i j)
