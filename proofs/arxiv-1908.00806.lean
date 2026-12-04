import OMAStatements.S_arxiv_1908_00806

namespace OMA.Fab

open OMA.S_arxiv_1908_00806
open scoped BigOperators

lemma gs {N : ℕ} (h : ℂ) (hh : h ≠ 0) (a : ℕ) (I : Finset (Fin N)) (hI : I.card = a)
    (z : Fin N → ℂ) :
    gaussian h (shift h I z) =
      gaussian h z * (∏ i ∈ I, Complex.exp (z i)) * Complex.exp ((a : ℂ) * h / 2) := by
  unfold gaussian
  rw [← Complex.exp_sum, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  unfold gaussianExponent shift
  have key : ∀ i : Fin N, (z i + if i ∈ I then h else 0) ^ 2 / (2 * h) =
      z i ^ 2 / (2 * h) + if i ∈ I then (z i + h / 2) else 0 := by
    intro i
    split_ifs
    · field_simp
      ring
    · simp
  simp_rw [key]
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_add_distrib,
    Finset.sum_const, hI, nsmul_eq_mul]
  ring

end OMA.Fab

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_00806.main := by
  intro N h hh a _ _ k f z
  unfold OMA.S_arxiv_1908_00806.differenceOp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hI => ?_
  have hc : I.card = a := (Finset.mem_powersetCard.mp hI).2
  have hg : OMA.S_arxiv_1908_00806.gaussian h z ≠ 0 := Complex.exp_ne_zero _
  have he : Complex.exp ((a : ℂ) * h / 2) ^ k = Complex.exp ((k : ℂ) * ((a : ℂ) * h / 2)) :=
    (Complex.exp_int_mul _ k).symm
  have hm : Complex.exp (-(a : ℂ) * (k : ℂ) * h / 2) * Complex.exp ((k : ℂ) * ((a : ℂ) * h / 2)) = 1 := by
    rw [← Complex.exp_add]
    have : -(a : ℂ) * (k : ℂ) * h / 2 + (k : ℂ) * ((a : ℂ) * h / 2) = 0 := by ring
    rw [this, Complex.exp_zero]
  have hz : OMA.S_arxiv_1908_00806.gaussian h z ^ (-k) * OMA.S_arxiv_1908_00806.gaussian h z ^ k = 1 := by
    rw [← zpow_add₀ hg]; simp
  beta_reduce
  rw [OMA.Fab.gs h hh a I hc z, mul_zpow, mul_zpow, he, zpow_zero, one_mul]
  generalize OMA.S_arxiv_1908_00806.gaussian h z ^ (-k) = A at hz ⊢
  generalize OMA.S_arxiv_1908_00806.gaussian h z ^ k = B at hz ⊢
  generalize Complex.exp (-(a : ℂ) * (k : ℂ) * h / 2) = E at hm ⊢
  generalize Complex.exp ((k : ℂ) * ((a : ℂ) * h / 2)) = E2 at hm ⊢
  generalize (∏ i ∈ I, Complex.exp (z i)) ^ k = P
  linear_combination
    (-P * OMA.S_arxiv_1908_00806.weight z I * f (OMA.S_arxiv_1908_00806.shift h I z)) *
      (E * E2 * hz + hm)
