import OMAStatements.S_mo_262258
import Mathlib

open MeasureTheory ProbabilityTheory
open OMA.S_mo_262258

theorem OMA.solution : type_of% @OMA.S_mo_262258.main := by
  intro Ω _ μ _ n x hx
  refine ⟨fun k _ hw => variance_fun_sum hw, ?_⟩
  intro hmem hind
  classical
  set F : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 ≤ p.2) with hF
  let c : Fin n × Fin n → ℝ := fun p => if p.1 = p.2 then 1 else 2
  have hsq : ∀ (p : Fin n × Fin n) ω, (x p.1 p.2 ω * x p.2 p.1 ω).re = square x p ω := by
    intro p ω
    simp [square, hx p.2 p.1 ω, Complex.normSq_apply]
  have hswap : ∀ (p : Fin n × Fin n) ω, square x p.swap ω = square x p ω := by
    intro p ω
    simp [square, hx p.1 p.2 ω]
  have key : ∀ ω, ∑ i, ∑ j, (x i j ω * x j i ω).re = ∑ p ∈ F, c p * square x p ω := by
    intro ω
    have h1 : ∑ i, ∑ j, (x i j ω * x j i ω).re = ∑ p : Fin n × Fin n, square x p ω := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsq (i, j) ω
    rw [h1]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin n × Fin n => p.1 ≤ p.2)]
    have h2 : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => ¬ p.1 ≤ p.2), square x p ω =
        ∑ p ∈ F.filter (fun p => p.1 ≠ p.2), square x p ω := by
      refine Finset.sum_nbij' (fun p => p.swap) (fun p => p.swap) ?_ ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hF, Prod.fst_swap, Prod.snd_swap] at hp ⊢
        exact ⟨(not_le.mp hp).le, (not_le.mp hp).ne⟩
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hF, Prod.fst_swap, Prod.snd_swap] at hp ⊢
        exact not_le.mpr (lt_of_le_of_ne hp.1 hp.2)
      · intro p _; simp
      · intro p _; simp
      · intro p _; exact (hswap p ω).symm
    rw [h2]
    have h3 : ∑ p ∈ F, c p * square x p ω =
        ∑ p ∈ F, square x p ω + ∑ p ∈ F.filter (fun p => p.1 ≠ p.2), square x p ω := by
      rw [Finset.sum_filter (fun p : Fin n × Fin n => p.1 ≠ p.2), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases h : p.1 = p.2 <;> simp [c, h] <;> ring
    rw [h3]
  have hfun : (fun ω => ∑ i : Fin n, ∑ j : Fin n, (x i j ω * x j i ω).re) =
      ∑ p ∈ F, (fun ω => c p * square x p ω) := by
    funext ω
    rw [Finset.sum_apply]
    exact key ω
  rw [hfun, IndepFun.variance_sum]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [variance_const_mul]
    by_cases h : p.1 = p.2 <;> simp [c, h]
    norm_num
  · intro p _
    exact (hmem p).const_mul (c p)
  · intro p hp q hq hpq
    have hp' := Finset.mem_filter.mp hp
    have hq' := Finset.mem_filter.mp hq
    exact (hind p q hp'.2 hq'.2 hpq).comp (measurable_const.mul measurable_id)
      (measurable_const.mul measurable_id)
