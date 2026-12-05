import OMAStatements.S_mo_107876

-- Problem: Sigma-compactness in Furstenberg paper
-- Upstream: formal-conjectures statements/mo-107876.lean:0 (declaration OMA.S_mo_107876.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)

import Mathlib

/-- The circle group with the discrete topology. -/
def Gd : Type := Circle

noncomputable instance : Group Gd := inferInstanceAs (Group Circle)
instance : TopologicalSpace Gd := ⊥
instance : DiscreteTopology Gd := ⟨rfl⟩
noncomputable instance : MulAction Gd Circle := inferInstanceAs (MulAction Circle Circle)

lemma Gd_smul (g : Gd) (x : Circle) : g • x = (show Circle from g) * x := rfl

instance : IsTopologicalGroup Gd where
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology

instance : ContinuousSMul Gd Circle where
  continuous_smul := continuous_prod_of_discrete_left.2 (fun g => by
    simp only [Gd_smul]
    exact continuous_const.mul continuous_id)

instance : FaithfulSMul Gd Circle where
  eq_of_smul_eq_smul {g h} H := by
    have h1 : (show Circle from g) * 1 = (show Circle from h) * 1 := H 1
    exact (mul_one (show Circle from g)).symm.trans (h1.trans (mul_one (show Circle from h)))

lemma Circle_uncountable : ¬ (Set.univ : Set Circle).Countable := by
  intro hc
  apply Cardinal.not_countable_real
  have : (Set.univ : Set ℝ) = ⋃ z : Circle, {r | Circle.exp r = z} := by
    ext r; simp
  rw [this]
  have : Countable Circle := Set.countable_univ_iff.1 hc
  refine Set.countable_iUnion (fun z => ?_)
  by_cases hz : ∃ x, Circle.exp x = z
  · obtain ⟨x, hx⟩ := hz
    refine (Set.countable_range (fun m : ℤ => x + m * (2 * Real.pi))).mono ?_
    intro r hr
    have : Circle.exp r = Circle.exp x := by rw [hx]; exact hr
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 this
    exact ⟨m, hm.symm⟩
  · push Not at hz
    convert Set.countable_empty
    ext r; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    exact fun h => hz r h

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_107876.main) := by
  intro H
  have hσ := H Gd Circle inferInstance inferInstance inferInstance inferInstance inferInstance
    inferInstance ⟨1⟩ inferInstance inferInstance inferInstance ?_
  · obtain ⟨K, hK, hU⟩ : ∃ K : ℕ → Set Gd, (∀ n, IsCompact (K n)) ∧ ⋃ n, K n = Set.univ :=
      ⟨_, isCompact_compactCovering Gd, iUnion_compactCovering Gd⟩
    have hfin : ∀ n, (K n).Finite := fun n => (hK n).finite_of_discrete
    have hc : (Set.univ : Set Gd).Countable := by
      rw [← hU]; exact Set.countable_iUnion (fun n => (hfin n).countable)
    exact Circle_uncountable hc
  · intro x y hxy
    refine ⟨dist x y, dist_pos.2 hxy, fun g => ?_⟩
    simp only [Gd_smul]
    apply le_of_eq
    generalize (show Circle from g) = c
    show dist (x : ℂ) (y : ℂ) = dist ((c * x : Circle) : ℂ) ((c * y : Circle) : ℂ)
    rw [Circle.coe_mul, Circle.coe_mul, Complex.dist_eq, Complex.dist_eq, ← mul_sub, norm_mul,
      Circle.norm_coe, one_mul]
