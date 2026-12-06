import OMAStatements.S_arxiv_1801_06334

-- Problem: On the combinatorics of the Hopf algebra of dissection diagrams
-- Upstream: formal-conjectures statements/arxiv-1801.06334.lean:0 (declaration OMA.S_arxiv_1801_06334.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_06334.main := by
  intro K V _ _ _ p preLie
  let L : LieRing V :=
    { (inferInstance : AddCommGroup V) with
      bracket := fun x y => p x y - p y x
      add_lie := fun x y z => by
        simp only [map_add, LinearMap.add_apply]; abel
      lie_add := fun x y z => by
        simp only [map_add, LinearMap.add_apply]; abel
      lie_self := fun x => by simp
      leibniz_lie := fun x y z => by
        show p x (p y z - p z y) - p (p y z - p z y) x =
          (p (p x y - p y x) z - p z (p x y - p y x)) + (p y (p x z - p z x) - p (p x z - p z x) y)
        simp only [map_sub, LinearMap.sub_apply]
        linear_combination (norm := abel) preLie x y z - preLie x z y + preLie y z x }
  let M : @LieAlgebra K V _ L :=
    { (inferInstance : Module K V) with
      lie_smul := fun a x y => by
        show p x (a • y) - p (a • y) x = a • (p x y - p y x)
        simp only [map_smul, LinearMap.smul_apply, smul_sub] }
  exact ⟨L, M, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
