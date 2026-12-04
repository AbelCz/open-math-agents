import OMAStatements.S_arxiv_1905_01868
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_01868.main := by
  intro B C E _ _ _ rest extend incl approx coassembly assembly hco hass X Y W e τ
  let FFe := coassembly.fullyFaithfulROfIsIsoCounit
  let FFi := assembly.fullyFaithfulLOfIsIsoUnit
  let f : W ⟶ approx.obj (rest.obj Y) := assembly.homEquiv W (rest.obj Y) (e.hom ≫ rest.map τ)
  have hf : incl.map f ≫ assembly.counit.app (rest.obj Y) = e.hom ≫ rest.map τ := by
    have h0 : (assembly.homEquiv W (rest.obj Y)).symm f =
        incl.map f ≫ assembly.counit.app (rest.obj Y) := by
      rw [Adjunction.homEquiv_counit]
    rw [← h0]
    exact (assembly.homEquiv W (rest.obj Y)).symm_apply_apply _
  have hnat : coassembly.unit.app X ≫ extend.map (rest.map τ) = τ ≫ coassembly.unit.app Y :=
    (coassembly.unit.naturality τ).symm
  refine ⟨extend.map (e.inv ≫ incl.map f), ?_, ?_⟩
  · show coassembly.unit.app X ≫ extend.map (e.inv ≫ incl.map f) ≫
      extend.map (assembly.counit.app (rest.obj Y)) = τ ≫ coassembly.unit.app Y
    rw [← extend.map_comp, Category.assoc, hf, e.inv_hom_id_assoc, hnat]
  · intro lift hlift
    have hl : extend.map (FFe.preimage lift) = lift := FFe.map_preimage lift
    set ψ := FFe.preimage lift with hψ
    rw [← hl, ← extend.map_comp, ← hnat] at hlift
    have h1 : ψ ≫ assembly.counit.app (rest.obj Y) = rest.map τ := by
      have h2 : coassembly.homEquiv X (rest.obj Y) (ψ ≫ assembly.counit.app (rest.obj Y)) =
          coassembly.homEquiv X (rest.obj Y) (rest.map τ) := by
        rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
        exact hlift
      exact (coassembly.homEquiv X (rest.obj Y)).injective h2
    have hg : incl.map (FFi.preimage (e.hom ≫ ψ)) = e.hom ≫ ψ := FFi.map_preimage _
    set f' := FFi.preimage (e.hom ≫ ψ) with hf'
    have h3 : f' = f := by
      have h4 : (assembly.homEquiv W (rest.obj Y)).symm f' = e.hom ≫ rest.map τ := by
        rw [Adjunction.homEquiv_counit, hg, Category.assoc, h1]
      rw [Equiv.symm_apply_eq] at h4
      exact h4
    rw [← hl]
    congr 1
    rw [← h3, hg, e.inv_hom_id_assoc]
