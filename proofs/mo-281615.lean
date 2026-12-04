import OMAStatements.S_mo_281615
import Mathlib

open scoped unitInterval
open Filter Topology

theorem OMA.const_snd {V Z : Type} [TopologicalSpace V]
    [TopologicalSpace Z] [TotallyDisconnectedSpace Z] (q : C(I, V × Z)) (s t : I) :
    (q s).2 = (q t).2 := by
  have h : IsPreconnected (Set.range (fun u : I => (q u).2)) := by
    rw [← Set.image_univ]
    exact isPreconnected_univ.image _ (by fun_prop : Continuous fun u : I => (q u).2).continuousOn
  exact h.subsingleton (Set.mem_range_self s) (Set.mem_range_self t)

theorem OMA.solution : type_of% @OMA.S_mo_281615.main := by
  intro V Z _ _ _ _
  rw [isOpenMap_iff_nhds_le]
  intro p
  let F : C(Set.range (OMA.S_mo_281615.endpoints (X := V × Z)) × I, V × Z) :=
    ⟨fun w => ((p w.2).1 + (1 - (w.2 : ℝ)) • (w.1.1.1.1 - (p 0).1)
      + (w.2 : ℝ) • (w.1.1.2.1 - (p 1).1), w.1.1.1.2), by fun_prop⟩
  have hs1 : F.curry ⟨OMA.S_mo_281615.endpoints p, Set.mem_range_self p⟩ = p := by
    ext t
    · simp [F, OMA.S_mo_281615.endpoints]
    · simp only [F, OMA.S_mo_281615.endpoints, ContinuousMap.curry_apply, ContinuousMap.coe_mk]
      exact OMA.const_snd p 0 t
  have hs2 : ∀ y : Set.range (OMA.S_mo_281615.endpoints (X := V × Z)),
      (⟨OMA.S_mo_281615.endpoints (F.curry y), Set.mem_range_self _⟩ :
        Set.range (OMA.S_mo_281615.endpoints (X := V × Z))) = y := by
    rintro ⟨y, q, rfl⟩
    apply Subtype.ext
    have hz := OMA.const_snd q 0 1
    simp only [F, OMA.S_mo_281615.endpoints, ContinuousMap.curry_apply, ContinuousMap.coe_mk]
    refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ hz)
    · simp
    · simp
  have hcont : Tendsto (fun y => F.curry y)
      (𝓝 (⟨OMA.S_mo_281615.endpoints p, Set.mem_range_self p⟩ :
        Set.range (OMA.S_mo_281615.endpoints (X := V × Z)))) (𝓝 p) := by
    have := (F.curry.continuous.tendsto
      (⟨OMA.S_mo_281615.endpoints p, Set.mem_range_self p⟩ :
        Set.range (OMA.S_mo_281615.endpoints (X := V × Z))))
    rwa [hs1] at this
  intro U hU
  have h1 := hcont (Filter.mem_map.1 hU)
  rw [Filter.mem_map] at h1
  refine Filter.mem_of_superset h1 ?_
  intro y hy
  simp only [Set.mem_preimage] at hy
  rwa [hs2 y] at hy
