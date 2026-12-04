import OMAStatements.S_mo_383304
import Mathlib

open Filter OMA.S_mo_383304
open scoped Topology

lemma mem_null_iff (G : Type) [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G]
    (a : ℕ → ℕ → G) : a ∈ nullSequences G ↔ ∀ k, ∀ᶠ n in atTop, a n k = 0 := by
  change Tendsto a atTop (𝓝 0) ↔ _
  rw [tendsto_pi_nhds]
  refine forall_congr' fun k => ?_
  rw [Pi.zero_apply, nhds_discrete, tendsto_pure]

theorem OMA.solution : type_of% @OMA.S_mo_383304.main := by
  intro G _ _ _
  have hfin : ∀ (a : nullSequences G) (k : ℕ), (Function.support fun n => a.1 n k).Finite := by
    intro a k
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((mem_null_iff G a.1).mp a.2 k)
    refine (Finset.range N).finite_toSet.subset fun n hn => ?_
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hlt
    exact hn (hN n (not_lt.mp hlt))
  have hmem : ∀ b : ℕ → ℕ →₀ G, (fun n k => b k n) ∈ nullSequences G := by
    intro b
    rw [mem_null_iff]
    intro k
    refine eventually_atTop.mpr ⟨(b k).support.sup id + 1, fun n hn => ?_⟩
    by_contra hne
    have h1 : n ∈ (b k).support := Finsupp.mem_support_iff.mpr hne
    have h2 := Finset.le_sup (f := id) h1
    simp only [id] at h2
    omega
  exact ⟨{
    toFun := fun a k => Finsupp.ofSupportFinite (fun n => a.1 n k) (hfin a k)
    invFun := fun b => ⟨fun n k => b k n, hmem b⟩
    left_inv := fun a => Subtype.ext (by funext n k; rfl)
    right_inv := fun b => by funext k; exact Finsupp.ext fun n => rfl
    map_add' := fun a b => by funext k; exact Finsupp.ext fun n => rfl }⟩
