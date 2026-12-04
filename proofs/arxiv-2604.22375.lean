import OMAStatements.S_arxiv_2604_22375
import Mathlib

theorem OMA.evalG {G : Type} [Group G] (S : Set G) (acc : Set G) (s : G) (x : List S) :
    (DFA.mk (fun (q : G) (a : S) => q * (a : G)) (1 : G) acc).evalFrom s x =
      s * FreeMonoid.lift ((↑) : S → G) (FreeMonoid.ofList x) := by
  induction x using List.reverseRecOn with
  | nil => simp
  | append_singleton x a ih =>
    rw [DFA.evalFrom_append_singleton, ih, FreeMonoid.ofList_append, map_mul, ← mul_assoc]
    simp [FreeMonoid.ofList_singleton]

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_22375.main := by
  intro G _ S _ _ hsurj
  constructor
  · rintro ⟨σ, _, M, hM⟩
    choose w hw using hsurj
    have hacc : ∀ l : List S, l ∈ M.accepts ↔
        FreeMonoid.lift ((↑) : S → G) (FreeMonoid.ofList l) = 1 := by
      intro l; rw [hM]; rfl
    refine Finite.of_injective (fun g => M.eval (FreeMonoid.toList (w g))) ?_
    intro g1 g2 h
    simp only at h
    have e1 : M.eval (FreeMonoid.toList (w g1) ++ FreeMonoid.toList (w g1⁻¹)) =
        M.eval (FreeMonoid.toList (w g2) ++ FreeMonoid.toList (w g1⁻¹)) := by
      simp only [DFA.eval, DFA.evalFrom_of_append] at h ⊢
      rw [h]
    have a1 : FreeMonoid.toList (w g1) ++ FreeMonoid.toList (w g1⁻¹) ∈ M.accepts := by
      rw [hacc, FreeMonoid.ofList_append, map_mul, FreeMonoid.ofList_toList,
        FreeMonoid.ofList_toList, hw, hw, mul_inv_cancel]
    have a2 : FreeMonoid.toList (w g2) ++ FreeMonoid.toList (w g1⁻¹) ∈ M.accepts := by
      rw [DFA.mem_accepts] at a1 ⊢
      rw [← e1]; exact a1
    rw [hacc, FreeMonoid.ofList_append, map_mul, FreeMonoid.ofList_toList,
      FreeMonoid.ofList_toList, hw, hw, mul_inv_eq_one] at a2
    exact a2.symm
  · intro hfin
    have := Fintype.ofFinite G
    refine ⟨G, inferInstance, DFA.mk (fun (q : G) (a : S) => q * (a : G)) (1 : G) {1}, ?_⟩
    ext l
    rw [DFA.mem_accepts, DFA.eval, OMA.evalG]
    simp
    exact Iff.rfl
