import OMAStatements.S_mo_126439
import Mathlib

open SimpleGraph in
theorem OMA.solution : type_of% @OMA.S_mo_126439.main := by
  intro V _ G d hd hdeg
  classical
  let P : Fin 4 → Fin 4 → Prop := fun x y => x ≠ y ∧ ¬ (x = 2 ∧ y = 3) ∧ ¬ (x = 3 ∧ y = 2)
  let A : V ⊕ Fin 4 → V ⊕ Fin 4 → Prop := fun a b =>
    match a, b with
    | Sum.inl u, Sum.inl v => G.Adj u v
    | Sum.inr x, Sum.inr y => P x y
    | _, _ => False
  let H : SimpleGraph (V ⊕ Fin 4) :=
    { Adj := A
      symm := ⟨by
        intro a b h
        rcases a with u | x <;> rcases b with v | y <;> simp only [A] at h ⊢
        · exact h.symm
        · rcases h with ⟨h1, h2, h3⟩
          exact ⟨h1.symm, fun h => h3 ⟨h.2, h.1⟩, fun h => h2 ⟨h.2, h.1⟩⟩⟩
      loopless := ⟨by
        intro a h
        rcases a with u | x <;> simp only [A] at h
        · exact G.loopless.irrefl u h
        · exact h.1 rfl⟩ }
  have hinl : ∀ u v : V, H.Adj (Sum.inl u) (Sum.inl v) ↔ G.Adj u v := fun u v => Iff.rfl
  refine ⟨H, ?_, ?_, ?_⟩
  · intro v
    rcases v with v | x
    · have : H.neighborSet (Sum.inl v) = Sum.inl '' G.neighborSet v := by
        ext w
        rcases w with w | y
        · simp [mem_neighborSet, hinl]
        · simp [mem_neighborSet]
          intro h; exact h
      rw [this, Set.ncard_image_of_injective _ Sum.inl_injective]
      exact hdeg v
    · have : H.neighborSet (Sum.inr x) =
          Sum.inr '' ((Finset.univ.filter (fun y : Fin 4 => P x y) : Finset (Fin 4)) : Set (Fin 4)) := by
        ext w
        rcases w with w | y
        · simp [mem_neighborSet]
          intro h; exact h
        · simp [mem_neighborSet]
          exact Iff.rfl
      rw [this, Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_coe_finset]
      have : ∀ x : Fin 4, (Finset.univ.filter (fun y : Fin 4 => P x y)).card ≤ 3 := by
        intro x; revert x; decide
      exact (this x).trans hd
  · refine ⟨Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, by simp, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (show P _ _; simp only [P]; decide)
  · intro k C hC
    let φ : G →g H := ⟨Sum.inl, fun {u v} h => h⟩
    refine ⟨C.map ⟨Sum.inl, Sum.inl_injective⟩, by simp, ?_⟩
    intro u hu v hv huv
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hu hv
    obtain ⟨u', hu', rfl⟩ := hu
    obtain ⟨v', hv', rfl⟩ := hv
    have hne : u' ≠ v' := fun h => huv (by rw [h])
    obtain ⟨w, hw⟩ := hC u' hu' v' hv' hne
    exact ⟨w.map φ, by simpa using hw⟩
