import OMAStatements.S_mo_291886
import Mathlib

open OMA.S_mo_291886 in
theorem OMA.solution : type_of% @OMA.S_mo_291886.main := by
  intro n G _
  have key : ∀ f ∈ coveringLabelings G,
      ∃ C : SimpleGraph (Set.range f),
        (∀ x y, C.Adj x y ↔ quotientAdj G f x.val y.val) ∧
        IsCover G C (fun a => ⟨f a, ⟨a, rfl⟩⟩) ∧ ¬ Function.Injective f := by
    intro f hf
    unfold coveringLabelings at hf
    rw [Finset.mem_filter] at hf
    obtain ⟨-, ⟨a0, b0, hne, hab⟩, hirr, hcov⟩ := hf
    let q : Set.range f → Set.range f → Prop := fun x y => quotientAdj G f x.val y.val
    have hsymm : ∀ x y, q x y → q y x := by
      rintro x y ⟨a, b, h, ha, hb⟩
      exact ⟨b, a, h.symm, hb, ha⟩
    have hne' : ∀ x y, q x y → x ≠ y := by
      rintro x y ⟨a, b, h, ha, hb⟩ rfl
      exact hirr a b h (ha.trans hb.symm)
    have hC : ∀ x y, (SimpleGraph.fromRel q).Adj x y ↔ q x y := by
      intro x y
      rw [SimpleGraph.fromRel_adj]
      exact ⟨fun ⟨_, h⟩ => h.elim id (hsymm _ _), fun h => ⟨hne' _ _ h, Or.inl h⟩⟩
    refine ⟨SimpleGraph.fromRel q, hC, ⟨?_, ?_, ?_⟩, ?_⟩
    · rintro ⟨y, a, rfl⟩
      exact ⟨a, rfl⟩
    · intro a b h
      rw [hC]
      exact ⟨a, b, h, rfl, rfl⟩
    · intro a y hy
      rw [hC] at hy
      obtain ⟨w, hw1, hw2, hw3⟩ := hcov a y.val hy
      exact ⟨w, hw1, Subtype.ext hw2, fun t ht htf => hw3 t ht (congrArg Subtype.val htf)⟩
    · intro hinj
      exact hne (hinj hab)
  refine ⟨key, ⟨fun ⟨f, hf⟩ => ?_, ?_⟩⟩
  · obtain ⟨C, -, hCov, hni⟩ := key f hf
    exact ⟨Set.range f, C, fun a => ⟨f a, ⟨a, rfl⟩⟩, hCov, fun h => hni (fun a b hab =>
      h (Subtype.ext hab))⟩
  · rintro ⟨V, C, φ, ⟨-, hadj, hcov⟩, hni⟩
    have hfin : Finite (Set.range φ) := (Set.finite_range φ).to_subtype
    have hcard : Nat.card (Set.range φ) ≤ n := by
      have : Nat.card (Set.range φ) ≤ Nat.card (Fin n) :=
        Nat.card_le_card_of_surjective (fun a : Fin n => (⟨φ a, a, rfl⟩ : Set.range φ))
          (by rintro ⟨y, a, rfl⟩; exact ⟨a, rfl⟩)
      simpa using this
    have hF := Fintype.ofFinite (Set.range φ)
    obtain ⟨e⟩ : Nonempty (Set.range φ ↪ Fin n) :=
      Function.Embedding.nonempty_of_card_le (by simpa [Nat.card_eq_fintype_card] using hcard)
    let f : Fin n → Fin n := fun a => e ⟨φ a, a, rfl⟩
    have hf : ∀ a b, f a = f b ↔ φ a = φ b := by
      intro a b
      simp only [f, e.injective.eq_iff]
      exact Subtype.ext_iff
    refine ⟨f, ?_⟩
    unfold coveringLabelings
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · by_contra hcon
      push Not at hcon
      exact hni (fun a b hab => by
        by_contra hne
        exact hcon a b hne ((hf a b).2 hab))
    · intro a b hab hfab
      exact (C.ne_of_adj (hadj a b hab)) ((hf a b).1 hfab)
    · rintro a y ⟨a', b', hg, ha', hb'⟩
      have h1 : φ a' = φ a := (hf a' a).1 ha'
      have h2 : C.Adj (φ a) (φ b') := h1 ▸ hadj a' b' hg
      obtain ⟨w, hw1, hw2, hw3⟩ := hcov a (φ b') h2
      refine ⟨w, hw1, ?_, fun t ht htf => hw3 t ht ?_⟩
      · rw [← hb']; exact (hf w b').2 hw2
      · rw [← hb'] at htf; exact (hf t b').1 htf
