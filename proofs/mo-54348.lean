import OMAStatements.S_mo_54348
import Mathlib

open Set Topology

namespace Fab3

variable {X : Type} [TopologicalSpace X]

def rel (C : Set X) : Setoid X where
  r x y := x = y ∨ (x ∈ C ∧ y ∈ C)
  iseqv := by
    refine ⟨fun x => Or.inl rfl, ?_, ?_⟩
    · rintro x y (h | ⟨h1, h2⟩)
      · exact Or.inl h.symm
      · exact Or.inr ⟨h2, h1⟩
    · rintro x y z (h | ⟨h1, h2⟩) (h' | ⟨h3, h4⟩)
      · exact Or.inl (h.trans h')
      · exact Or.inr ⟨h ▸ h3, h4⟩
      · exact Or.inr ⟨h1, h' ▸ h2⟩
      · exact Or.inr ⟨h1, h4⟩

abbrev Q (C : Set X) := Quotient (rel C)

def q (C : Set X) : X → Q C := Quotient.mk (rel C)

theorem q_eq (C : Set X) (x y : X) : q C x = q C y ↔ (x = y ∨ (x ∈ C ∧ y ∈ C)) :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem q_quot (C : Set X) : IsQuotientMap (q C) := isQuotientMap_quotient_mk'

theorem q_surj (C : Set X) : Function.Surjective (q C) := Quotient.mk_surjective

theorem sat (C S : Set X) (h : C ⊆ S ∨ Disjoint S C) : q C ⁻¹' (q C '' S) = S := by
  ext x
  constructor
  · rintro ⟨y, hy, hyx⟩
    rcases (q_eq C y x).mp hyx with rfl | ⟨hyC, hxC⟩
    · exact hy
    · rcases h with h | h
      · exact h hxC
      · exact absurd hyC (Set.disjoint_left.mp h hy)
  · intro hx
    exact ⟨x, hx, rfl⟩

theorem t4 [T4Space X] (C : Set X) (hC : IsClosed C) : T4Space (Q C) := by
  haveI : T1Space (Q C) := by
    refine ⟨fun a => ?_⟩
    obtain ⟨x, rfl⟩ := q_surj C a
    rw [← (q_quot C).isClosed_preimage]
    by_cases hx : x ∈ C
    · have : q C ⁻¹' {q C x} = C := by
        ext y
        simp only [mem_preimage, mem_singleton_iff, q_eq]
        constructor
        · rintro (rfl | ⟨h, _⟩)
          · exact hx
          · exact h
        · intro hy; exact Or.inr ⟨hy, hx⟩
      rw [this]; exact hC
    · have : q C ⁻¹' {q C x} = {x} := by
        ext y
        simp only [mem_preimage, mem_singleton_iff, q_eq]
        constructor
        · rintro (rfl | ⟨_, h⟩)
          · rfl
          · exact absurd h hx
        · intro hy; exact Or.inl hy
      rw [this]; exact isClosed_singleton
  haveI : NormalSpace (Q C) := by
    refine ⟨fun A B hA hB hAB => ?_⟩
    have hA' : IsClosed (q C ⁻¹' A) := hA.preimage (q_quot C).continuous
    have hB' : IsClosed (q C ⁻¹' B) := hB.preimage (q_quot C).continuous
    have hAB' : Disjoint (q C ⁻¹' A) (q C ⁻¹' B) := hAB.preimage _
    obtain ⟨F, G, hFc, hGc, hFG, hAF, hBG, hCor⟩ : ∃ F G : Set X, IsClosed F ∧ IsClosed G ∧
        Disjoint F G ∧ q C ⁻¹' A ⊆ F ∧ q C ⁻¹' B ⊆ G ∧ (C ⊆ F ∨ C ⊆ G) := by
      by_cases hCA : C ⊆ q C ⁻¹' A
      · exact ⟨_, _, hA', hB', hAB', Subset.rfl, Subset.rfl, Or.inl hCA⟩
      · have hdis : Disjoint (q C ⁻¹' A) C := by
          rw [Set.disjoint_left]
          intro x hxA hxC
          apply hCA
          intro c hc
          have : q C c = q C x := (q_eq C c x).mpr (Or.inr ⟨hc, hxC⟩)
          show q C c ∈ A
          rw [this]; exact hxA
        refine ⟨_, q C ⁻¹' B ∪ C, hA', hB'.union hC, ?_, Subset.rfl, subset_union_left,
          Or.inr subset_union_right⟩
        exact Disjoint.union_right hAB' hdis
    obtain ⟨U, V, hU, hV, hFU, hGV, hUV⟩ := normal_separation hFc hGc hFG
    have hsU : C ⊆ U ∨ Disjoint U C := by
      rcases hCor with h | h
      · exact Or.inl (h.trans hFU)
      · exact Or.inr (hUV.mono_right (h.trans hGV))
    have hsV : C ⊆ V ∨ Disjoint V C := by
      rcases hCor with h | h
      · exact Or.inr (hUV.symm.mono_right (h.trans hFU))
      · exact Or.inl (h.trans hGV)
    refine ⟨q C '' U, q C '' V, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← (q_quot C).isOpen_preimage, sat C U hsU]; exact hU
    · rw [← (q_quot C).isOpen_preimage, sat C V hsV]; exact hV
    · intro a ha
      obtain ⟨x, rfl⟩ := q_surj C a
      exact ⟨x, hFU (hAF ha), rfl⟩
    · intro b hb
      obtain ⟨x, rfl⟩ := q_surj C b
      exact ⟨x, hGV (hBG hb), rfl⟩
    · rw [Set.disjoint_left]
      rintro a ⟨x, hxU, rfl⟩ ⟨y, hyV, hyx⟩
      have hy : y ∈ q C ⁻¹' (q C '' U) := ⟨x, hxU, hyx.symm⟩
      rw [sat C U hsU] at hy
      exact Set.disjoint_left.mp hUV hy hyV
  exact ⟨⟩

end Fab3

theorem OMA.solution : type_of% @OMA.S_mo_54348.main := by
  intro X _ _ hnc
  classical
  rw [isCompact_iff_finite_subcover] at hnc
  push Not at hnc
  obtain ⟨I, U, hUo, hcov, hnofin⟩ := hnc
  have hcov' : ∀ x : X, ∃ i, x ∈ U i := fun x => by
    have := hcov (mem_univ x)
    simpa using this
  refine ⟨I, fun i => Fab3.Q (U i)ᶜ, fun i => inferInstance,
    fun i => Fab3.t4 _ (hUo i).isClosed_compl, fun i => Fab3.q (U i)ᶜ, ?_, ?_, ?_, ?_⟩
  · intro i; exact Fab3.q_quot _
  · intro x y h
    obtain ⟨i, hi⟩ := hcov' x
    have := congrFun h i
    rcases (Fab3.q_eq _ x y).mp this with h1 | ⟨h1, _⟩
    · exact h1
    · exact absurd hi h1
  · intro x
    obtain ⟨i, hi⟩ := hcov' x
    refine ⟨i, U i, hUo i, hi, ?_⟩
    intro a ha b _ hab
    rcases (Fab3.q_eq _ a b).mp hab with h1 | ⟨h1, _⟩
    · exact h1
    · exact absurd ha h1
  · intro s hinj
    have h1 := hnofin s
    rw [Set.not_subset] at h1
    obtain ⟨p, _, hp⟩ := h1
    obtain ⟨j, hj⟩ := hcov' p
    have h2 := hnofin (insert j s)
    rw [Set.not_subset] at h2
    obtain ⟨p', _, hp'⟩ := h2
    simp only [mem_iUnion, not_exists] at hp hp'
    have hp'j : p' ∉ U j := fun h => hp' j (Finset.mem_insert_self j s) h
    have hne : p ≠ p' := fun h => hp'j (h ▸ hj)
    apply hne
    apply hinj
    funext i
    exact (Fab3.q_eq _ p p').mpr (Or.inr ⟨fun h => hp i.1 i.2 h,
      fun h => hp' i.1 (Finset.mem_insert_of_mem i.2) h⟩)
