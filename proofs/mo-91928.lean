import OMAStatements.S_mo_91928
import Mathlib

open OMA.S_mo_91928

private lemma finunion_germ {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (T : Finset (Set R)) (hT : ∀ I ∈ T, I.OrdConnected) :
    ∃ ε : R, 0 < ε ∧ ((∀ t, 0 < t → t < ε → t ∈ ⋃ I ∈ T, I) ∨
      (∀ t, 0 < t → t < ε → t ∉ ⋃ I ∈ T, I)) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, one_pos, Or.inr (by simp)⟩
  | insert I T hI ih =>
    obtain ⟨ε', hε', h'⟩ := ih (fun J hJ => hT J (Finset.mem_insert_of_mem hJ))
    have hIc := hT I (Finset.mem_insert_self _ _)
    by_cases hA : ∀ ε : R, 0 < ε → ∃ b ∈ I, 0 < b ∧ b < ε
    · by_cases hex : ∃ a ∈ I, 0 < a
      · obtain ⟨a, haI, ha⟩ := hex
        refine ⟨a, ha, Or.inl ?_⟩
        intro t ht hta
        obtain ⟨b, hbI, hb0, hbt⟩ := hA t ht
        simp only [Finset.mem_insert, Set.mem_iUnion, exists_prop]
        exact ⟨I, Or.inl rfl, hIc.out hbI haI ⟨hbt.le, hta.le⟩⟩
      · exfalso
        obtain ⟨b, hbI, hb0, _⟩ := hA 1 one_pos
        exact hex ⟨b, hbI, hb0⟩
    · push_neg at hA
      obtain ⟨ε, hε, hεI⟩ := hA
      rcases h' with h' | h'
      · refine ⟨ε', hε', Or.inl ?_⟩
        intro t ht hlt
        have := h' t ht hlt
        simp only [Finset.mem_insert, Set.mem_iUnion, exists_prop] at this ⊢
        obtain ⟨J, hJ, htJ⟩ := this
        exact ⟨J, Or.inr hJ, htJ⟩
      · refine ⟨min ε ε', lt_min hε hε', Or.inr ?_⟩
        intro t ht hlt hmem
        simp only [Finset.mem_insert, Set.mem_iUnion, exists_prop] at hmem
        obtain ⟨J, hJ, htJ⟩ := hmem
        rcases hJ with rfl | hJ
        · exact absurd (lt_of_lt_of_le hlt (min_le_left _ _)) (not_lt.mpr (hεI t htJ ht))
        · exact h' t ht (lt_of_lt_of_le hlt (min_le_right _ _))
            (by simp only [Set.mem_iUnion, exists_prop]; exact ⟨J, hJ, htJ⟩)

private lemma semi_def {R : Type*} [Field R] [LinearOrder R] (f : R → R) {s : Set (R × R)}
    (hs : Semialgebraic s) : Definable f 2 {z : Fin 2 → R | (z 0, z 1) ∈ s} := by
  induction hs with
  | zero p =>
    have : {z : Fin 2 → R | (z 0, z 1) ∈ {z : R × R | MvPolynomial.eval ![z.1, z.2] p = 0}} =
        {z | MvPolynomial.eval z p = 0} := by
      ext z
      have hz : (![z 0, z 1] : Fin 2 → R) = z := by funext i; fin_cases i <;> rfl
      simp [hz]
    rw [this]; exact Definable.zero p
  | pos p =>
    have : {z : Fin 2 → R | (z 0, z 1) ∈ {z : R × R | 0 < MvPolynomial.eval ![z.1, z.2] p}} =
        {z | 0 < MvPolynomial.eval z p} := by
      ext z
      have hz : (![z 0, z 1] : Fin 2 → R) = z := by funext i; fin_cases i <;> rfl
      simp [hz]
    rw [this]; exact Definable.pos p
  | compl h ih => exact Definable.compl ih
  | inter h1 h2 ih1 ih2 => exact Definable.inter ih1 ih2

theorem OMA.solution : type_of% @OMA.S_mo_91928.main := by
  intro R _ _ _ _ f hom s hs
  have hS := semi_def f hs
  have hG : Definable f 2 {x : Fin 2 → R | x 1 = f (x 0)} := Definable.graph 1 0
  have hP := Definable.proj (Definable.inter hS hG)
  obtain ⟨T, hTc, hTeq⟩ := hom _ hP
  have key : ∀ t : R, (t, f t) ∈ s ↔ t ∈ ⋃ I ∈ T, I := by
    intro t
    have h := congrArg (fun S => (fun _ : Fin 1 => t) ∈ S) hTeq
    simp only [Set.mem_setOf_eq, eq_iff_iff] at h
    rw [← h]
    constructor
    · intro hts
      refine ⟨f t, ?_, ?_⟩
      · exact hts
      · rfl
    · rintro ⟨y, hy1, hy2⟩
      have e : y = f t := hy2
      subst e
      exact hy1
  obtain ⟨ε, hε, h | h⟩ := finunion_germ T (fun I hI => hTc I hI)
  · left
    exact ⟨ε, hε, fun t ht hlt => (key t).mpr (h t ht hlt)⟩
  · right
    refine ⟨ε, hε, fun t ht hlt => ?_⟩
    show (t, f t) ∈ sᶜ
    intro hm
    exact h t ht hlt ((key t).mp hm)
