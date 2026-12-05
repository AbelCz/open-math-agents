import OMAStatements.S_mo_96275
import Mathlib

open OMA.S_mo_96275 in
theorem OMA.solution : type_of% @OMA.S_mo_96275.main := by
  intro E _ _ _ F _ _ A B i hA hi hcomm r hrB hrmin
  have hcomm' : ∀ v, A (i v) = i (B v) := fun v => by
    have := congrArg (fun f => f v) hcomm
    simpa using this
  have hrA : isEigenvalue A r := by
    obtain ⟨v, hv, hBv⟩ := hrB
    refine ⟨i v, ?_, ?_⟩
    · intro h
      exact hv (hi (by simpa using h))
    · rw [hcomm', hBv, map_smul]
  have hinv : ∀ y ∈ (LinearMap.range i)ᗮ, A y ∈ (LinearMap.range i)ᗮ := by
    intro y hy
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨v, rfl⟩
    rw [← hA, hcomm']
    exact Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self i (B v)) hy
  constructor
  · rintro ⟨_, hmin⟩ s x hx hx0 hAx
    exact hmin s ⟨x, hx0, hAx⟩
  · intro H
    refine ⟨hrA, ?_⟩
    rintro s ⟨x, hx0, hAx⟩
    have hK : IsCompl (LinearMap.range i) (LinearMap.range i)ᗮ :=
      Submodule.isCompl_orthogonal _
    have hx : x ∈ LinearMap.range i ⊔ (LinearMap.range i)ᗮ := by
      rw [hK.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨x1, hx1, x2, hx2, rfl⟩ := Submodule.mem_sup.mp hx
    have hA1 : A x1 ∈ LinearMap.range i := by
      obtain ⟨v, rfl⟩ := hx1
      exact ⟨B v, (hcomm' v).symm⟩
    have hz : A x1 - s • x1 ∈ LinearMap.range i :=
      Submodule.sub_mem _ hA1 (Submodule.smul_mem _ _ hx1)
    have hz2 : A x2 - s • x2 ∈ (LinearMap.range i)ᗮ :=
      Submodule.sub_mem _ (hinv x2 hx2) (Submodule.smul_mem _ _ hx2)
    have hsum : (A x1 - s • x1) + (A x2 - s • x2) = 0 := by
      rw [map_add, smul_add] at hAx
      rw [sub_add_sub_comm, hAx, sub_self]
    have hz3 : A x1 - s • x1 ∈ (LinearMap.range i)ᗮ := by
      have : A x1 - s • x1 = -(A x2 - s • x2) := eq_neg_of_add_eq_zero_left hsum
      rw [this]
      exact Submodule.neg_mem _ hz2
    have hz0 : A x1 - s • x1 = 0 :=
      inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal hz hz3)
    have hz20 : A x2 - s • x2 = 0 := by
      rw [hz0, zero_add] at hsum; exact hsum
    by_cases h2 : x2 = 0
    · subst h2
      have hx10 : x1 ≠ 0 := by simpa using hx0
      obtain ⟨v, rfl⟩ := hx1
      have hv : v ≠ 0 := fun h => hx10 (by simp [h])
      have hBv : B v = s • v := by
        apply hi
        rw [← hcomm', map_smul]
        exact sub_eq_zero.mp hz0
      exact hrmin s ⟨v, hv, hBv⟩
    · exact H s x2 hx2 h2 (sub_eq_zero.mp hz20)
