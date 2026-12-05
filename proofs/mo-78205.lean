import OMAStatements.S_mo_78205
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_78205.main := by
  intro n x u hx hu
  have key : ∀ (a b : Fin (n+1) → ℝ), (∀ j, 0 < a j) → ∀ i,
      ∑ j, a j * (OMA.S_mo_78205.axis x i j - (-b j / a j)) ^ 2
        = a i * x i ^ 2 + 2 * b i * x i + ∑ j, b j ^ 2 / a j := by
    intro a b ha i
    have h1 : ∀ j, a j * (OMA.S_mo_78205.axis x i j - (-b j / a j)) ^ 2
        = (if j = i then a i * x i ^ 2 + 2 * b i * x i else 0) + b j ^ 2 / a j := by
      intro j
      have := (ha j).ne'
      unfold OMA.S_mo_78205.axis
      split_ifs with h
      · subst h; field_simp; ring
      · field_simp; ring
    rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_add_distrib]
    simp
  constructor
  · rintro ⟨a, c, t, r, hr, ha, h⟩
    refine ⟨a, fun j => -(a j * c j), t, r - ∑ j, (-(a j * c j)) ^ 2 / a j, ha, fun i => ?_⟩
    obtain ⟨ht, hs, hg⟩ := h i
    refine ⟨ht, ?_, fun j => ?_⟩
    · have k := key a (fun j => -(a j * c j)) ha i
      have e : ∀ j, -(-(a j * c j)) / a j = c j := fun j => by
        have := (ha j).ne'; field_simp
      simp only [e] at k
      linarith
    · have := hg j
      linarith
  · rintro ⟨a, b, t, s, ha, h⟩
    have hpos : ∀ i, 0 < ∑ j, (t i * u i j) ^ 2 / a j := by
      intro i
      have : ∃ j, u i j ≠ 0 := by
        by_contra hc
        push Not at hc
        have := hu i
        simp [hc] at this
      obtain ⟨j0, hj0⟩ := this
      apply Finset.sum_pos'
      · intro j _; exact div_nonneg (sq_nonneg _) (ha j).le
      · exact ⟨j0, Finset.mem_univ _, div_pos (by have := (h i).1; positivity) (ha j0)⟩
    have hr : ∀ i, ∑ j, a j * (OMA.S_mo_78205.axis x i j - (-b j / a j)) ^ 2
        = ∑ j, (t i * u i j) ^ 2 / a j := by
      intro i
      apply Finset.sum_congr rfl
      intro j _
      have := (ha j).ne'
      have e := (h i).2.2 j
      have : a j * (OMA.S_mo_78205.axis x i j - (-b j / a j)) ^ 2
          = (a j * OMA.S_mo_78205.axis x i j + b j) ^ 2 / a j := by field_simp; ring
      rw [this, e]
    refine ⟨a, fun j => -b j / a j, t, ∑ j, (t 0 * u 0 j) ^ 2 / a j, hpos 0, ha, fun i => ⟨(h i).1, ?_, fun j => ?_⟩⟩
    · have := (h i).2.1
      have h0 := (h 0).2.1
      have k1 := key a b ha i
      have k0 := key a b ha 0
      have r1 := hr i
      have r0 := hr 0
      linarith
    · have := (ha j).ne'
      have e := (h i).2.2 j
      rw [← e]; field_simp; ring
