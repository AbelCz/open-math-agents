import OMAStatements.S_mo_375576
import Mathlib

open OMA.S_mo_375576

lemma N_top (A : Type) [CommRing A] (u : Aˣ) (hu : IsUnit ((u : A) ^ 2 - 1)) : N A = ⊤ := by
  rw [eq_top_iff]
  intro a _
  obtain ⟨w, hw⟩ := hu.exists_right_inv
  have : a = ((u : A) ^ 2 * (w * a) - w * a) := by
    have h1 : ((u : A) ^ 2 - 1) * w = 1 := hw
    calc a = (((u : A) ^ 2 - 1) * w) * a := by rw [h1, one_mul]
      _ = _ := by ring
  rw [this]
  exact AddSubgroup.subset_closure ⟨u, w * a, rfl⟩

lemma N_small (A : Type) [CommRing A] (h : ∀ u : Aˣ, (u : A) ^ 2 = 1) : N A = ⊥ := by
  rw [eq_bot_iff]
  apply (AddSubgroup.closure_le _).mpr
  rintro x ⟨u, a, rfl⟩
  simp [h u]

theorem OMA.solution : type_of% @OMA.S_mo_375576.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro A _ ⟨u, hu⟩
    exact N_top A u hu
  · rintro A _ _ ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd⟩
    classical
    have : ∃ x : IsLocalRing.ResidueField A, x ≠ 0 ∧ x ^ 2 ≠ 1 := by
      by_contra hcon
      push_neg at hcon
      have hall : ∀ x : IsLocalRing.ResidueField A, x = 0 ∨ x = 1 ∨ x = -1 := by
        intro x
        by_cases hx : x = 0
        · exact Or.inl hx
        · have := hcon x hx
          have h2 : (x - 1) * (x + 1) = 0 := by linear_combination this
          rcases mul_eq_zero.mp h2 with h | h
          · exact Or.inr (Or.inl (sub_eq_zero.mp h))
          · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h))
      have hs : ({a, b, c, d} : Finset (IsLocalRing.ResidueField A)) ⊆ {0, 1, -1} := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact hall x
      have hcard : ({a, b, c, d} : Finset (IsLocalRing.ResidueField A)).card = 4 := by
        simp [Finset.card_insert_of_notMem, *]
      have := Finset.card_le_card hs
      have h3 : ({0, 1, -1} : Finset (IsLocalRing.ResidueField A)).card ≤ 3 := Finset.card_le_three
      omega
    obtain ⟨x, hx0, hx2⟩ := this
    obtain ⟨u0, hu0⟩ := IsLocalRing.residue_surjective x
    have hu : IsUnit u0 := by
      rw [← IsLocalRing.residue_ne_zero_iff_isUnit]; rw [hu0]; exact hx0
    have hu2 : IsUnit (u0 ^ 2 - 1) := by
      rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
      simp only [map_sub, map_pow, map_one, hu0]
      exact sub_ne_zero.mpr hx2
    exact N_top A hu.unit (by simpa using hu2)
  · exact N_small (ZMod 3) (by decide)
  · exact N_small (ZMod 2) (by decide)
