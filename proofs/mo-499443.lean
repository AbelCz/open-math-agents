import OMAStatements.S_mo_499443
import Mathlib

open OMA.S_mo_499443

private lemma cls_le_iff {R : Type} [CommRing R] (a : R) (ha : IsNilpotent a) (k : ℕ) :
    nilpotencyClass a ≤ k ↔ a ^ k = 0 := by
  constructor
  · intro h
    exact pow_eq_zero_of_le h (pow_nilpotencyClass ha)
  · intro h
    exact Nat.sInf_le h

private lemma cls_neg {R : Type} [CommRing R] (a : R) (ha : IsNilpotent a) :
    nilpotencyClass (-a) = nilpotencyClass a := by
  have h1 : ∀ b : R, IsNilpotent b → nilpotencyClass (-b) ≤ nilpotencyClass b := by
    intro b hb
    rw [cls_le_iff (-b) hb.neg]
    rw [neg_pow, pow_nilpotencyClass hb, mul_zero]
  exact le_antisymm (h1 a ha) (by simpa using h1 (-a) ha.neg)

private lemma deg_neg {R : Type} [CommRing R] (a : R) : deg (-a) = deg a := by
  unfold deg
  by_cases h : IsNilpotent a
  · rw [if_pos h.neg, if_pos h, cls_neg a h]
  · have : ¬ IsNilpotent (-a) := fun h' => h (by simpa using h'.neg)
    rw [if_neg this, if_neg h]

theorem OMA.solution : type_of% @OMA.S_mo_499443.main := by
  intro R _
  by_cases hs : Subsingleton R
  · have hde : ∀ x y : R, de x y = 0 := by
      intro x y
      have : x - y = 0 := Subsingleton.elim _ _
      simp [de, deg, this]
    refine ⟨fun x y => ?_, fun x y => ?_, fun x y z => ?_⟩
    · simp [hde, Subsingleton.elim x y]
    · simp [hde]
    · simp [hde]
  · haveI : Nontrivial R := not_subsingleton_iff_nontrivial.mp hs
    have hdeg0 : ∀ r : R, deg r - 1 = 0 ↔ r = 0 := by
      intro r
      unfold deg
      by_cases h : IsNilpotent r
      · rw [if_pos h]
        have hle : (nilpotencyClass r : ℕ∞) - 1 = 0 ↔ nilpotencyClass r ≤ 1 := by
          constructor
          · intro h0
            have : ((nilpotencyClass r - 1 : ℕ) : ℕ∞) = 0 := by
              rw [ENat.natCast_sub]; simpa using h0
            have := Nat.cast_eq_zero.mp this
            omega
          · intro h0
            have : nilpotencyClass r - 1 = 0 := by omega
            rw [← ENat.natCast_one, ← ENat.natCast_sub, this]; rfl
        rw [hle, cls_le_iff r h 1, pow_one]
      · rw [if_neg h]
        have ht : (⊤ : ℕ∞) - 1 = ⊤ := by simp
        rw [ht]
        constructor
        · intro h0; exact absurd h0 (by simp)
        · rintro rfl; exact absurd IsNilpotent.zero h
    refine ⟨fun x y => ?_, fun x y => ?_, fun x y z => ?_⟩
    · unfold de
      rw [hdeg0, sub_eq_zero]
    · unfold de
      rw [← deg_neg (x - y), neg_sub]
    · unfold de
      by_cases hxy : IsNilpotent (x - y)
      · by_cases hyz : IsNilpotent (y - z)
        · have hxz : IsNilpotent (x - z) := by
            have := Commute.isNilpotent_add (Commute.all _ _) hxy hyz
            simpa using this
          have hc1 : 0 < nilpotencyClass (x - y) := (pos_nilpotencyClass_iff).mpr hxy
          have hc2 : 0 < nilpotencyClass (y - z) := (pos_nilpotencyClass_iff).mpr hyz
          have hle : nilpotencyClass (x - z) ≤ nilpotencyClass (x - y) + nilpotencyClass (y - z) - 1 := by
            rw [cls_le_iff _ hxz]
            have e : x - z = (x - y) + (y - z) := by ring
            rw [e]
            exact Commute.add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero (Commute.all _ _)
              (pow_nilpotencyClass hxy) (pow_nilpotencyClass hyz) (by omega)
          unfold deg
          rw [if_pos hxz, if_pos hxy, if_pos hyz]
          rw [← ENat.natCast_one, ← ENat.natCast_sub, ← ENat.natCast_sub, ← ENat.natCast_sub, ← Nat.cast_add]
          exact_mod_cast (by omega : nilpotencyClass (x - z) - 1 ≤
            nilpotencyClass (x - y) - 1 + (nilpotencyClass (y - z) - 1))
        · have : deg (y - z) - 1 = ⊤ := by
            unfold deg; rw [if_neg hyz]; simp
          rw [this]; simp
      · have : deg (x - y) - 1 = ⊤ := by
          unfold deg; rw [if_neg hxy]; simp
        rw [this]; simp
