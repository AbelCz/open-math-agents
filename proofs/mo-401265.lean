import OMAStatements.S_mo_401265
import Mathlib

open scoped LaurentSeries in
theorem OMA.solution : type_of% @OMA.S_mo_401265.main := by
  intro k _ _ p hp _
  intro K x
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) x)
    hp.out.pos
  refine ⟨a, ha, ?_⟩
  intro L
  rintro ⟨D, hD⟩
  have hα : (⟨a, IntermediateField.mem_adjoin_simple_self K a⟩ : L) ^ p = algebraMap K L x :=
    Subtype.ext ha
  have h1 := hD x
  rw [← hα, Derivation.leibniz_pow] at h1
  have hx : LaurentSeries.hasseDeriv k 1 x = 1 := by
    show LaurentSeries.hasseDeriv k 1 (HahnSeries.single 1 1) = 1
    rw [LaurentSeries.hasseDeriv_single]
    simp
  have hpL : ((p : ℕ) : L) = 0 := by
    have h0 : ((p : ℕ) : k) = 0 := CharP.cast_eq_zero k p
    have hK : ((p : ℕ) : K) = 0 := by
      rw [← map_natCast (algebraMap k K), h0, map_zero]
    rw [← map_natCast (algebraMap K L), hK, map_zero]
  rw [nsmul_eq_mul, hpL, zero_mul, hx, map_one] at h1
  exact zero_ne_one h1
