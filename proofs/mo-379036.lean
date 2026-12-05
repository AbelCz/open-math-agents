import OMAStatements.S_mo_379036
import Mathlib

open Polynomial

noncomputable section
namespace OMA.D379036

abbrev A : Type := ℤ_[2]

instance : HenselianLocalRing A where
  is_henselian := by
    intro f hf a₀ h₁ h₂
    exact HenselianRing.is_henselian (I := IsLocalRing.maximalIdeal A) f hf a₀ h₁ (h₂.map _)

abbrev R : Type := Localization.Away (C (2 : A) : A[X])

abbrev x : R := algebraMap A[X] R X

abbrev S : Type := Localization.Away x

instance : Algebra.FiniteType A R := by
  have : Algebra.FiniteType A A[X] := inferInstance
  have : Algebra.IsStandardSmooth A[X] R := Algebra.IsStandardSmooth.localization_away (C (2 : A))
  have : Algebra.FiniteType A[X] R := inferInstance
  exact Algebra.FiniteType.trans (S := A[X]) inferInstance this

instance : Algebra.FiniteType A S := by
  have : Algebra.FiniteType R S := inferInstance
  exact Algebra.FiniteType.trans (S := R) inferInstance this

instance : Algebra.Smooth R S := by
  have : Algebra.IsStandardSmooth R S := Algebra.IsStandardSmooth.localization_away x
  infer_instance

end OMA.D379036
end

open OMA.D379036 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_379036.main) := by
  intro h
  have hu : IsUnit (algebraMap A R (2 : A)) := by
    have := IsLocalization.Away.algebraMap_isUnit (S := R) (C (2 : A) : A[X])
    simpa [IsScalarTower.algebraMap_apply A A[X] R] using this
  have hs : Subsingleton (R ⧸ (IsLocalRing.maximalIdeal A).map (algebraMap A R)) := by
    rw [Ideal.Quotient.subsingleton_iff]
    refine Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ (x := (2 : A)) ?_) hu
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    simpa using PadicInt.p_nonunit (p := 2)
  let s0 : S →+* R ⧸ (IsLocalRing.maximalIdeal A).map (algebraMap A R) :=
    { toFun := fun _ => 0
      map_one' := Subsingleton.elim _ _
      map_mul' := fun _ _ => Subsingleton.elim _ _
      map_zero' := rfl
      map_add' := fun _ _ => Subsingleton.elim _ _ }
  obtain ⟨g, hg⟩ := h A R S ⟨s0, RingHom.ext fun _ => Subsingleton.elim _ _⟩
  have hx : IsUnit x := by
    have := (IsLocalization.Away.algebraMap_isUnit (S := S) x).map g
    have e : g (algebraMap R S x) = x := RingHom.congr_fun hg x
    rwa [e] at this
  let φ0 : A[X] →+* ℚ_[2] := eval₂RingHom (PadicInt.Coe.ringHom) 0
  have h2 : IsUnit (φ0 (C (2 : A))) := by
    have e : φ0 (C (2 : A)) = 2 := by
      rw [show φ0 (C (2 : A)) = PadicInt.Coe.ringHom (2 : A) from eval₂_C _ _]
      exact map_ofNat PadicInt.Coe.ringHom 2
    rw [e]
    exact isUnit_iff_ne_zero.mpr two_ne_zero
  let φ : R →+* ℚ_[2] := IsLocalization.Away.lift (C (2 : A)) h2
  have : φ x = 0 := by
    simp [φ, x, IsLocalization.Away.lift, φ0]
  have := hx.map φ
  rw [‹φ x = 0›] at this
  exact not_isUnit_zero this
