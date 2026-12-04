import OMAStatements.S_mo_136038
import Mathlib

namespace Fab3

open Polynomial AlgebraicGeometry CategoryTheory

abbrev R := (ZMod 2)[X]

noncomputable def g : R[X] := X ^ 2 - C X

lemma g_monic : g.Monic := monic_X_pow_sub_C _ (by norm_num)

lemma g_natDegree : g.natDegree = 2 := natDegree_X_pow_sub_C

lemma g_irr : Irreducible g := by
  apply irreducible_of_eisenstein_criterion (P := Ideal.span {(X : R)})
  · exact (Ideal.span_singleton_prime X_ne_zero).mpr prime_X
  · rw [g_monic.leadingCoeff, Ideal.mem_span_singleton]
    intro h
    exact not_isUnit_X (isUnit_of_dvd_one h)
  · intro n hn
    rw [degree_eq_natDegree g_monic.ne_zero, g_natDegree] at hn
    have hn2 : n < 2 := by exact_mod_cast hn
    interval_cases n
    · simp [g, Ideal.mem_span_singleton]
    · simp [g, coeff_X_pow, coeff_C]
  · rw [degree_eq_natDegree g_monic.ne_zero, g_natDegree]; norm_num
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    have h0 : g.coeff 0 = -X := by simp [g]
    rw [h0, dvd_neg]
    intro h
    have := natDegree_le_of_dvd h X_ne_zero
    simp at this
  · exact g_monic.isPrimitive

abbrev S := AdjoinRoot g

instance : IsDomain S := AdjoinRoot.isDomain_of_prime g_irr.prime
instance : Module.Free R S := g_monic.free_adjoinRoot
instance : Module.Finite R S := g_monic.finite_adjoinRoot
instance : IsNoetherianRing S :=
  inferInstanceAs (IsNoetherianRing (R[X] ⧸ Ideal.span {g}))

lemma finrank_S : Module.finrank R S = 2 := by
  rw [(AdjoinRoot.powerBasis' g_monic).finrank, AdjoinRoot.powerBasis'_dim, g_natDegree]

lemma two_S : (2 : S) = 0 := by
  have h : (2 : S) = algebraMap R S 2 := (map_ofNat _ 2).symm
  have h2 : (2 : R) = 0 := CharTwo.two_eq_zero
  rw [h]
  exact h2 ▸ map_zero _

theorem key (φ : S →+* S) (h : φ.comp (algebraMap R S) = algebraMap R S) :
    φ = RingHom.id S := by
  let ψ : S →ₐ[R] S := { φ with commutes' := fun r => RingHom.congr_fun h r }
  have hr : (AdjoinRoot.root g) ^ 2 = algebraMap R S X := by
    have : AdjoinRoot.mk g (X ^ 2 - C X) = 0 := AdjoinRoot.mk_self
    simp only [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at this
    exact sub_eq_zero.mp this
  have h1 : (φ (AdjoinRoot.root g)) ^ 2 = (AdjoinRoot.root g) ^ 2 := by
    rw [← map_pow, hr]
    exact RingHom.congr_fun h X
  have h2 : (φ (AdjoinRoot.root g) - AdjoinRoot.root g) ^ 2 = 0 := by
    rw [sub_sq, h1, two_S]; ring_nf
    rw [show (AdjoinRoot.root g) ^ 2 * 2 = (AdjoinRoot.root g) ^ 2 * (2 : S) by norm_num, two_S,
      mul_zero]
  have h3 : φ (AdjoinRoot.root g) = AdjoinRoot.root g := sub_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp h2)
  have hψ : ψ = AlgHom.id R S := AdjoinRoot.algHom_ext h3
  refine RingHom.ext fun x => ?_
  exact congrArg (fun k : S →ₐ[R] S => k x) hψ

end Fab3

open AlgebraicGeometry CategoryTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_136038.main) := by
  intro H
  let φ : CommRingCat.of Fab3.R ⟶ CommRingCat.of Fab3.S :=
    CommRingCat.ofHom (algebraMap Fab3.R Fab3.S)
  haveI : IsFinite (Spec.map φ) :=
    (IsFinite.SpecMap_iff φ).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  haveI : Flat (Spec.map φ) :=
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  obtain ⟨σ, h1, h2, h3⟩ := H (Spec (.of Fab3.S)) (Spec (.of Fab3.R)) (Spec.map φ) (fun y => by
    rw [Scheme.Hom.finrank_SpecMap_algebraMap Fab3.R Fab3.S y,
      Module.rankAtStalk_eq_finrank_of_free]
    exact Fab3.finrank_S)
  apply h3
  obtain ⟨τ, rfl⟩ := Spec.map_surjective σ
  rw [← Spec.map_comp] at h1
  have h4 := Spec.map_injective h1
  have h5 : τ = 𝟙 _ := by
    apply CommRingCat.hom_ext
    exact Fab3.key τ.hom (congrArg CommRingCat.Hom.hom h4)
  rw [h5]; simp
