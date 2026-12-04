import OMAStatements.S_mo_92986
import Mathlib

namespace Fab3

open OMA.S_mo_92986

lemma incl_intCast (p : ℕ) (k : ℤ) :
    inclusion p (k : ZMod p) = (((p : ℤ) * k : ℤ) : ZMod (p ^ 2)) := by
  unfold inclusion
  rw [ZMod.lift_coe]
  simp

lemma proj_eq (p : ℕ) (i : ZMod p) (y : ZMod (p ^ 2)) :
    projection p i y =
      i * ZMod.castHom (show p ∣ p ^ 2 by rw [pow_two]; exact dvd_mul_right p p) (ZMod p) y :=
  rfl

lemma proj_intCast (p : ℕ) (i : ZMod p) (m : ℤ) :
    projection p i (m : ZMod (p ^ 2)) = i * (m : ZMod p) := by
  rw [proj_eq, map_intCast]

lemma incl_inj (p : ℕ) [hp : Fact p.Prime] : Function.Injective (inclusion p) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
  rw [incl_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h : (p : ℤ) * p ∣ p * k := by
    have e : ((p ^ 2 : ℕ) : ℤ) = (p : ℤ) * p := by push_cast; ring
    rwa [e] at hx
  exact (mul_dvd_mul_iff_left (by exact_mod_cast hp.out.ne_zero)).mp h

lemma comp_zero (p : ℕ) (i : ZMod p) : (projection p i).comp (inclusion p) = 0 := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
  rw [AddMonoidHom.comp_apply, incl_intCast, proj_intCast]
  push_cast
  simp

lemma ker_sub (p : ℕ) (i : (ZMod p)ˣ) (y : ZMod (p ^ 2)) (h : projection p i y = 0) :
    ∃ x, inclusion p x = y := by
  obtain ⟨m, rfl⟩ := ZMod.intCast_surjective y
  rw [proj_intCast] at h
  have h0 : (m : ZMod p) = 0 := (Units.mul_right_eq_zero i).mp h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  obtain ⟨k, rfl⟩ := h0
  exact ⟨(k : ZMod p), incl_intCast p k⟩

lemma proj_surj (p : ℕ) (i : (ZMod p)ˣ) : Function.Surjective (projection p i) := by
  intro z
  obtain ⟨y, hy⟩ := ZMod.castHom_surjective
    (show p ∣ p ^ 2 by rw [pow_two]; exact dvd_mul_right p p) ((↑i⁻¹ : ZMod p) * z)
  refine ⟨y, ?_⟩
  rw [proj_eq, hy, Units.mul_inv_cancel_left]

lemma isCok (p : ℕ) (i : (ZMod p)ˣ) : IsCokernel (inclusion p) (projection p i) := by
  refine ⟨comp_zero p i, ?_⟩
  intro D _ g hg
  have hsurj := proj_surj p i
  have hinv : Function.RightInverse (Function.surjInv hsurj) (projection p i) :=
    Function.surjInv_eq hsurj
  have hk : (projection p i).ker ≤ g.ker := by
    intro y hy
    obtain ⟨x, rfl⟩ := ker_sub p i y (AddMonoidHom.mem_ker.mp hy)
    exact AddMonoidHom.mem_ker.mpr (DFunLike.congr_fun hg x)
  have h1 : ((projection p i).liftOfRightInverse (Function.surjInv hsurj) hinv ⟨g, hk⟩).comp
      (projection p i) = g :=
    AddMonoidHom.liftOfRightInverse_comp _ _ hinv ⟨g, hk⟩
  refine ⟨_, h1, ?_⟩
  intro u hu
  apply AddMonoidHom.ext
  intro z
  obtain ⟨y, rfl⟩ := hsurj z
  exact (DFunLike.congr_fun hu y).trans (DFunLike.congr_fun h1 y).symm

end Fab3

open OMA.S_mo_92986 in
theorem OMA.solution : type_of% @OMA.S_mo_92986.main := by
  intro p hp
  haveI := hp
  refine ⟨Fab3.incl_inj p, fun i => Fab3.isCok p i, ?_⟩
  intro i j
  constructor
  · let e : ZMod p ≃+ ZMod p :=
      { toFun := fun x => (↑(j * i⁻¹) : ZMod p) * x
        invFun := fun x => (↑(j * i⁻¹)⁻¹ : ZMod p) * x
        left_inv := fun x => Units.inv_mul_cancel_left _ _
        right_inv := fun x => Units.mul_inv_cancel_left _ _
        map_add' := fun x y => mul_add _ _ _ }
    refine ⟨e, ?_⟩
    apply AddMonoidHom.ext
    intro y
    show (↑(j * i⁻¹) : ZMod p) * projection p i y = projection p j y
    rw [Fab3.proj_eq, Fab3.proj_eq, Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]
  · constructor
    · rintro ⟨e, he1, he2⟩
      have h1 := DFunLike.congr_fun he1 (1 : ZMod p)
      have h2 := DFunLike.congr_fun he2 (1 : ZMod (p ^ 2))
      simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom] at h1 h2
      have hincl1 : inclusion p 1 = (p : ZMod (p ^ 2)) := by
        have := Fab3.incl_intCast p 1
        simpa using this
      rw [hincl1] at h1
      have hp1 : (p : ZMod (p ^ 2)) = p • (1 : ZMod (p ^ 2)) := by simp
      rw [hp1, map_nsmul, nsmul_eq_mul, nsmul_eq_mul, mul_one] at h1
      obtain ⟨m, hm⟩ := ZMod.intCast_surjective (e 1)
      rw [← hm] at h1 h2
      have h3 : (((p : ℤ) * m - p : ℤ) : ZMod (p ^ 2)) = 0 := by
        push_cast
        rw [h1, sub_self]
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h3
      have h4 : (p : ℤ) * p ∣ p * (m - 1) := by
        have e2 : ((p ^ 2 : ℕ) : ℤ) = (p : ℤ) * p := by push_cast; ring
        rw [e2] at h3
        have e3 : (p : ℤ) * (m - 1) = p * m - p := by ring
        rwa [e3]
      have h5 : (p : ℤ) ∣ m - 1 :=
        (mul_dvd_mul_iff_left (by exact_mod_cast hp.out.ne_zero)).mp h4
      have h6 : ((m - 1 : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h5
      have h7 : (m : ZMod p) = 1 := by
        push_cast at h6
        exact sub_eq_zero.mp h6
      have h8 : projection p i (1 : ZMod (p ^ 2)) = i := by
        have := Fab3.proj_intCast p i 1
        simpa using this
      rw [Fab3.proj_intCast, h7, mul_one, h8] at h2
      exact Units.ext h2.symm
    · rintro rfl
      exact ⟨AddEquiv.refl _, rfl, rfl⟩
