import OMAStatements.S_mo_253581
import Mathlib

open OMA.S_mo_253581

noncomputable def abF : FreeGroup (Fin 2) →* Multiplicative (Fin 2 → ℤ) :=
  FreeGroup.lift (fun i : Fin 2 => (Multiplicative.ofAdd (Pi.single i (1 : ℤ)) : Multiplicative (Fin 2 → ℤ)))

lemma abF_of (i : Fin 2) : abF (FreeGroup.of i) = Multiplicative.ofAdd (Pi.single i (1 : ℤ)) := by
  simp [abF]

lemma lemA {H : Type*} [CommGroup H] (f : FreeGroup (Fin 2) →* H) (w : FreeGroup (Fin 2)) :
    f w = f (FreeGroup.of 0) ^ (Multiplicative.toAdd (abF w) 0) *
      f (FreeGroup.of 1) ^ (Multiplicative.toAdd (abF w) 1) := by
  refine FreeGroup.induction_on w ?_ ?_ ?_ ?_
  · simp
  · intro i
    show f (FreeGroup.of i) = _
    rw [abF_of]
    fin_cases i <;> simp
  · intro i _
    show f (FreeGroup.of i)⁻¹ = _
    rw [map_inv, map_inv, abF_of]
    fin_cases i <;> simp
  · intro x y hx hy
    rw [map_mul, hx, hy]
    simp only [map_mul, toAdd_mul, Pi.add_apply, zpow_add]
    exact mul_mul_mul_comm _ _ _ _

noncomputable def Mσ (σ : MulAut (FreeGroup (Fin 2))) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j => Multiplicative.toAdd (abF (σ (FreeGroup.of i))) j

lemma M_mul (σ τ : MulAut (FreeGroup (Fin 2))) : Mσ (σ * τ) = Mσ τ * Mσ σ := by
  ext i j
  have h := lemA (abF.comp σ.toMonoidHom) (τ (FreeGroup.of i))
  have h2 := congrArg (fun z : Multiplicative (Fin 2 → ℤ) => Multiplicative.toAdd z j) h
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, toAdd_mul, toAdd_zpow, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul] at h2
  simp only [Mσ, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two, MulAut.mul_apply]
  rw [h2]

lemma M_one : Mσ 1 = 1 := by
  ext i j
  simp only [Mσ, Matrix.of_apply, MulAut.one_apply, abF_of, toAdd_ofAdd]
  fin_cases i <;> fin_cases j <;> simp

lemma det_M (σ : MulAut (FreeGroup (Fin 2))) : (Mσ σ).det = 1 ∨ (Mσ σ).det = -1 := by
  have h := M_mul σ σ⁻¹
  rw [mul_inv_cancel, M_one] at h
  have h2 := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_one] at h2
  have : IsUnit (Mσ σ).det := ⟨⟨(Mσ σ).det, (Mσ σ⁻¹).det, by rw [mul_comm]; exact h2.symm, h2.symm⟩, rfl⟩
  exact Int.isUnit_iff.1 this

abbrev GG := Multiplicative (Fin 2 → ZMod 5)

noncomputable def Dm (f : FreeGroup (Fin 2) →* GG) : ZMod 5 :=
  (Matrix.of fun i j => Multiplicative.toAdd (f (FreeGroup.of i)) j).det

lemma Dm_comp (f : FreeGroup (Fin 2) →* GG) (σ : MulAut (FreeGroup (Fin 2))) :
    Dm (f.comp σ.toMonoidHom) = ((Mσ σ).det : ZMod 5) * Dm f := by
  unfold Dm
  have : (Matrix.of fun i j => Multiplicative.toAdd ((f.comp σ.toMonoidHom) (FreeGroup.of i)) j)
      = ((Int.castRingHom (ZMod 5)).mapMatrix (Mσ σ)) *
        (Matrix.of fun i j => Multiplicative.toAdd (f (FreeGroup.of i)) j) := by
    ext i j
    have h := lemA f (σ (FreeGroup.of i))
    have h2 := congrArg (fun z : GG => Multiplicative.toAdd z j) h
    simp only [toAdd_mul, toAdd_zpow, Pi.add_apply, Pi.smul_apply] at h2
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Matrix.of_apply, Matrix.mul_apply,
      Fin.sum_univ_two, RingHom.mapMatrix_apply, Matrix.map_apply, Mσ, eq_intCast]
    rw [h2]
    simp [zsmul_eq_mul]
  rw [this, Matrix.det_mul, ← (Int.castRingHom (ZMod 5)).map_det]
  rfl

abbrev SS := {f : FreeGroup (Fin 2) →* GG // Function.Surjective f}

lemma Dm_inv (f : FreeGroup (Fin 2) →* GG) : Dm f⁻¹ = Dm f := by
  unfold Dm
  have : (Matrix.of fun i j => Multiplicative.toAdd (f⁻¹ (FreeGroup.of i)) j)
      = -(Matrix.of fun i j => Multiplicative.toAdd (f (FreeGroup.of i)) j) := by
    ext i j
    simp
  rw [this, Matrix.det_neg]
  simp

lemma inv_surj (f : FreeGroup (Fin 2) →* GG) (hf : Function.Surjective f) :
    Function.Surjective f⁻¹ := by
  intro y
  obtain ⟨x, hx⟩ := hf y⁻¹
  exact ⟨x, by simp [hx]⟩

open Classical in
noncomputable def phiFun (f : SS) : SS :=
  if (Dm f.1) ^ 2 = 1 then f else ⟨f.1⁻¹, inv_surj f.1 f.2⟩

lemma phiFun_invol (f : SS) : phiFun (phiFun f) = f := by
  unfold phiFun
  by_cases h : (Dm f.1) ^ 2 = 1
  · simp [h]
  · have h' : ¬ (Dm (f.1⁻¹)) ^ 2 = 1 := by rwa [Dm_inv]
    simp [h, h']

lemma phiFun_eq (f : SS) : (phiFun f).1 = if (Dm f.1) ^ 2 = 1 then f.1 else f.1⁻¹ := by
  unfold phiFun
  split_ifs <;> rfl

noncomputable def lift2 (a b : GG) : FreeGroup (Fin 2) →* GG := FreeGroup.lift ![a, b]

lemma lift2_of0 (a b : GG) : lift2 a b (FreeGroup.of 0) = a := by simp [lift2]
lemma lift2_of1 (a b : GG) : lift2 a b (FreeGroup.of 1) = b := by simp [lift2]

theorem OMA.solution : type_of% @OMA.S_mo_253581.main := by
  refine ⟨GG, inferInstance, inferInstance, ⟨phiFun, phiFun, phiFun_invol, phiFun_invol⟩, ?_, ?_⟩
  · intro σ f g hg
    have hD : Dm g.1 = ((Mσ σ).det : ZMod 5) * Dm f.1 := by
      rw [hg]; exact Dm_comp f.1 σ
    have hsq : (Dm g.1) ^ 2 = (Dm f.1) ^ 2 := by
      rw [hD]
      rcases det_M σ with h | h <;> simp [h]
    show (phiFun g).1 = (phiFun f).1.comp σ.toMonoidHom
    rw [phiFun_eq, phiFun_eq, hsq]
    split_ifs
    · exact hg
    · rw [hg]; ext x; simp
  · rintro ⟨α, hα⟩
    let e0 : GG := Multiplicative.ofAdd (Pi.single 0 (1 : ZMod 5))
    let e1 : GG := Multiplicative.ofAdd (Pi.single 1 (1 : ZMod 5))
    let e1' : GG := Multiplicative.ofAdd (Pi.single 1 (2 : ZMod 5))
    have key : ∀ t : ZMod 5, 3 * t * 2 = t := by decide
    have surj1 : Function.Surjective (lift2 e0 e1) := by
      intro y
      refine ⟨FreeGroup.of 0 ^ (Multiplicative.toAdd y 0).val *
        FreeGroup.of 1 ^ (Multiplicative.toAdd y 1).val, ?_⟩
      rw [map_mul, map_pow, map_pow, lift2_of0, lift2_of1]
      apply Multiplicative.toAdd.injective
      funext i
      simp only [toAdd_mul, toAdd_pow, Pi.add_apply, Pi.smul_apply, e0, e1, toAdd_ofAdd,
        nsmul_eq_mul]
      fin_cases i <;> simp [Pi.single_apply, -ZMod.natCast_val, ZMod.natCast_zmod_val]
    have surj2 : Function.Surjective (lift2 e0 e1') := by
      intro y
      refine ⟨FreeGroup.of 0 ^ (Multiplicative.toAdd y 0).val *
        FreeGroup.of 1 ^ (3 * Multiplicative.toAdd y 1).val, ?_⟩
      rw [map_mul, map_pow, map_pow, lift2_of0, lift2_of1]
      apply Multiplicative.toAdd.injective
      funext i
      simp only [toAdd_mul, toAdd_pow, Pi.add_apply, Pi.smul_apply, e0, e1', toAdd_ofAdd,
        nsmul_eq_mul]
      fin_cases i
      · simp [Pi.single_apply, -ZMod.natCast_val, ZMod.natCast_zmod_val]
      · simp [Pi.single_apply, -ZMod.natCast_val, ZMod.natCast_zmod_val, key]
    have hD1 : Dm (lift2 e0 e1) = 1 := by
      simp [Dm, lift2_of0, lift2_of1, Matrix.det_fin_two, e0, e1]
    have hD2 : Dm (lift2 e0 e1') = 2 := by
      simp [Dm, lift2_of0, lift2_of1, Matrix.det_fin_two, e0, e1']
    have h1 := hα ⟨lift2 e0 e1, surj1⟩
    change (phiFun ⟨lift2 e0 e1, surj1⟩).1 = _ at h1
    rw [phiFun_eq] at h1
    simp only [hD1, one_pow, if_true] at h1
    have hid : ∀ x : GG, α x = x := by
      intro y
      obtain ⟨x, hx⟩ := surj1 y
      have := congrArg (fun φ : FreeGroup (Fin 2) →* GG => φ x) h1
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] at this
      rw [hx] at this
      exact this.symm
    have h2 := hα ⟨lift2 e0 e1', surj2⟩
    change (phiFun ⟨lift2 e0 e1', surj2⟩).1 = _ at h2
    rw [phiFun_eq] at h2
    have hne : ¬ ((2 : ZMod 5)) ^ 2 = 1 := by decide
    simp only [hD2, hne, if_false] at h2
    have h3 := congrArg (fun φ : FreeGroup (Fin 2) →* GG => φ (FreeGroup.of 1)) h2
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MonoidHom.inv_apply, lift2_of1] at h3
    rw [hid] at h3
    have h4 := congrArg (fun z : GG => Multiplicative.toAdd z 1) h3
    simp [e1'] at h4
    revert h4
    decide
