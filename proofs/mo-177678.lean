import OMAStatements.S_mo_177678

open OMA.S_mo_177678 FreeAbelianGroup

lemma c_zpow_surj {n : ℤ} (hn : n ≠ 0) : Function.Surjective (fun a : ℂˣ => a ^ n) := by
  intro u
  have hm : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (u : ℂ) (Nat.pos_of_ne_zero hm)
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [zero_pow hm] at hw
    exact u.ne_zero hw.symm
  let v : ℂˣ := Units.mk0 w hw0
  have hv : v ^ n.natAbs = u := Units.ext (by simpa [v] using hw)
  rcases Int.natAbs_eq n with h | h
  · refine ⟨v, ?_⟩
    show v ^ n = u
    rw [h, zpow_natCast]; exact hv
  · refine ⟨v⁻¹, ?_⟩
    show v⁻¹ ^ n = u
    rw [h, zpow_neg, zpow_natCast, inv_pow, inv_inv]; exact hv

noncomputable instance divC : DivisibleBy (Additive ℂˣ) ℤ :=
  divisibleByOfSMulRightSurj (A := Additive ℂˣ) (α := ℤ) (fun {n} hn => c_zpow_surj hn)

theorem OMA.solution : type_of% @OMA.S_mo_177678.main := by
  intro G _ _ K b hb j
  have hrel : ∀ x y z : G, of (x, y) + of (x * y, z) - (of (x, y * z) + of (y, z)) ∈ relations G :=
    fun x y z => AddSubgroup.subset_closure ⟨x, y, z, rfl⟩
  constructor
  · intro hker
    let φ0 := (QuotientAddGroup.lift j.ker (FreeAbelianGroup.lift b) hker).comp
      (QuotientAddGroup.quotientKerEquivRange j).symm.toAddMonoidHom
    have hφ0 : ∀ z, φ0 (j.rangeRestrict z) = FreeAbelianGroup.lift b z := by
      intro z
      have : (QuotientAddGroup.quotientKerEquivRange j).symm (j.rangeRestrict z)
          = (QuotientAddGroup.mk z : _ ⧸ j.ker) := by
        rw [AddEquiv.symm_apply_eq]; rfl
      simp only [φ0, AddMonoidHom.comp_apply, AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe]
      rw [this]; rfl
    obtain ⟨ψ, hψ⟩ := Module.Baer.extension_property_addMonoidHom (Module.Baer.of_divisible (Additive ℂˣ))
      j.range.subtype Subtype.val_injective φ0
    refine ⟨fun p => ψ (QuotientAddGroup.mk (of p)), ?_, fun _ => 0, ?_⟩
    · intro x y z
      have h0 : (QuotientAddGroup.mk' (relations G)) (of (x, y) + of (x * y, z) - (of (x, y * z) + of (y, z))) = 0 :=
        (QuotientAddGroup.eq_zero_iff _).mpr (hrel x y z)
      have h1 := congrArg ψ h0
      simp only [map_sub, map_add, map_zero] at h1
      show ψ (QuotientAddGroup.mk (of (x, y))) + ψ (QuotientAddGroup.mk (of (x * y, z))) =
        ψ (QuotientAddGroup.mk (of (x, y * z))) + ψ (QuotientAddGroup.mk (of (y, z)))
      exact sub_eq_zero.mp (by simpa using h1)
    · intro x y
      have hj : j (of (x, y)) = QuotientAddGroup.mk (of ((x : G), (y : G))) := by
        simp [j]
      have h2 := hφ0 (of (x, y))
      have h3 : ψ (j (of (x, y))) = φ0 (j.rangeRestrict (of (x, y))) := by
        rw [← hψ]; rfl
      rw [hj] at h3
      rw [FreeAbelianGroup.lift_apply_of] at h2
      show ψ (QuotientAddGroup.mk (of ((x : G), (y : G)))) - b (x, y) = 0 + 0 - 0
      rw [h3, h2]; simp
  · rintro ⟨a, ha, c, hc⟩ z hz
    classical
    let c' : G → Additive ℂˣ := fun g => if h : g ∈ K then c ⟨g, h⟩ else 0
    let a' : G × G → Additive ℂˣ := fun p => a p - (c' p.1 + c' p.2 - c' (p.1 * p.2))
    have ha' : Cocycle a' := by
      intro x y z
      have := ha x y z
      simp only [a']
      rw [mul_assoc]
      have h0 := sub_eq_zero.mpr this
      rw [← sub_eq_zero, ← h0]
      abel
    have hk : relations G ≤ (FreeAbelianGroup.lift a').ker := by
      apply (AddSubgroup.closure_le _).mpr
      rintro r ⟨x, y, z, rfl⟩
      simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, map_add, FreeAbelianGroup.lift_apply_of]
      exact sub_eq_zero.mpr (ha' x y z)
    have hz' : (FreeAbelianGroup.map fun p : K × K => ((p.1 : G), (p.2 : G))) z ∈ relations G := by
      have : (QuotientAddGroup.mk' (relations G))
          ((FreeAbelianGroup.map fun p : K × K => ((p.1 : G), (p.2 : G))) z) = 0 := hz
      exact (QuotientAddGroup.eq_zero_iff _).mp this
    have h5 := hk hz'
    have hcomp : (FreeAbelianGroup.lift a').comp
        (FreeAbelianGroup.map fun p : K × K => ((p.1 : G), (p.2 : G))) = FreeAbelianGroup.lift b := by
      apply FreeAbelianGroup.lift_ext
      intro p
      obtain ⟨x, y⟩ := p
      simp only [AddMonoidHom.comp_apply, FreeAbelianGroup.map_of_apply, FreeAbelianGroup.lift_apply_of, a']
      have := hc x y
      have e1 : c' (x : G) = c x := by simp [c']
      have e2 : c' (y : G) = c y := by simp [c']
      have e3 : c' ((x : G) * (y : G)) = c (x * y) := by
        have : ((x : G) * (y : G)) = ((x * y : K) : G) := rfl
        rw [this]
        have hm : ((x * y : K) : G) ∈ K := (x * y).2
        show (if h : ((x * y : K) : G) ∈ K then c ⟨_, h⟩ else 0) = _
        rw [dif_pos hm]
      simp only [e1, e2, e3]
      rw [← this]; abel
    have := congrArg (fun f => f z) hcomp
    simp only [AddMonoidHom.comp_apply] at this
    rw [AddMonoidHom.mem_ker, ← this]
    exact h5
