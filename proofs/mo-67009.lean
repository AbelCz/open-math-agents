import OMAStatements.S_mo_67009
import Mathlib

open OMA.S_mo_67009

namespace Son67009

variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]

noncomputable def eps (k G : Type) [Field k] [Group G] : MonoidAlgebra k G →ₐ[k] k :=
  MonoidAlgebra.lift k k G (1 : G →* k)

lemma act_id (ρ : Representation k G V) (h : MonoidAlgebra k G) :
    MulOpposite.unop (endActionAlgHom ρ h) LinearMap.id = (eps k G h) • LinearMap.id := by
  induction h using MonoidAlgebra.induction_linear with
  | zero => simp
  | add h₁ h₂ ih₁ ih₂ => simp [map_add, add_smul, ih₁, ih₂]
  | single g c =>
    simp only [eps, endActionAlgHom, MonoidAlgebra.lift_single, conjMonoidHom, MonoidHom.coe_mk,
      OneHom.coe_mk, MonoidHom.one_apply, MulOpposite.unop_smul, MulOpposite.unop_op,
      LinearMap.smul_apply, smul_eq_mul, mul_one]
    congr 1
    ext v
    simp [conjLinearMap]

lemma mk_eq_iff (ρ : Representation k G V) (h₁ h₂ : MonoidAlgebra k G) :
    (annEnd ρ).ringCon.mk' h₁ = (annEnd ρ).ringCon.mk' h₂ ↔
      endActionAlgHom ρ h₁ = endActionAlgHom ρ h₂ := by
  constructor
  · intro hh
    have hrel : (annEnd ρ).ringCon h₁ h₂ := Quotient.exact hh
    have hmem : h₁ - h₂ ∈ annEnd ρ := ((annEnd ρ).rel_iff h₁ h₂).mp hrel
    rw [annEnd, TwoSidedIdeal.mem_ker] at hmem
    exact sub_eq_zero.mp (by simpa [map_sub] using hmem)
  · intro hh
    apply Quotient.sound
    show (annEnd ρ).ringCon h₁ h₂
    refine ((annEnd ρ).rel_iff h₁ h₂).mpr ?_
    rw [annEnd, TwoSidedIdeal.mem_ker]
    simp [map_sub, hh]

lemma mem_annI (ρ : Representation k G V) (h : MonoidAlgebra k G) :
    (annEnd ρ).ringCon.mk' h ∈ annI ρ ↔ (eps k G h) • (LinearMap.id : Module.End k V) = 0 := by
  unfold annI
  rw [TwoSidedIdeal.mem_mk']
  constructor
  · intro H
    have := H h rfl
    rwa [act_id] at this
  · intro H h' hh'
    rw [mk_eq_iff] at hh'
    rw [hh', act_id]
    exact H


/-- the central idempotent -/
noncomputable def e (k G : Type) [Field k] [Group G] [Fintype G] : MonoidAlgebra k G :=
  ((Fintype.card G : k)⁻¹) • ∑ g : G, MonoidAlgebra.of k G g

lemma sum_single_mul [Fintype G] (g : G) (c : k) :
    ∑ x : G, MonoidAlgebra.single (x * g) c = c • ∑ x : G, MonoidAlgebra.of k G x := by
  rw [Fintype.sum_equiv (Equiv.mulRight g) (fun x => MonoidAlgebra.single (x * g) c)
    (fun x => MonoidAlgebra.single x c) (fun x => rfl)]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single']

lemma sum_mul_single [Fintype G] (g : G) (c : k) :
    ∑ x : G, MonoidAlgebra.single (g * x) c = c • ∑ x : G, MonoidAlgebra.of k G x := by
  rw [Fintype.sum_equiv (Equiv.mulLeft g) (fun x => MonoidAlgebra.single (g * x) c)
    (fun x => MonoidAlgebra.single x c) (fun x => rfl)]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single']

lemma e_mul [Fintype G] (h : MonoidAlgebra k G) : e k G * h = eps k G h • e k G := by
  induction h using MonoidAlgebra.induction_linear with
  | zero => simp
  | add h₁ h₂ ih₁ ih₂ => simp [mul_add, add_smul, ih₁, ih₂]
  | single g c =>
    have h1 : eps k G (MonoidAlgebra.single g c) = c := by simp [eps]
    have h2 : (∑ x : G, MonoidAlgebra.of k G x) * MonoidAlgebra.single g c =
        ∑ x : G, MonoidAlgebra.single (x * g) c := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [MonoidAlgebra.of_apply]
    unfold e
    rw [h1, smul_mul_assoc, h2, sum_single_mul, smul_comm]

lemma mul_e [Fintype G] (h : MonoidAlgebra k G) : h * e k G = eps k G h • e k G := by
  induction h using MonoidAlgebra.induction_linear with
  | zero => simp
  | add h₁ h₂ ih₁ ih₂ => simp [add_mul, add_smul, ih₁, ih₂]
  | single g c =>
    have h1 : eps k G (MonoidAlgebra.single g c) = c := by simp [eps]
    have h2 : MonoidAlgebra.single g c * (∑ x : G, MonoidAlgebra.of k G x) =
        ∑ x : G, MonoidAlgebra.single (g * x) c := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [MonoidAlgebra.of_apply]
    unfold e
    rw [h1, mul_smul_comm, h2, sum_mul_single, smul_comm]

lemma eps_e [Fintype G] (hc : (Fintype.card G : k) ≠ 0) : eps k G (e k G) = 1 := by
  unfold e
  simp [eps, map_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  field_simp

end Son67009

theorem OMA.solution : type_of% @OMA.S_mo_67009.main := by
  intro k G V _ _ _ _ _ _ ρ hc
  open Son67009 in
  let mk := (annEnd ρ).ringCon.mk'
  have hsurj : Function.Surjective mk := (annEnd ρ).ringCon.mk'_surjective
  let L : TwoSidedIdeal (QuotAlg ρ) := TwoSidedIdeal.mk'
    {x | ∃ c : k, x = mk (c • e k G)}
    ⟨0, by simp⟩
    (by
      rintro x y ⟨a, rfl⟩ ⟨b, rfl⟩
      exact ⟨a + b, by simp [add_smul]⟩)
    (by
      rintro x ⟨a, rfl⟩
      exact ⟨-a, by simp⟩)
    (by
      rintro x y ⟨a, rfl⟩
      obtain ⟨h, rfl⟩ := hsurj x
      refine ⟨a * eps k G h, ?_⟩
      rw [← map_mul, mul_smul_comm, mul_e, smul_smul, mul_comm])
    (by
      rintro x y ⟨a, rfl⟩
      obtain ⟨h, rfl⟩ := hsurj y
      refine ⟨a * eps k G h, ?_⟩
      rw [← map_mul, smul_mul_assoc, e_mul, smul_smul])
  have hLmem : ∀ y, y ∈ L ↔ ∃ c : k, y = mk (c • e k G) := fun y => by
    simp only [L, TwoSidedIdeal.mem_mk', Set.mem_setOf_eq]
  refine ⟨L, ?_, ?_⟩
  · intro I hIL hIA y hy
    have hyL := (hLmem y).1 (hIL hy)
    have hyA := hIA hy
    obtain ⟨c, rfl⟩ := hyL
    have h1 := (mem_annI ρ (c • e k G)).1 hyA
    rw [map_smul, eps_e hc, smul_eq_mul, mul_one] at h1
    show _ ∈ (⊥ : TwoSidedIdeal (QuotAlg ρ))
    rw [TwoSidedIdeal.mem_bot]
    by_cases hc0 : c = 0
    · subst hc0; simp
    · have hid : (LinearMap.id : Module.End k V) = 0 := by
        have := congrArg (fun f : Module.End k V => c⁻¹ • f) h1
        simpa [smul_smul, inv_mul_cancel₀ hc0] using this
      have hV : Subsingleton V := ⟨fun a b => by
        have ha := LinearMap.congr_fun hid a
        have hb := LinearMap.congr_fun hid b
        simp at ha hb
        rw [ha, hb]⟩
      have : Subsingleton (Module.End k V) := inferInstance
      have : Subsingleton (Module.End k (Module.End k V)) := inferInstance
      have : mk (c • e k G) = mk 0 := (mk_eq_iff ρ _ _).2 (Subsingleton.elim _ _)
      rw [this]; simp
  · refine codisjoint_iff_le_sup.2 ?_
    intro y _
    obtain ⟨h, rfl⟩ := hsurj y
    have hA : mk (h - eps k G h • e k G) ∈ annI ρ := by
      rw [mem_annI, map_sub, map_smul, eps_e hc, smul_eq_mul, mul_one, sub_self, zero_smul]
    have hL' : mk (eps k G h • e k G) ∈ L := (hLmem _).2 ⟨_, rfl⟩
    have := TwoSidedIdeal.add_mem _ (TwoSidedIdeal.mem_sup_left hL') (TwoSidedIdeal.mem_sup_right hA)
    rwa [← map_add, add_sub_cancel] at this
