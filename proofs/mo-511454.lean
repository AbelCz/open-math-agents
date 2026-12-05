import OMAStatements.S_mo_511454
import Mathlib

open Bialgebra Algebra.TensorProduct TensorProduct

namespace Son18Kac

abbrev G := ZMod 2 × ZMod 2
abbrev Hs := AddMonoidAlgebra ℂ G

noncomputable def swapHom : G →+ G := (AddEquiv.prodComm).toAddMonoidHom

noncomputable def phi : Hs →+* Hs :=
  (AddMonoidAlgebra.mapDomainRingHom ℂ swapHom).comp
    (AddMonoidAlgebra.mapRingHom G (starRingEnd ℂ))

@[simp] lemma phi_single (g : G) (r : ℂ) :
    phi (AddMonoidAlgebra.single g r) = AddMonoidAlgebra.single g.swap (starRingEnd ℂ r) := by
  simp [phi, swapHom]


open AddMonoidAlgebra in
lemma phi_phi (x : Hs) : phi (phi x) = x := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single g r => simp [Prod.swap_swap]

open AddMonoidAlgebra in
lemma phi_smul (r : ℂ) (x : Hs) : phi (r • x) = (starRingEnd ℂ r) • phi x := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single g s =>
    rw [AddMonoidAlgebra.smul_single]
    simp [AddMonoidAlgebra.smul_single]

noncomputable instance : StarRing Hs where
  star := phi
  star_involutive := phi_phi
  star_mul a b := by
    show phi (a * b) = phi b * phi a
    rw [map_mul, mul_comm]
  star_add := map_add phi

instance : StarModule ℂ Hs where
  star_smul := phi_smul


open AddMonoidAlgebra in
lemma comul_single' (g : G) (r : ℂ) :
    Coalgebra.comul (R := ℂ) (single g r : Hs) = r • (single g 1 ⊗ₜ[ℂ] single g 1) := by
  rw [AddMonoidAlgebra.comul_single]
  have h1 : (single g r : Hs) = r • single g 1 := by simp [AddMonoidAlgebra.smul_single]
  simp [Coalgebra.comul]
  rw [h1, TensorProduct.tmul_smul]

open AddMonoidAlgebra in
lemma kac_star (a : Hs) :
    comulAlgHom ℂ Hs (star a) = star (comulAlgHom ℂ Hs a) := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [star_add, map_add, map_add, hf, hg, star_add]
  | single g r =>
    show comulAlgHom ℂ Hs (phi (single g r)) = star (comulAlgHom ℂ Hs (single g r))
    rw [phi_single]
    simp only [comulAlgHom_apply]
    rw [comul_single', comul_single', star_smul]
    show _ = (starRingEnd ℂ r) • (phi (single g 1) ⊗ₜ[ℂ] phi (single g 1))
    simp


noncomputable def incl : ZMod 2 →+ G := AddMonoidHom.inl (ZMod 2) (ZMod 2)

noncomputable def F : AddMonoidAlgebra ℂ (ZMod 2) →ₐ[ℂ] Hs :=
  AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ incl

noncomputable def K : Subalgebra ℂ Hs := F.range

open AddMonoidAlgebra in
lemma F_single (x : ZMod 2) (r : ℂ) : F (single x r) = single (incl x) r := by
  simp [F]

open AddMonoidAlgebra in
lemma single_mem (x : ZMod 2) : (single (incl x) 1 : Hs) ∈ K :=
  ⟨single x 1, F_single x 1⟩

open AddMonoidAlgebra in
lemma coideal : ∀ k ∈ K, comulAlgHom ℂ Hs k ∈ Set.range (Algebra.TensorProduct.map (AlgHom.id ℂ Hs) K.val) := by
  rintro k ⟨y, rfl⟩
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add f g hf hg =>
    obtain ⟨a, ha⟩ := hf
    obtain ⟨b, hb⟩ := hg
    exact ⟨a + b, by rw [map_add, map_add, map_add, ha, hb]⟩
  | single x r =>
    show comulAlgHom ℂ Hs (F (single x r)) ∈ _
    rw [F_single]
    refine ⟨r • ((single (incl x) 1 : Hs) ⊗ₜ[ℂ] (⟨single (incl x) 1, single_mem x⟩ : K)), ?_⟩
    simp only [comulAlgHom_apply]
    rw [comul_single']
    simp

open AddMonoidAlgebra in
lemma star_not_mem : star (single (incl 1) 1 : Hs) ∉ K := by
  rintro ⟨y, hy⟩
  have h1 : star (single (incl 1) 1 : Hs) = single (0, 1) 1 := by
    show phi _ = _
    rw [phi_single]
    simp [incl]
  rw [h1] at hy
  have h2 := congrArg (fun z : Hs => z.coeff (0, 1)) hy
  have h3 : (F y).coeff (0, 1) = 0 := by
    show (Finsupp.mapDomain incl y.coeff) (0, 1) = 0
    apply Finsupp.mapDomain_notin_range
    rintro ⟨x, hx⟩
    have := congrArg Prod.fst hx
    simp [incl] at this
    subst this
    have h2 := congrArg Prod.snd hx
    simp [incl] at h2
  have h4 : (single (0, 1) (1 : ℂ) : Hs).coeff (0, 1) = 1 := by simp
  have h5 : (F y).coeff (0, 1) = 1 := by
    have : F y = single (0, 1) 1 := hy
    rw [this]; exact h4
  rw [h3] at h5
  exact zero_ne_one h5

end Son18Kac

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511454.main) := by
  intro h
  have hk := @h Son18Kac.Hs _ _ _ _ ⟨inferInstance, Son18Kac.kac_star⟩ Son18Kac.K Son18Kac.coideal
    _ (Son18Kac.single_mem 1)
  exact Son18Kac.star_not_mem hk
