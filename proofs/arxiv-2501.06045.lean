import OMAStatements.S_arxiv_2501_06045

namespace OMA.Fab

open TensorProduct Coalgebra

universe u v w

variable {k : Type u} {H : Type v} {C : Type w} [Field k] [Ring H] [HopfAlgebra k H]
  [AddCommGroup C] [Module k C] [Coalgebra k C]

lemma L_iff (π : H →ₗc[k] C) (A : Submodule k H)
    (hA : ∀ x ∈ A, comul (R := k) x ∈ LinearMap.range (A.subtype.rTensor H)) :
    (∀ x ∈ A, π.toLinearMap.rTensor H (comul x) = π 1 ⊗ₜ[k] x) ↔
      ∀ x ∈ A, π x = counit (R := k) x • π 1 := by
  constructor
  · intro h x hx
    have e0 : ∀ t : H ⊗[k] H, (counit (R := k) (A := H)).lTensor C (π.toLinearMap.rTensor H t) =
        π.toLinearMap.rTensor k ((counit (R := k) (A := H)).lTensor H t) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp
      | add a b ha hb => simp only [map_add, ha, hb]
    have e1 := e0 (comul x)
    rw [h x hx, Coalgebra.lTensor_counit_comul] at e1
    have e2 := congrArg (TensorProduct.rid k C) e1
    simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, TensorProduct.rid_tmul] at e2
    simpa using e2.symm
  · intro h x hx
    obtain ⟨y, hy⟩ := hA x hx
    have hcomp : π.toLinearMap ∘ₗ A.subtype =
        (LinearMap.toSpanSingleton k C (π 1)) ∘ₗ (counit (R := k) (A := H)) ∘ₗ A.subtype := by
      ext a
      simp [h a a.2]
    have e1 : π.toLinearMap.rTensor H (comul x) = (π.toLinearMap ∘ₗ A.subtype).rTensor H y := by
      rw [LinearMap.rTensor_comp, LinearMap.comp_apply, hy]
    rw [e1, hcomp, LinearMap.rTensor_comp, LinearMap.rTensor_comp, LinearMap.comp_apply,
      LinearMap.comp_apply, hy, Coalgebra.rTensor_counit_comul]
    simp

lemma R_iff (π : H →ₗc[k] C) (B : Submodule k H)
    (hB : ∀ x ∈ B, comul (R := k) x ∈ LinearMap.range (B.subtype.lTensor H)) :
    (∀ x ∈ B, π.toLinearMap.lTensor H (comul x) = x ⊗ₜ[k] π 1) ↔
      ∀ x ∈ B, π x = counit (R := k) x • π 1 := by
  constructor
  · intro h x hx
    have e0 : ∀ t : H ⊗[k] H, (counit (R := k) (A := H)).rTensor C (π.toLinearMap.lTensor H t) =
        π.toLinearMap.lTensor k ((counit (R := k) (A := H)).rTensor H t) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp
      | add a b ha hb => simp only [map_add, ha, hb]
    have e1 := e0 (comul x)
    rw [h x hx, Coalgebra.rTensor_counit_comul] at e1
    have e2 := congrArg (TensorProduct.lid k C) e1
    simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul] at e2
    simpa using e2.symm
  · intro h x hx
    obtain ⟨y, hy⟩ := hB x hx
    have hcomp : π.toLinearMap ∘ₗ B.subtype =
        (LinearMap.toSpanSingleton k C (π 1)) ∘ₗ (counit (R := k) (A := H)) ∘ₗ B.subtype := by
      ext a
      simp [h a a.2]
    have e1 : π.toLinearMap.lTensor H (comul x) = (π.toLinearMap ∘ₗ B.subtype).lTensor H y := by
      rw [LinearMap.lTensor_comp, LinearMap.comp_apply, hy]
    rw [e1, hcomp, LinearMap.lTensor_comp, LinearMap.lTensor_comp, LinearMap.comp_apply,
      LinearMap.comp_apply, hy, Coalgebra.lTensor_counit_comul]
    simp

lemma ker_iff (π : H →ₗc[k] C) (A : Submodule k H) (h1 : (1 : H) ∈ A) :
    (∀ x ∈ A, π x = counit (R := k) x • π 1) ↔
      A ⊓ LinearMap.ker (counit (R := k) (A := H)) ≤ LinearMap.ker π.toLinearMap := by
  constructor
  · rintro h x ⟨hxA, hxε⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker] at hxε
    rw [LinearMap.mem_ker]
    show π x = 0
    rw [h x hxA, hxε, zero_smul]
  · intro h x hx
    have hy : x - counit (R := k) x • (1 : H) ∈ A ⊓ LinearMap.ker (counit (R := k) (A := H)) := by
      refine ⟨A.sub_mem hx (A.smul_mem _ h1), ?_⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      simp
    have := h hy
    rw [LinearMap.mem_ker] at this
    have h2 : π (x - counit (R := k) x • (1 : H)) = 0 := this
    rw [map_sub, map_smul, sub_eq_zero] at h2
    exact h2

end OMA.Fab

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_06045.main := by
  intro k H C _ _ _ _ _ _ _ π _ A B hA hB
  refine ⟨OMA.Fab.L_iff π A hA, OMA.Fab.R_iff π B hB, fun h1 => ?_, fun h1 => ?_⟩
  · exact (OMA.Fab.L_iff π A hA).trans (OMA.Fab.ker_iff π A h1)
  · exact (OMA.Fab.R_iff π B hB).trans (OMA.Fab.ker_iff π B h1)
