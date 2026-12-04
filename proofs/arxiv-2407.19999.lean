import OMAStatements.S_arxiv_2407_19999
import Mathlib

open OMA.S_arxiv_2407_19999 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2407_19999.main := by
  intro R M N _ _ _ _ _ _ _ _ _
  ext r
  constructor
  · rintro ⟨n, a, b, hab⟩
    refine ⟨⟨n, a.comp (LinearMap.inl R M N), (LinearMap.fst R M N).comp b, ?_⟩,
      ⟨n, a.comp (LinearMap.inr R M N), (LinearMap.snd R M N).comp b, ?_⟩⟩
    · intro x
      have := hab (x, 0)
      simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.fst_apply, this]
      rfl
    · intro x
      have := hab (0, x)
      simp only [LinearMap.comp_apply, LinearMap.inr_apply, LinearMap.snd_apply, this]
      rfl
  · rintro ⟨⟨n, a1, b1, h1⟩, ⟨m, a2, b2, h2⟩⟩
    let e : (Fin (n + m) → R) ≃ₗ[R] (Fin n → R) × (Fin m → R) :=
      (LinearEquiv.funCongrLeft R R finSumFinEquiv).trans
        (LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin m) R R)
    refine ⟨n + m, e.symm.toLinearMap.comp (a1.prodMap a2),
      (b1.prodMap b2).comp e.toLinearMap, ?_⟩
    intro x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      LinearMap.prodMap_apply, h1, h2]
    rfl
