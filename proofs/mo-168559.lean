import OMAStatements.S_mo_168559
import Mathlib

open OMA.S_mo_168559 in
theorem OMA.solution : type_of% @OMA.S_mo_168559.main := by
  let ψ : FreeGroup (Fin 2) →* DihedralGroup 0 :=
    FreeGroup.lift fun i => DihedralGroup.sr ((i : ℕ) : ZMod 0)
  have hψα : ψ.comp α = 1 := by
    refine FreeGroup.ext_hom _ _ fun i => ?_
    simp [α, ψ, pow_two]
  have hmem : ∀ x ∈ α.range, ψ x = 1 := by
    rintro x ⟨y, rfl⟩
    have := congrArg (fun φ : FreeGroup (Fin 2) →* DihedralGroup 0 => φ y) hψα
    simpa using this
  have hab : ψ ab = DihedralGroup.r 1 := by
    simp [ab, ψ]
  have main1 : ∀ j k : ℕ, j ≠ k → (ab ^ j)⁻¹ * ab ^ k ∉ α.range := by
    intro j k hjk hm
    have h1 := hmem _ hm
    rw [map_mul, map_inv, map_pow, map_pow, hab] at h1
    simp at h1
    rw [DihedralGroup.one_def] at h1
    have h2 : (-(j : ZMod 0) + k) = 0 := by injection h1
    have h2' : (-(j : ℤ) + k) = 0 := h2
    omega
  refine ⟨main1, ?_⟩
  by_contra hne
  have hfin := Subgroup.index_ne_zero_iff_finite.1 hne
  have hinj : Function.Injective (fun k : ℕ => (QuotientGroup.mk (ab ^ k) : FreeGroup (Fin 2) ⧸ α.range)) := by
    intro j k h
    by_contra hjk
    exact main1 j k hjk (QuotientGroup.eq.1 h)
  haveI : Infinite (FreeGroup (Fin 2) ⧸ α.range) := Infinite.of_injective _ hinj
  exact not_finite (FreeGroup (Fin 2) ⧸ α.range)
