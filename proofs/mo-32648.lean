import OMAStatements.S_mo_32648
import Mathlib

open OMA.S_mo_32648 in
theorem OMA.solution : type_of% @OMA.S_mo_32648.main := by
  intro G _ p hp χ hχ f F hqF hmap g
  have hpow : ∀ x : Multiplicative (ZMod p), x ^ p = 1 := by
    intro x
    apply Multiplicative.toAdd.injective
    simp
  have hker : ∀ g, q G p g = 1 → χ g = 1 := by
    intro g hg
    have h1 : (QuotientGroup.mk' (Powers G p)) (Abelianization.of g) = 1 := hg
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h1
    obtain ⟨a, ha⟩ := h1
    have h2 : χ g = Abelianization.lift χ (Abelianization.of g) := by simp
    rw [h2, ← ha, powMonoidHom_apply, map_pow, hpow]
  have hN : ∀ g, g ∈ χ.ker ↔ q G p g ∈ χ.ker.map (q G p) := by
    intro g
    constructor
    · intro h; exact Subgroup.mem_map_of_mem _ h
    · rintro ⟨n, hn, hqn⟩
      have h3 : q G p (g * n⁻¹) = 1 := by
        rw [map_mul, map_inv, hqn]; exact mul_inv_cancel _
      have h4 := hker _ h3
      have hn' : χ n = 1 := MonoidHom.mem_ker.mp hn
      rw [MonoidHom.mem_ker]
      rw [map_mul, map_inv, hn'] at h4
      simpa using h4
  rw [hN (f g), hN g, hqF]
  constructor
  · intro h
    rw [← hmap] at h
    obtain ⟨y, hy, hFy⟩ := h
    have : y = q G p g := F.injective hFy
    rwa [← this]
  · intro h
    rw [← hmap]
    exact Subgroup.mem_map_of_mem F.toMonoidHom h
