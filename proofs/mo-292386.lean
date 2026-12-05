import OMAStatements.S_mo_292386
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_292386.main := by
  intro K V G _ _ _ _ ρ hinj H
  have key : ∀ g : G, g ≠ 1 → g * g = 1 → (↑(ρ g) : Module.End K V) = -1 := by
    intro g hg hgg
    obtain ⟨c, k, hck⟩ := H g 1
    rw [map_one, Units.val_one] at hck
    have haa : (↑(ρ g) : Module.End K V) * ↑(ρ g) = 1 := by
      rw [← Units.val_mul, ← map_mul, hgg, map_one, Units.val_one]
    by_cases hc : c = 0
    · subst hc
      rw [zero_smul] at hck
      exact eq_neg_of_add_eq_zero_left hck
    · exfalso
      have hprod : ((↑(ρ g) : Module.End K V) + 1) * (↑(ρ g) - 1) = 0 := by
        have : ((↑(ρ g) : Module.End K V) + 1) * (↑(ρ g) - 1) = ↑(ρ g) * ↑(ρ g) - 1 := by
          noncomm_ring
        rw [this, haa, sub_self]
      have hinv : (c⁻¹ • (↑(ρ k⁻¹) : Module.End K V)) * (↑(ρ g) + 1) = 1 := by
        rw [hck, smul_mul_smul_comm, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one,
          Units.val_one, inv_mul_cancel₀ hc, one_smul]
      have h1 : (↑(ρ g) : Module.End K V) - 1 = 0 := by
        calc (↑(ρ g) : Module.End K V) - 1
            = ((c⁻¹ • (↑(ρ k⁻¹) : Module.End K V)) * (↑(ρ g) + 1)) * (↑(ρ g) - 1) := by
              rw [hinv, one_mul]
          _ = (c⁻¹ • (↑(ρ k⁻¹) : Module.End K V)) * (((↑(ρ g) : Module.End K V) + 1) * (↑(ρ g) - 1)) := by
              rw [mul_assoc]
          _ = 0 := by rw [hprod, mul_zero]
      have h2 : ρ g = ρ 1 := by
        rw [map_one]; exact Units.ext (sub_eq_zero.1 h1)
      exact hg (hinj h2)
  intro g h hg hh hgg hhh
  apply hinj
  apply Units.ext
  rw [key g hg hgg, key h hh hhh]
