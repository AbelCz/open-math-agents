import OMAStatements.S_mo_228422
import Mathlib

namespace Son18

lemma sq_one (ε : ℤˣ) : (ε : ℤ) * (ε : ℤ) = 1 := by
  rcases Int.units_eq_one_or ε with h | h <;> simp [h]

end Son18

theorem OMA.solution : type_of% @OMA.S_mo_228422.main := by
  intro G _ _ α χ
  constructor
  · rintro ⟨h1, hc, hl⟩
    refine ⟨{ toFun := fun g => χ g ^ (α g : ℤ)
              map_one' := by simp [h1]
              map_mul' := ?_ }, fun g => ?_, ?_⟩
    · intro g h
      have ha := Son18.sq_one (α g)
      have hb := Son18.sq_one (α h)
      show χ (g * h) ^ ((α (g * h) : ℤˣ) : ℤ) = χ g ^ (α g : ℤ) * χ h ^ (α h : ℤ)
      rw [hl g h, map_mul, Units.val_mul, mul_zpow, ← zpow_mul, ← zpow_mul]
      have e1 : (α h : ℤ) * ((α g : ℤ) * (α h : ℤ)) = (α g : ℤ) := by
        calc _ = (α g : ℤ) * ((α h : ℤ) * (α h : ℤ)) := by ring
          _ = _ := by rw [hb]; ring
      have e2 : (α g : ℤ) * ((α g : ℤ) * (α h : ℤ)) = (α h : ℤ) := by
        calc _ = (α h : ℤ) * ((α g : ℤ) * (α g : ℤ)) := by ring
          _ = _ := by rw [ha]; ring
      rw [e1, e2]
    · show χ g = (χ g ^ (α g : ℤ)) ^ (α g : ℤ)
      rw [← zpow_mul, Son18.sq_one, zpow_one]
    · intro ρ hρ
      refine MonoidHom.ext fun g => ?_
      have ha := Son18.sq_one (α g)
      have := hρ g
      show ρ g = χ g ^ (α g : ℤ)
      rw [this, ← zpow_mul, ha, zpow_one]
  · rintro ⟨ρ, hρ, -⟩
    have hχ : χ = fun g => ρ g ^ (α g : ℤ) := funext hρ
    subst hχ
    refine ⟨by simp, fun g h => ?_, fun g h => ?_⟩
    · simp only [map_mul, Units.val_mul]
      rw [mul_comm (ρ g), mul_comm (α g : ℤ)]
    · have ha := Son18.sq_one (α g)
      have hb := Son18.sq_one (α h)
      simp only [map_mul, Units.val_mul]
      rw [← zpow_mul, ← zpow_mul, mul_zpow, mul_comm (α h : ℤ)]
