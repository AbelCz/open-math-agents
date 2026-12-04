import OMAStatements.S_mo_321551
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_321551.main := by
  intro L _ ρ hρ h x y z hxz
  have hle : x ⊔ (y ⊓ z) ≤ (x ⊔ y) ⊓ z :=
    le_inf (sup_le_sup_left inf_le_left x) (sup_le hxz inf_le_right)
  have e1 : x ⊓ (y ⊓ z) = x ⊓ y := by
    apply le_antisymm
    · exact le_inf inf_le_left (inf_le_right.trans inf_le_left)
    · exact le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans hxz))
  have e2 : (x ⊔ y) ⊔ z = y ⊔ z := by
    apply le_antisymm
    · exact sup_le (sup_le (hxz.trans le_sup_right) le_sup_left) le_sup_right
    · exact sup_le (le_sup_right.trans le_sup_left) le_sup_right
  have h1 := h x (y ⊓ z)
  have h2 := h (x ⊔ y) z
  have h3 := h x y
  have h4 := h y z
  rw [e1] at h1
  rw [e2] at h2
  have heq : ρ (x ⊔ (y ⊓ z)) = ρ ((x ⊔ y) ⊓ z) := by linarith
  rcases hle.eq_or_lt with h5 | h5
  · exact h5
  · exact absurd heq (hρ h5).ne
