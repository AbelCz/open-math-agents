import OMAStatements.S_mo_236562
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_236562.main := by
  intro X F C h0 hadd hC p
  constructor
  · rintro ⟨c, hc, t, ht⟩
    have : p = c := by
      calc p = F 0 p := (h0 p).symm
        _ = F (-t + t) p := by rw [neg_add_cancel]
        _ = F (-t) (F t p) := hadd _ _ _
        _ = F (-t) c := by rw [ht]
        _ = c := hC c hc _
    rw [this]; exact hc
  · intro hp
    exact ⟨p, hp, 0, h0 p⟩
