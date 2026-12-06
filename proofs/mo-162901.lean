import OMAStatements.S_mo_162901
import Mathlib
open OMA.S_mo_162901

theorem OMA.solution : type_of% @OMA.S_mo_162901.main := by
  intro X d d₀ α β hd hd₀ ⟨hα, hαβ, hrel⟩
  obtain ⟨hd0, hds, hdt⟩ := hd
  obtain ⟨hd00, hd0s, hd0t⟩ := hd₀
  refine ⟨fun x y => ?_, fun x y z => ?_⟩
  · have h := hrel x y x
    unfold defect at h
    have e1 : d x x = 0 := (hd0 x x).2 rfl
    have e2 : d₀ x x = 0 := (hd00 x x).2 rfl
    rw [e1, e2, hds y x, hd0s y x] at h
    constructor <;> linarith [h.1, h.2]
  · have h := hrel x y z
    have n1 : 0 ≤ defect d x y z := by unfold defect; linarith [hdt x y z]
    have n2 : 0 ≤ defect d₀ x y z := by unfold defect; linarith [hd0t x y z]
    constructor
    · intro h0
      have : α * defect d₀ x y z ≤ 0 := by rw [← h0]; exact h.1
      nlinarith
    · intro h0
      have : defect d x y z ≤ 0 := by have := h.2; rw [h0] at this; linarith
      linarith
