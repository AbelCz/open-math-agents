import OMAStatements.S_arxiv_1901_08393
import Mathlib

-- Credit: @AbelCz

open OMA.S_arxiv_1901_08393 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1901_08393.main := by
  intro E _ _ energy load trial ue ud c C hc hC hsym henergy hload hdiscrete hex hgal
  have hpi : (4 * Real.pi) ≠ 0 := by positivity
  have hud : load ud = energy ud ud := (hgal ud hdiscrete).symm
  have hue : load ue = energy ue ue := (hex ue).symm
  have hcross : energy ue ud = load ud := hex ud
  have hne : ud ≠ 0 := by
    rintro h0
    obtain ⟨w, hw, hlw⟩ := hload
    apply hlw
    rw [← hgal w hw, h0]
    simp
  have hnorm : 0 < ‖ud‖ := norm_pos_iff.2 hne
  have hpos : 0 < load ud := by
    rw [hud]
    exact lt_of_lt_of_le (by positivity) (henergy ud).1
  have hexp : energy (ue - ud) (ue - ud) = load ue - load ud := by
    simp only [map_sub, LinearMap.sub_apply]
    rw [hsym ud ue, hcross, ← hud, ← hue]
    ring
  have hge : 0 ≤ energy (ue - ud) (ue - ud) :=
    le_trans (by positivity) (henergy (ue - ud)).1
  refine ⟨?_, ?_, ?_, (henergy _).1, (henergy _).2⟩
  · unfold capacity; positivity
  · unfold capacity
    rw [hexp] at hge
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · unfold capacity
    rw [hexp]
    field_simp
