import OMAStatements.S_mo_63949
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_63949.main := by
  intro p x hpx
  have hev : ∀ y, p < y → deriv (fun z : ℝ => |z - p|) y = 1 := by
    intro y hy
    have heq : (fun z : ℝ => |z - p|) =ᶠ[nhds y] fun z => z - p := by
      filter_upwards [Ioi_mem_nhds hy] with z hz
      exact abs_of_pos (sub_pos.2 hz)
    rw [heq.deriv_eq]
    simp
  refine ⟨hev x hpx, ?_⟩
  have h2 : deriv (fun z : ℝ => |z - p|) =ᶠ[nhds x] fun _ => (1 : ℝ) := by
    filter_upwards [Ioi_mem_nhds hpx] with z hz
    exact hev z hz
  rw [h2.deriv_eq]
  simp
