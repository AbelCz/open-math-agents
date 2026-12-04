import OMAStatements.S_mo_440333
import Mathlib

namespace Fab3
open OMA.S_mo_440333

noncomputable def f : ℕ → ℝ := fun n => if n = 0 then 1 else 0

theorem f_supp : (Function.support f).Finite := by
  refine (Set.finite_singleton 0).subset fun n hn => ?_
  by_contra h
  exact hn (by simp [f, show n ≠ 0 from h])

theorem H_f : H f = f := by
  funext s
  unfold H
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    simp [f, hn]

theorem Hk_f (k : ℕ) : H^[k] f = f := Function.iterate_fixed H_f k

end Fab3

theorem OMA.solution : type_of% @OMA.S_mo_440333.main := by
  constructor
  · intro h
    have h1 := h Fab3.f Fab3.f_supp 3 (by norm_num) 0
    rw [Fab3.Hk_f, tsum_eq_single 0] at h1
    · simp [Fab3.f] at h1
    · intro n hn
      simp [Fab3.f, hn]
  · intro h
    have h1 := h Fab3.f Fab3.f_supp
    rw [Fab3.Hk_f, Fab3.Hk_f, Fab3.H_f, tsum_eq_single 0] at h1
    · simp [Fab3.f] at h1
    · intro n hn
      simp [Fab3.f, hn]
