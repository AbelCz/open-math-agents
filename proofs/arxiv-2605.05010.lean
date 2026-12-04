import OMAStatements.S_arxiv_2605_05010

-- Problem: Crossing limit cycles of discontinuous piecewise differential systems with Pleshkan's isochronous centers
-- Upstream: formal-conjectures statements/arxiv-2605.05010.lean:0 (declaration OMA.S_arxiv_2605_05010.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_05010.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y t hd hx hy
    have h := ((hx.pow 2).add (hy.pow 2)).div ((((hx.const_mul 2).mul hy).const_add 1)) hd
    refine h.congr_deriv ?_
    rw [div_eq_zero_iff]; left
    try simp only [Pi.add_apply, Pi.pow_apply, Pi.mul_apply, Pi.sub_apply]
    ring
  · intro x y t hd hx hy
    have h := (((hx.pow 2).add (hy.pow 2)).pow 2).div ((((hx.const_mul 4).mul hy).const_add 1)) hd
    refine h.congr_deriv ?_
    rw [div_eq_zero_iff]; left
    try simp only [Pi.add_apply, Pi.pow_apply, Pi.mul_apply, Pi.sub_apply]
    ring
  · intro x y t hd hx hy
    have h := ((((hx.pow 2).add (hy.pow 2)).sub ((hx.pow 4).const_mul 4)).add ((hx.pow 6).const_mul 4)).div
      ((((hx.pow 2).const_mul 3).const_add (-1)).pow 3) (pow_ne_zero 3 hd)
    refine h.congr_deriv ?_
    rw [div_eq_zero_iff]; left
    try simp only [Pi.add_apply, Pi.pow_apply, Pi.mul_apply, Pi.sub_apply]
    ring
  · intro x y t hd hx hy
    have hd' : (1 + 3 * x t ^ 2) ≠ 0 := by positivity
    have h := ((((hx.pow 2).add (hy.pow 2)).add ((hx.pow 4).const_mul 4)).add ((hx.pow 6).const_mul 4)).div
      ((((hx.pow 2).const_mul 3).const_add 1).pow 3) (pow_ne_zero 3 hd')
    refine h.congr_deriv ?_
    rw [div_eq_zero_iff]; left
    try simp only [Pi.add_apply, Pi.pow_apply, Pi.mul_apply, Pi.sub_apply]
    ring
  · intro A B C D ω hD hω x y t hd hx hy
    have h := (((((hx.const_mul D).add (hy.const_mul A)).pow 2).const_mul 4).add
      (((hx.const_mul C).sub (hy.const_mul B)).const_mul (8 * D))).add ((hy.pow 2).mul_const (ω ^ 2))
    refine h.congr_deriv ?_
    have hD' : D ≠ 0 := hD.ne'
    try simp only [Pi.add_apply, Pi.pow_apply, Pi.mul_apply, Pi.sub_apply]
    field_simp
    ring
