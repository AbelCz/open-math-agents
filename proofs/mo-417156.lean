import OMAStatements.S_mo_417156

theorem OMA.solution : type_of% @OMA.S_mo_417156.main := by
  intro x y t dx dy hx hy hpos r dr
  have hr : r = Real.sqrt ((x t)^2+(y t)^2) := rfl
  have hrpos : 0 < r := Real.sqrt_pos.mpr hpos
  have hs : HasDerivAt (fun s => (x s)^2+(y s)^2) (2*x t*dx+2*y t*dy) t := by
    have h1 := (hx.pow 2)
    have h2 := (hy.pow 2)
    refine (h1.add h2).congr_deriv ?_
    push_cast
    ring
  have hsq : HasDerivAt (fun s => Real.sqrt ((x s)^2+(y s)^2)) dr t := by
    have := hs.sqrt hpos.ne'
    simpa [dr, hr] using this
  have hxr := hx.div hsq hrpos.ne'
  have hyr := hy.div hsq hrpos.ne'
  refine ⟨?_, ?_, ?_⟩
  · exact hxr
  · exact hyr
  · have : r^2 = (x t)^2+(y t)^2 := Real.sq_sqrt hpos.le
    field_simp
    linarith
