import OMAStatements.S_mo_416285

open OMA.S_mo_416285

lemma son52_ne (i : Bool) : (MvPowerSeries.X i : S) ≠ 0 := by
  intro h
  have := congrArg (MvPowerSeries.coeff (Finsupp.single i 1)) h
  simp [MvPowerSeries.coeff_X] at this

lemma son52_nu (i : Bool) : ¬ IsUnit (MvPowerSeries.X i : S) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_416285.main := by
  have hX : (X : S) = MvPowerSeries.X false := rfl
  have hY : (Y : S) = MvPowerSeries.X true := rfl
  have dX : MvPowerSeries.pderiv ℚ false X = 1 := by
    rw [hX]; exact MvPowerSeries.pderiv_X_self
  have dX' : MvPowerSeries.pderiv ℚ true X = 0 := by
    rw [hX]; exact MvPowerSeries.pderiv_X_of_ne (by decide)
  have dY : MvPowerSeries.pderiv ℚ true Y = 1 := by
    rw [hY]; exact MvPowerSeries.pderiv_X_self
  have dY' : MvPowerSeries.pderiv ℚ false Y = 0 := by
    rw [hY]; exact MvPowerSeries.pderiv_X_of_ne (by decide)
  refine ⟨⟨son52_ne false, son52_nu false, ?_⟩, ⟨son52_ne true, son52_nu true, ?_⟩,
    ⟨?_, ?_, ?_⟩⟩
  · refine ⟨Y + X^2, ?_⟩
    simp only [D, dX, dX']
    ring
  · refine ⟨Y * (1 + Y), ?_⟩
    simp only [D, dY, dY']
    ring
  · exact mul_ne_zero (son52_ne false) (son52_ne true)
  · intro h
    exact son52_nu false (isUnit_of_mul_isUnit_left h)
  · refine ⟨(Y + X^2) + Y * (1 + Y), ?_⟩
    have e : D (X * Y) = X * (Y + X^2) * (MvPowerSeries.pderiv ℚ false X * Y + X * MvPowerSeries.pderiv ℚ false Y)
        + Y^2 * (1 + Y) * (MvPowerSeries.pderiv ℚ true X * Y + X * MvPowerSeries.pderiv ℚ true Y) := by
      simp only [D, Derivation.leibniz, smul_eq_mul]
      ring
    rw [e, dX, dX', dY, dY']
    ring
