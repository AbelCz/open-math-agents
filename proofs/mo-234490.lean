import OMAStatements.S_mo_234490

theorem OMA.solution : type_of% @OMA.S_mo_234490.main := by
  intro H A θ v I hv hH h1 h2
  have hd1 : HasDerivAt (fun x : ℝ => x ^ θ) (1 * θ * v ^ (θ - 1)) v :=
    (hasDerivAt_id v).rpow_const (Or.inl hv.ne')
  have hd2 : HasDerivAt (fun x : ℝ => A * x ^ θ * H x)
      (A * (1 * θ * v ^ (θ - 1)) * H v + A * v ^ θ * deriv H v) v :=
    ((hd1.const_mul A).mul hH.hasDerivAt)
  rw [hd2.deriv] at h2
  have hpow : v ^ (θ - 1) = v ^ θ / v := Real.rpow_sub_one hv.ne' θ
  rw [hpow] at h2
  set m := v ^ θ with hm
  have e : v * (m / v) = m := by field_simp
  have h3 : A * θ * m * H v + A * m * v * deriv H v = v := by
    linear_combination v * h2 - (A * θ * H v) * e
  have h4 : A * m * H v = v - I := h1
  have : v * (v - I) * deriv H v = v * (A * m * H v) * deriv H v := by rw [h4]
  rw [this]
  have hI : I = v - A * m * H v := by linarith
  rw [hI]
  linear_combination (H v) * h3
