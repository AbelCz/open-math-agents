import OMAStatements.S_mo_66796

-- Problem: A question on M. Mignotte's Paper: "Petho's Cubics"
-- Upstream: formal-conjectures statements/mo-66796.lean:0 (declaration OMA.S_mo_66796.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_66796.main := by
  intro α β γ θ₁ θ₂ A Q u v p q hα hβ hγ hu hQ he1 he2 hq1 hqQ he3 hd
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq1
  have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hA0 : 0 ≤ A := le_trans (abs_nonneg _) hu
  set e1 := α / β - θ₁ with he1def
  set e2 := γ / β - θ₂ with he2def
  set e3 := θ₁ - (p : ℝ) / q with he3def
  have hb1 : |e1| < 1 / (100 * Q ^ 2) := by
    rw [he1def, abs_sub_comm]; exact he1
  have hb2 : |e2| < 1 / Q ^ 2 := by
    rw [he2def, abs_sub_comm]; exact he2
  have hb3 : |e3| < 1 / (q : ℝ) ^ 2 := he3
  set err := (q : ℝ) * u * (e1 + e3) + q * e2 with herr
  set M : ℤ := u * p + v * q with hM
  have hX : (q : ℝ) * (((u : ℝ) * α + v * β + γ) / β) = (M : ℝ) + ((q : ℝ) * θ₂ + err) := by
    have hα' : α / β = θ₁ + e1 := by rw [he1def]; ring
    have hγ' : γ / β = θ₂ + e2 := by rw [he2def]; ring
    have hθ : θ₁ = (p : ℝ) / q + e3 := by rw [he3def]; ring
    have : ((u : ℝ) * α + v * β + γ) / β = u * (α / β) + v + γ / β := by
      field_simp
    rw [this, hα', hγ', hθ, hM, herr]
    push_cast
    field_simp
    ring
  -- bound the error
  have hQq : (q : ℝ) ≤ Q := hqQ
  have hQpos : 0 < Q := hQ
  have herr_le : |err| ≤ A / (100 * q) + A / q + 1 / q := by
    have t1 : |(q : ℝ) * u * (e1 + e3)| ≤ q * A * (1 / (100 * Q ^ 2) + 1 / (q : ℝ) ^ 2) := by
      rw [abs_mul, abs_mul, abs_of_pos hqpos]
      have : |e1 + e3| ≤ 1 / (100 * Q ^ 2) + 1 / (q : ℝ) ^ 2 :=
        le_trans (abs_add_le _ _) (by linarith [hb1, hb3])
      have h5 : |(u : ℝ)| * |e1 + e3| ≤ A * (1 / (100 * Q ^ 2) + 1 / (q : ℝ) ^ 2) :=
        mul_le_mul hu this (abs_nonneg _) hA0
      nlinarith
    have t2 : |(q : ℝ) * e2| ≤ q * (1 / Q ^ 2) := by
      rw [abs_mul, abs_of_pos hqpos]
      exact mul_le_mul_of_nonneg_left hb2.le hqpos.le
    have k1 : (q : ℝ) * A * (1 / (100 * Q ^ 2)) ≤ A / (100 * q) := by
      rw [show (q : ℝ) * A * (1 / (100 * Q ^ 2)) = A * q / (100 * Q ^ 2) by ring]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul hQq hQq hqpos.le hQpos.le, mul_nonneg hA0 hqpos.le]
    have k2 : (q : ℝ) * A * (1 / (q : ℝ) ^ 2) = A / q := by
      field_simp
    have k3 : (q : ℝ) * (1 / Q ^ 2) ≤ 1 / q := by
      rw [show (q : ℝ) * (1 / Q ^ 2) = q / Q ^ 2 by ring]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul hQq hQq hqpos.le hQpos.le]
    calc |err| ≤ |(q : ℝ) * u * (e1 + e3)| + |(q : ℝ) * e2| := by
          have : err = (q : ℝ) * u * (e1 + e3) + q * e2 := herr
          rw [this]; exact abs_add_le _ _
      _ ≤ q * A * (1 / (100 * Q ^ 2) + 1 / (q : ℝ) ^ 2) + q * (1 / Q ^ 2) := add_le_add t1 t2
      _ = (q : ℝ) * A * (1 / (100 * Q ^ 2)) + (q : ℝ) * A * (1 / (q : ℝ) ^ 2) + q * (1 / Q ^ 2) := by ring
      _ ≤ A / (100 * q) + A / q + 1 / q := by rw [k2]; linarith
  have hd' : (1.01 * A + 2) / q ≤ |(q : ℝ) * θ₂ - round ((q : ℝ) * θ₂)| := by
    rw [div_le_iff₀ hqpos]; linarith
  have hnear : |(q : ℝ) * θ₂ - round ((q : ℝ) * θ₂)| ≤ |(q : ℝ) * θ₂ + M| := by
    have := round_le ((q : ℝ) * θ₂) (-M)
    simpa using this
  have hXabs : (1 : ℝ) / q ≤ |(q : ℝ) * (((u : ℝ) * α + v * β + γ) / β)| := by
    rw [hX]
    have h1 : |(q : ℝ) * θ₂ + M| ≤ |(M : ℝ) + ((q : ℝ) * θ₂ + err)| + |err| := by
      have := abs_add_le ((M : ℝ) + ((q : ℝ) * θ₂ + err)) (-err)
      have e : (M : ℝ) + ((q : ℝ) * θ₂ + err) + -err = (q : ℝ) * θ₂ + M := by ring
      rw [e] at this; simpa using this
    have h2 : (1.01 * A + 2) / q = 1.01 * A / q + 2 / q := by ring
    have h3 : A / (100 * q) = 0.01 * A / q := by
      have : (0.01 : ℝ) = 1 / 100 := by norm_num
      rw [this]; field_simp
    have : 1.01 * A / q + 2 / q - (0.01 * A / q + A / q + 1 / q) = 1 / q := by ring
    linarith
  -- conclude
  have hΛ : |(u : ℝ) * α + v * β + γ| = |β| * |(q : ℝ) * (((u : ℝ) * α + v * β + γ) / β)| / q := by
    rw [abs_mul, abs_div, abs_of_pos hqpos]
    field_simp
  rw [hΛ]
  have hbpos : 0 < |β| := abs_pos.2 hβ
  have : |β| / Q ^ 2 ≤ |β| * (1 / q) / q := by
    rw [show |β| * (1 / (q : ℝ)) / q = |β| / (q : ℝ) ^ 2 by field_simp]
    apply div_le_div_of_nonneg_left hbpos.le (by positivity)
    nlinarith [mul_le_mul hQq hQq hqpos.le hQpos.le]
  refine le_trans this ?_
  apply div_le_div_of_nonneg_right _ hqpos.le
  exact mul_le_mul_of_nonneg_left hXabs hbpos.le
