import OMAStatements.S_mo_368214
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_368214.main := by
  intro H _ _ _ _ Q P _ _ hc
  have hc' : Q * P - P * Q = Complex.I • (1 : H →L[ℂ] H) := hc
  have key : ∀ n : ℕ, Q^(n+1) * P - P * Q^(n+1) = (((n:ℂ)+1) * Complex.I) • Q^n := by
    intro n
    induction n with
    | zero => simpa using hc'
    | succ k ih =>
      have e : Q^(k+1+1) * P - P * Q^(k+1+1) = Q * (Q^(k+1) * P - P * Q^(k+1)) + (Q * P - P * Q) * Q^(k+1) := by
        rw [pow_succ' Q (k+1)]
        generalize Q^(k+1) = a
        noncomm_ring
      rw [e, ih, hc']
      rw [mul_smul_comm, smul_mul_assoc, one_mul, ← pow_succ' Q k, ← add_smul]
      congr 1
      push_cast; ring
  have hne : ∀ n : ℕ, Q^n ≠ 0 := by
    intro n
    induction n with
    | zero =>
      simp only [pow_zero]
      exact one_ne_zero
    | succ k ih =>
      intro h0
      apply ih
      have := key k
      rw [h0, zero_mul, mul_zero, sub_zero] at this
      have hk : (((k:ℂ)+1) * Complex.I) ≠ 0 := by
        apply mul_ne_zero
        · exact_mod_cast Nat.succ_ne_zero k
        · exact Complex.I_ne_zero
      exact (smul_eq_zero.mp this.symm).resolve_left hk
  have hb : ∀ n : ℕ, ((n:ℝ)+1) * ‖Q^n‖ ≤ 2 * ‖Q‖ * ‖P‖ * ‖Q^n‖ := by
    intro n
    have h1 := congrArg norm (key n)
    rw [norm_smul] at h1
    have h2 : ‖Q^(n+1) * P - P * Q^(n+1)‖ ≤ 2 * ‖Q‖ * ‖P‖ * ‖Q^n‖ := by
      calc _ ≤ ‖Q^(n+1) * P‖ + ‖P * Q^(n+1)‖ := norm_sub_le _ _
        _ ≤ ‖Q^(n+1)‖ * ‖P‖ + ‖P‖ * ‖Q^(n+1)‖ :=
            add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ ≤ ‖Q‖ * ‖Q^n‖ * ‖P‖ + ‖P‖ * (‖Q‖ * ‖Q^n‖) := by
            have : ‖Q^(n+1)‖ ≤ ‖Q‖ * ‖Q^n‖ := by rw [pow_succ']; exact norm_mul_le _ _
            gcongr
        _ = _ := by ring
    have h3 : ‖(((n:ℂ)+1) * Complex.I)‖ = (n:ℝ)+1 := by
      rw [norm_mul, Complex.norm_I, mul_one]
      have : (((n:ℂ)+1)) = ((n+1 : ℕ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_natCast]; push_cast; ring
    rw [h3] at h1
    linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * ‖Q‖ * ‖P‖)
  have hpos : 0 < ‖Q^n‖ := norm_pos_iff.mpr (hne n)
  have := hb n
  have := le_of_mul_le_mul_right this hpos
  linarith
