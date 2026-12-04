import OMAStatements.S_arxiv_2012_10759

namespace OMA.Fab

open OMA.S_arxiv_2012_10759

lemma hD (c v : ℝ) (hc : 0 < c) :
    HasDerivAt (fun a : ℝ => Real.sqrt (c ^ 2 + (a * v) ^ 2) ^ 3) 0 0 := by
  have h1 : HasDerivAt (fun a : ℝ => c ^ 2 + (a * v) ^ 2) 0 0 := by
    have := (((hasDerivAt_id (0:ℝ)).mul_const v).fun_pow 2).const_add (c ^ 2)
    simpa using this
  have hne : c ^ 2 + ((0:ℝ) * v) ^ 2 ≠ 0 := by simp; exact hc.ne'
  have h2 := (h1.sqrt hne).fun_pow 3
  simpa using h2

lemma D0 (c v : ℝ) (hc : 0 < c) : Real.sqrt (c ^ 2 + ((0:ℝ) * v) ^ 2) ^ 3 = c ^ 3 := by
  simp [Real.sqrt_sq hc.le]

lemma term_const (N c v : ℝ) (hc : 0 < c) :
    HasDerivAt (fun a : ℝ => N / Real.sqrt (c ^ 2 + (a * v) ^ 2) ^ 3) 0 0 := by
  have hne : Real.sqrt (c ^ 2 + ((0:ℝ) * v) ^ 2) ^ 3 ≠ 0 := by rw [D0 c v hc]; positivity
  have := (hasDerivAt_const (0:ℝ) N).fun_div (hD c v hc) hne
  simpa using this

lemma term_lin (c v : ℝ) (hc : 0 < c) :
    HasDerivAt (fun a : ℝ => a * v / Real.sqrt (c ^ 2 + (a * v) ^ 2) ^ 3) (v / c ^ 3) 0 := by
  have hne : Real.sqrt (c ^ 2 + ((0:ℝ) * v) ^ 2) ^ 3 ≠ 0 := by rw [D0 c v hc]; positivity
  have h := ((hasDerivAt_id (0:ℝ)).mul_const v).fun_div (hD c v hc) hne
  refine HasDerivAt.congr_deriv h ?_
  rw [D0 c v hc]
  have : c ^ 3 ≠ 0 := by positivity
  field_simp
  simp

lemma half_reflect (n j : ℕ) (hj : j ≤ n) (hn : 0 < n) :
    halfAngle n (n - j) = Real.pi - halfAngle n j := by
  unfold halfAngle
  have : (n:ℝ) ≠ 0 := by positivity
  rw [Nat.cast_sub hj]; field_simp

lemma chord_pos (n j : ℕ) (hj : j ∈ Finset.Ico 1 n) : 0 < chord n j := by
  rw [Finset.mem_Ico] at hj
  have h1 : (1:ℝ) ≤ j := by exact_mod_cast hj.1
  have h2 : (j:ℝ) < n := by exact_mod_cast hj.2
  have hn : (0:ℝ) < n := by linarith
  unfold chord
  have : 0 < Real.sin (halfAngle n j) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · unfold halfAngle; have := Real.pi_pos; positivity
    · unfold halfAngle; rw [div_lt_iff₀ hn]; nlinarith [Real.pi_pos]
  linarith

lemma refl_sum (n k : ℕ) :
    ∑ j ∈ Finset.Ico 1 n, Real.sin (2 * k * halfAngle n j) / (8 * Real.sin (halfAngle n j) ^ 3) = 0 := by
  have h := Finset.sum_Ico_reflect
    (fun j => Real.sin (2 * k * halfAngle n j) / (8 * Real.sin (halfAngle n j) ^ 3)) 1
    (Nat.le_succ n)
  simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel] at h
  have h2 : ∑ j ∈ Finset.Ico 1 n, Real.sin (2 * k * halfAngle n (n - j)) /
      (8 * Real.sin (halfAngle n (n - j)) ^ 3) =
      ∑ j ∈ Finset.Ico 1 n, -(Real.sin (2 * k * halfAngle n j) / (8 * Real.sin (halfAngle n j) ^ 3)) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    rw [half_reflect n j hj.2.le (by omega), Real.sin_pi_sub]
    have : 2 * (k:ℝ) * (Real.pi - halfAngle n j) = k * (2 * Real.pi) - 2 * k * halfAngle n j := by ring
    rw [this, Real.sin_nat_mul_two_pi_sub]
    ring
  rw [h2, Finset.sum_neg_distrib] at h
  linarith

lemma sum_id (n k : ℕ) (t : ℝ) :
    ∑ j ∈ Finset.Ico 1 n, verticalDifference n k j t / chord n j ^ 3 = sk n k * Real.sin t := by
  have h1 : ∀ j ∈ Finset.Ico 1 n, verticalDifference n k j t / chord n j ^ 3 =
      (1 / 4) * (Real.sin (k * halfAngle n j) ^ 2 / Real.sin (halfAngle n j) ^ 3) * Real.sin t -
      Real.cos t * (Real.sin (2 * k * halfAngle n j) / (8 * Real.sin (halfAngle n j) ^ 3)) := by
    intro j hj
    have hc := chord_pos n j hj
    unfold chord at hc
    have hs : Real.sin (halfAngle n j) ≠ 0 := by intro h; rw [h] at hc; simp at hc
    unfold verticalDifference chord delay
    rw [Real.sin_add]
    have e1 : Real.cos (2 * k * halfAngle n j) = 1 - 2 * Real.sin (k * halfAngle n j) ^ 2 := by
      have := Real.cos_two_mul (k * halfAngle n j)
      have h2 := Real.sin_sq_add_cos_sq (k * halfAngle n j)
      rw [show 2 * (k:ℝ) * halfAngle n j = 2 * (k * halfAngle n j) by ring, this]
      linarith
    rw [e1]
    field_simp
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum, refl_sum, ← Finset.sum_mul,
    ← Finset.mul_sum]
  unfold sk
  ring

end OMA.Fab

open OMA.S_arxiv_2012_10759

theorem son5_D (c V : ℝ) (hc : 0 < c) :
    HasDerivAt (fun a : ℝ => Real.sqrt (c ^ 2 + (a * V) ^ 2) ^ 3) 0 0 := by
  have h1 : HasDerivAt (fun a : ℝ => c ^ 2 + (a * V) ^ 2) 0 0 := by
    have : HasDerivAt (fun a : ℝ => a * V) V 0 := by simpa using (hasDerivAt_id (0:ℝ)).mul_const V
    have h2 := this.pow 2
    simpa using h2.const_add (c ^ 2)
  have h0 : c ^ 2 + ((0:ℝ) * V) ^ 2 ≠ 0 := by simp; positivity
  have h3 := (h1.sqrt h0).fun_pow 3
  simpa using h3

theorem son5_T2 (c V : ℝ) (hc : 0 < c) :
    HasDerivAt (fun a : ℝ => (a * V) / Real.sqrt (c ^ 2 + (a * V) ^ 2) ^ 3) (V / c ^ 3) 0 := by
  have hD := son5_D c V hc
  have hN : HasDerivAt (fun a : ℝ => a * V) V 0 := by simpa using (hasDerivAt_id (0:ℝ)).mul_const V
  have hne : Real.sqrt (c ^ 2 + ((0:ℝ) * V) ^ 2) ^ 3 ≠ 0 := by simp; positivity
  refine (hN.fun_div hD hne).congr_deriv ?_
  have hs : Real.sqrt (c ^ 2) = c := Real.sqrt_sq hc.le
  simp [hs]
  field_simp

theorem son5_T1 (c N V : ℝ) (hc : 0 < c) :
    HasDerivAt (fun a : ℝ => N / Real.sqrt (c ^ 2 + (a * V) ^ 2) ^ 3) 0 0 := by
  have hD := son5_D c V hc
  have hne : Real.sqrt (c ^ 2 + ((0:ℝ) * V) ^ 2) ^ 3 ≠ 0 := by simp; positivity
  refine ((hasDerivAt_const (0:ℝ) N).fun_div hD hne).congr_deriv ?_
  simp

theorem son5_pos (n j : ℕ) (hj : j ∈ Finset.Ico 1 n) : 0 < Real.sin (halfAngle n j) := by
  rw [Finset.mem_Ico] at hj
  have hn : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  apply Real.sin_pos_of_pos_of_lt_pi
  · unfold halfAngle
    have : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
    positivity
  · unfold halfAngle
    have : (j:ℝ) < n := by exact_mod_cast hj.2
    rw [div_lt_iff₀ hn]
    nlinarith [Real.pi_pos]

theorem son5_reflect (n : ℕ) (F : ℕ → ℝ) :
    ∑ j ∈ Finset.Ico 1 n, F j = ∑ j ∈ Finset.Ico 1 n, F (n - j) := by
  refine Finset.sum_nbij' (fun j => n - j) (fun j => n - j) ?_ ?_ ?_ ?_ ?_
  · intro j hj; simp only [Finset.mem_Ico] at *; omega
  · intro j hj; simp only [Finset.mem_Ico] at *; omega
  · intro j hj; simp only [Finset.mem_Ico] at hj; omega
  · intro j hj; simp only [Finset.mem_Ico] at hj; omega
  · intro j hj; simp only [Finset.mem_Ico] at hj; have : n - (n - j) = j := by omega
    simp [this]

theorem son5_sum (n k : ℕ) (t : ℝ) :
    ∑ j ∈ Finset.Ico 1 n, verticalDifference n k j t / chord n j ^ 3 = sk n k * Real.sin t := by
  have hn : n ≠ 0 ∨ n = 0 := by tauto
  set F : ℕ → ℝ := fun j => verticalDifference n k j t / chord n j ^ 3 with hF
  have hr := son5_reflect n F
  have hmid : ∑ j ∈ Finset.Ico 1 n, F j = ∑ j ∈ Finset.Ico 1 n, (F j + F (n - j)) / 2 := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, ← hr]; ring
  rw [hmid, sk, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn := Finset.mem_Ico.1 hj
  have hnpos : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hsin : Real.sin (halfAngle n (n - j)) = Real.sin (halfAngle n j) := by
    have : halfAngle n (n - j) = Real.pi - halfAngle n j := by
      unfold halfAngle
      rw [Nat.cast_sub (by omega)]
      field_simp
    rw [this, Real.sin_pi_sub]
  have hdel : delay n k (n - j) = 2 * k * Real.pi - delay n k j := by
    unfold delay
    have : halfAngle n (n - j) = Real.pi - halfAngle n j := by
      unfold halfAngle
      rw [Nat.cast_sub (by omega)]
      field_simp
    rw [this]; ring
  have hs := son5_pos n j hj
  simp only [hF, verticalDifference, chord, hsin, hdel]
  have e1 : Real.sin (t + (2 * k * Real.pi - delay n k j)) = Real.sin (t - delay n k j) := by
    rw [show t + (2 * k * Real.pi - delay n k j) = (t - delay n k j) + (k:ℕ) * (2 * Real.pi) by ring]
    exact Real.sin_add_nat_mul_two_pi _ _
  rw [e1]
  have e2 : Real.sin (↑k * halfAngle n j) ^ 2 = (1 - Real.cos (delay n k j)) / 2 := by
    unfold delay
    have h2 := Real.sin_sq_add_cos_sq (k * halfAngle n j)
    have h3 := Real.cos_two_mul (k * halfAngle n j)
    rw [show 2 * (k:ℝ) * halfAngle n j = 2 * (k * halfAngle n j) by ring]
    nlinarith
  rw [e2, Real.sin_add, Real.sin_sub]
  field_simp
  ring

theorem son5_main : ∀ (n k : ℕ) (t : ℝ) (i : Fin 3), 2 ≤ n →
    HasDerivAt (fun a => verticalForce n k t a i)
      (if i = 2 then sk n k * Real.sin t else 0) 0 := by
  intro n k t i hn
  have hc : ∀ j ∈ Finset.Ico 1 n, 0 < chord n j := by
    intro j hj
    unfold chord
    have := son5_pos n j hj
    linarith
  have hfun : (fun a => verticalForce n k t a i) = fun a => ∑ j ∈ Finset.Ico 1 n,
      numerator n k j t a i / Real.sqrt (chord n j ^ 2 + (a * verticalDifference n k j t) ^ 2) ^ 3 := by
    funext a; rfl
  rw [hfun]
  fin_cases i
  · have := HasDerivAt.fun_sum (u := Finset.Ico 1 n) (x := (0:ℝ))
      (A := fun j a => numerator n k j t a 0 / Real.sqrt (chord n j ^ 2 + (a * verticalDifference n k j t) ^ 2) ^ 3)
      (A' := fun _ => 0) (fun j hj => by
        have := son5_T1 (chord n j) (1 - Real.cos (2 * halfAngle n j)) (verticalDifference n k j t) (hc j hj)
        simpa [numerator] using this)
    simpa using this
  · have := HasDerivAt.fun_sum (u := Finset.Ico 1 n) (x := (0:ℝ))
      (A := fun j a => numerator n k j t a 1 / Real.sqrt (chord n j ^ 2 + (a * verticalDifference n k j t) ^ 2) ^ 3)
      (A' := fun _ => 0) (fun j hj => by
        have := son5_T1 (chord n j) (-Real.sin (2 * halfAngle n j)) (verticalDifference n k j t) (hc j hj)
        simpa [numerator] using this)
    simpa using this
  · have := HasDerivAt.fun_sum (u := Finset.Ico 1 n) (x := (0:ℝ))
      (A := fun j a => numerator n k j t a 2 / Real.sqrt (chord n j ^ 2 + (a * verticalDifference n k j t) ^ 2) ^ 3)
      (A' := fun j => verticalDifference n k j t / chord n j ^ 3) (fun j hj => by
        have := son5_T2 (chord n j) (verticalDifference n k j t) (hc j hj)
        simpa [numerator] using this)
    rw [son5_sum] at this
    simpa using this

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_10759.main := son5_main
