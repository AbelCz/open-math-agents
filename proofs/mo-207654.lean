import OMAStatements.S_mo_207654

open OMA.S_mo_207654

theorem rising_succ (r : ℝ) (n : ℕ) : rising r (n + 1) = rising r n * (r + n) := by
  simp [rising, Finset.prod_range_succ]

theorem rising_succ' (r : ℝ) (n : ℕ) : rising r (n + 1) = r * rising (r + 1) n := by
  unfold rising
  rw [Finset.prod_range_succ' _ n]
  rw [mul_comm]
  congr 1
  · simp
  · apply Finset.prod_congr rfl
    intro j _
    push_cast; ring

theorem rising_one (n : ℕ) : rising 1 n = fac n := by
  induction n with
  | zero => simp [rising, fac]
  | succ n ih =>
    rw [rising_succ, ih]
    simp [fac, Nat.factorial_succ]
    ring

theorem rising_two (n : ℕ) : rising 2 n = fac (n + 1) := by
  induction n with
  | zero => simp [rising, fac]
  | succ n ih =>
    rw [rising_succ, ih]
    simp [fac, Nat.factorial_succ]
    ring

theorem fac_pos (n : ℕ) : 0 < fac n := by
  simp [fac, Nat.factorial_pos]

theorem fac_succ (n : ℕ) : fac (n + 1) = (n + 1) * fac n := by
  simp [fac, Nat.factorial_succ]

theorem shift_id (r : ℝ) (m : ℕ) :
    ((m : ℝ) + 1) * coeff r (1 - r) (1 / 2) 1 1 (m + 1) =
      r * (1 - r) * (1 / 2) * coeff (r + 1) (2 - r) (3 / 2) 2 2 m := by
  unfold coeff
  rw [rising_succ' r, rising_succ' (1 - r), rising_succ' (1 / 2), rising_one (m + 1),
    rising_two m, fac_succ m]
  have e1 : (1 - r + 1) = 2 - r := by ring
  have e2 : (1 / 2 + 1 : ℝ) = 3 / 2 := by norm_num
  rw [e1, e2]
  have := fac_pos m
  have h4 : ((m : ℝ) + 1) ≠ 0 := by positivity
  field_simp

theorem coeff_ratio (r : ℝ) (m : ℕ) :
    coeff (r + 1) (2 - r) (3 / 2) 2 2 (m + 1) =
      coeff (r + 1) (2 - r) (3 / 2) 2 2 m *
        ((r + 1 + m) * (2 - r + m) * (3 / 2 + m) / ((2 + m) * (2 + m) * (m + 1))) := by
  unfold coeff
  simp only [rising_succ, fac_succ m]
  have hp := fac_pos m
  have h2 : ((2 : ℝ) + m) ≠ 0 := by positivity
  have h3 : rising 2 m ≠ 0 := by rw [rising_two]; exact (fac_pos _).ne'
  have h4 : ((m : ℝ) + 1) ≠ 0 := by positivity
  field_simp

theorem coeff_ratio1 (r s t : ℝ) (n : ℕ) :
    coeff r s t 1 1 (n + 1) =
      coeff r s t 1 1 n * ((r + n) * (s + n) * (t + n) / ((1 + n) * (1 + n) * (n + 1))) := by
  unfold coeff
  simp only [rising_succ, fac_succ n, rising_one]
  have hp := fac_pos n
  have h4 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have h5 : (1 + (n : ℝ)) ≠ 0 := by positivity
  field_simp

theorem coeff0 (r s t : ℝ) : coeff r s t 1 1 0 = 1 := by
  simp [coeff, rising, fac]

theorem fac_add2 (k : ℕ) : fac (k + 2) = ((k : ℝ) + 2) * ((k : ℝ) + 1) * fac k := by
  rw [show k + 2 = (k + 1) + 1 by rfl, fac_succ, fac_succ]; push_cast; ring

theorem fac_add3 (k : ℕ) : fac (k + 3) = ((k : ℝ) + 3) * (((k : ℝ) + 2) * ((k : ℝ) + 1)) * fac k := by
  rw [show k + 3 = (k + 2) + 1 by rfl, fac_succ, fac_add2]; push_cast; ring

theorem fac_add4 (k : ℕ) : fac (k + 4) = ((k : ℝ) + 4) * (((k : ℝ) + 3) * (((k : ℝ) + 2) * ((k : ℝ) + 1))) * fac k := by
  rw [show k + 4 = (k + 3) + 1 by rfl, fac_succ, fac_add3]; push_cast; ring

theorem fac_add6 (k : ℕ) : fac (k + 6) = ((k : ℝ) + 6) * ((k : ℝ) + 5) * (((k : ℝ) + 4) * (((k : ℝ) + 3) * (((k : ℝ) + 2) * ((k : ℝ) + 1)))) * fac k := by
  rw [show k + 6 = (k + 4) + 2 by rfl, fac_add2, fac_add4]; push_cast; ring

theorem fac_add9 (k : ℕ) : fac (k + 9) = ((k : ℝ) + 9) * (((k : ℝ) + 8) * ((k : ℝ) + 7)) * (fac (k + 6)) := by
  rw [show k + 9 = (k + 6) + 3 by rfl, fac_add3]; push_cast; ring

theorem poch0 (n : ℕ) : fac (6 * n) / (fac (3 * n) * fac n ^ 3) =
    1728 ^ n * coeff (1 / 6) (1 - 1 / 6) (1 / 2) 1 1 n := by
  induction n with
  | zero => simp [coeff0, fac]
  | succ n ih =>
    rw [coeff_ratio1, show 6 * (n + 1) = 6 * n + 6 by ring, show 3 * (n + 1) = 3 * n + 3 by ring,
      fac_add6, fac_add3, fac_succ n]
    have hp := fac_pos n
    have h6 := fac_pos (6 * n)
    have h3 := fac_pos (3 * n)
    have e : 1728 ^ (n + 1) * (coeff (1 / 6) (1 - 1 / 6) (1 / 2) 1 1 n *
        ((1 / 6 + n) * (1 - 1 / 6 + n) * (1 / 2 + n) / ((1 + n) * (1 + n) * (n + 1)))) =
        (1728 ^ n * coeff (1 / 6) (1 - 1 / 6) (1 / 2) 1 1 n) *
        (1728 * ((1 / 6 + n) * (1 - 1 / 6 + n) * (1 / 2 + n) / ((1 + n) * (1 + n) * (n + 1)))) := by ring
    rw [e, ← ih]
    push_cast
    field_simp
    ring

theorem poch1 (n : ℕ) : fac (4 * n) / fac n ^ 4 =
    256 ^ n * coeff (1 / 4) (1 - 1 / 4) (1 / 2) 1 1 n := by
  induction n with
  | zero => simp [coeff0, fac]
  | succ n ih =>
    rw [coeff_ratio1, show 4 * (n + 1) = 4 * n + 4 by ring, fac_add4, fac_succ n]
    have hp := fac_pos n
    have h4 := fac_pos (4 * n)
    have e : 256 ^ (n + 1) * (coeff (1 / 4) (1 - 1 / 4) (1 / 2) 1 1 n *
        ((1 / 4 + n) * (1 - 1 / 4 + n) * (1 / 2 + n) / ((1 + n) * (1 + n) * (n + 1)))) =
        (256 ^ n * coeff (1 / 4) (1 - 1 / 4) (1 / 2) 1 1 n) *
        (256 * ((1 / 4 + n) * (1 - 1 / 4 + n) * (1 / 2 + n) / ((1 + n) * (1 + n) * (n + 1)))) := by ring
    rw [e, ← ih]
    push_cast
    field_simp
    ring

theorem poch2 (n : ℕ) : fac (2 * n) * fac (3 * n) / fac n ^ 5 =
    108 ^ n * coeff (1 / 3) (1 - 1 / 3) (1 / 2) 1 1 n := by
  induction n with
  | zero => simp [coeff0, fac]
  | succ n ih =>
    rw [coeff_ratio1, show 2 * (n + 1) = 2 * n + 2 by ring, show 3 * (n + 1) = 3 * n + 3 by ring, fac_add2, fac_add3, fac_succ n]
    have hp := fac_pos n
    have h2 := fac_pos (2 * n)
    have h3 := fac_pos (3 * n)
    have e : 108 ^ (n + 1) * (coeff (1 / 3) (1 - 1 / 3) (1 / 2) 1 1 n *
        ((1 / 3 + n) * (1 - 1 / 3 + n) * (1 / 2 + n) / ((1 + n) * (1 + n) * (n + 1)))) =
        (108 ^ n * coeff (1 / 3) (1 - 1 / 3) (1 / 2) 1 1 n) *
        (108 * ((1 / 3 + n) * (1 - 1 / 3 + n) * (1 / 2 + n) / ((1 + n) * (1 + n) * (n + 1)))) := by ring
    rw [e, ← ih]
    push_cast
    field_simp
    ring

theorem poch3 (n : ℕ) : fac (2 * n) ^ 3 / fac n ^ 6 =
    64 ^ n * coeff (1 / 2) (1 - 1 / 2) (1 / 2) 1 1 n := by
  induction n with
  | zero => simp [coeff0, fac]
  | succ n ih =>
    rw [coeff_ratio1, show 2 * (n + 1) = 2 * n + 2 by ring, fac_add2, fac_succ n]
    have hp := fac_pos n
    have h2 := fac_pos (2 * n)
    have e : 64 ^ (n + 1) * (coeff (1 / 2) (1 - 1 / 2) (1 / 2) 1 1 n *
        ((1 / 2 + n) * (1 - 1 / 2 + n) * (1 / 2 + n) / ((1 + n) * (1 + n) * (n + 1)))) =
        (64 ^ n * coeff (1 / 2) (1 - 1 / 2) (1 / 2) 1 1 n) *
        (64 * ((1 / 2 + n) * (1 - 1 / 2 + n) * (1 / 2 + n) / ((1 + n) * (1 + n) * (n + 1)))) := by ring
    rw [e, ← ih]
    push_cast
    field_simp
    ring

theorem rising_pos {x : ℝ} (hx : 0 < x) (n : ℕ) : 0 < rising x n := by
  unfold rising
  apply Finset.prod_pos
  intro j _
  positivity

theorem coeff_pos {r s t b c : ℝ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (hb : 0 < b) (hc : 0 < c)
    (n : ℕ) : 0 < coeff r s t b c n := by
  unfold coeff
  have := rising_pos hr n
  have := rising_pos hs n
  have := rising_pos ht n
  have := rising_pos hb n
  have := rising_pos hc n
  have := fac_pos n
  positivity

theorem summ2 (r z : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (hz : |z| ≤ 1 / 8) :
    Summable (fun m : ℕ => coeff (r + 1) (2 - r) (3 / 2) 2 2 m * z ^ m) := by
  apply summable_of_ratio_norm_eventually_le (r := 3 / 2 * |z|)
  · have := abs_nonneg z
    linarith
  · refine Filter.Eventually.of_forall (fun m => ?_)
    have hpos : 0 < coeff (r + 1) (2 - r) (3 / 2) 2 2 m :=
      coeff_pos (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) m
    rw [coeff_ratio]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, pow_succ, abs_mul, abs_mul, abs_mul, abs_pow, abs_of_pos hpos]
    have hq0 : 0 ≤ (r + 1 + m) * (2 - r + m) * (3 / 2 + m) / ((2 + m) * (2 + m) * (m + 1)) := by
      apply div_nonneg
      · apply mul_nonneg; apply mul_nonneg <;> linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
        linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
      · positivity
    have hq1 : (r + 1 + m) * (2 - r + m) * (3 / 2 + m) / ((2 + m) * (2 + m) * (m + 1)) ≤ 3 / 2 := by
      have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
      rw [div_le_iff₀ (by positivity)]
      have h1 : (r + 1 + m) * (2 - r + m) ≤ (2 + m) * (2 + m) := by nlinarith
      have h2 : (r + 1 + m) * (2 - r + m) * (3 / 2 + m) ≤ (2 + m) * (2 + m) * (3 / 2 + m) :=
        mul_le_mul_of_nonneg_right h1 (by linarith)
      nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ 2 + m) (by linarith : (0:ℝ) ≤ 2 + m)) hm]
    rw [abs_of_nonneg hq0]
    have hz0 := abs_nonneg z
    have hw : 0 ≤ coeff (r + 1) (2 - r) (3 / 2) 2 2 m * |z| ^ m := by positivity
    calc coeff (r + 1) (2 - r) (3 / 2) 2 2 m *
          ((r + 1 + m) * (2 - r + m) * (3 / 2 + m) / ((2 + m) * (2 + m) * (m + 1))) * (|z| ^ m * |z|)
        = (((r + 1 + m) * (2 - r + m) * (3 / 2 + m) / ((2 + m) * (2 + m) * (m + 1))) * |z|) *
            (coeff (r + 1) (2 - r) (3 / 2) 2 2 m * |z| ^ m) := by ring
      _ ≤ (3 / 2 * |z|) * (coeff (r + 1) (2 - r) (3 / 2) 2 2 m * |z| ^ m) := by
          apply mul_le_mul_of_nonneg_right _ hw
          exact mul_le_mul_of_nonneg_right hq1 hz0
      _ = (3 / 2 * |z|) * |coeff (r + 1) (2 - r) (3 / 2) 2 2 m * z ^ m| := by
          rw [abs_mul, abs_pow, abs_of_pos hpos]

theorem gen (r z A B : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (hz : |z| ≤ 1 / 8) :
    HasSum (fun n : ℕ => (A * n + B) * (coeff r (1 - r) (1 / 2) 1 1 n * z ^ n))
      (B * hypergeom r (1 - r) (1 / 2) 1 1 z +
        A * (z * (r * (1 - r) * (1 / 2))) * hypergeom (r + 1) (2 - r) (3 / 2) 2 2 z) := by
  have hs2 := summ2 r z hr0 hr1 hz
  have hF2 : HasSum (fun m : ℕ => coeff (r + 1) (2 - r) (3 / 2) 2 2 m * z ^ m)
      (hypergeom (r + 1) (2 - r) (3 / 2) 2 2 z) := hs2.hasSum
  have h1 : HasSum (fun m : ℕ => ((m : ℝ) + 1) * coeff r (1 - r) (1 / 2) 1 1 (m + 1) * z ^ (m + 1))
      ((z * (r * (1 - r) * (1 / 2))) * hypergeom (r + 1) (2 - r) (3 / 2) 2 2 z) := by
    have := hF2.mul_left (z * (r * (1 - r) * (1 / 2)))
    have e : (fun m : ℕ => ((m : ℝ) + 1) * coeff r (1 - r) (1 / 2) 1 1 (m + 1) * z ^ (m + 1)) =
        (fun i : ℕ => z * (r * (1 - r) * (1 / 2)) * (coeff (r + 1) (2 - r) (3 / 2) 2 2 i * z ^ i)) := by
      funext m
      rw [shift_id, pow_succ]
      ring
    rw [e]
    exact this
  have hg : HasSum (fun n : ℕ => (n : ℝ) * coeff r (1 - r) (1 / 2) 1 1 n * z ^ n)
      ((z * (r * (1 - r) * (1 / 2))) * hypergeom (r + 1) (2 - r) (3 / 2) 2 2 z) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa using h1
  have hsa : Summable (fun n : ℕ => coeff r (1 - r) (1 / 2) 1 1 n * z ^ n) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_norm_bounded h1.summable.abs (fun n => ?_)
    rw [Real.norm_eq_abs]
    have hpos : 0 < coeff r (1 - r) (1 / 2) 1 1 (n + 1) :=
      coeff_pos hr0 (by linarith) (by norm_num) (by norm_num) (by norm_num) _
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hpos, abs_of_pos (by positivity : (0:ℝ) < n + 1)]
    have : 0 ≤ coeff r (1 - r) (1 / 2) 1 1 (n + 1) * |z ^ (n + 1)| := by positivity
    nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have := (hg.mul_left A).add (hsa.hasSum.mul_left B)
  have e : (fun n : ℕ => (A * n + B) * (coeff r (1 - r) (1 / 2) 1 1 n * z ^ n)) =
      (fun b : ℕ => A * ((b : ℝ) * coeff r (1 - r) (1 / 2) 1 1 b * z ^ b) +
        B * (coeff r (1 - r) (1 / 2) 1 1 b * z ^ b)) := by
    funext n; ring
  have hv : B * hypergeom r (1 - r) (1 / 2) 1 1 z +
        A * (z * (r * (1 - r) * (1 / 2))) * hypergeom (r + 1) (2 - r) (3 / 2) 2 2 z =
      A * (z * (r * (1 - r) * (1 / 2)) * hypergeom (r + 1) (2 - r) (3 / 2) 2 2 z) +
        B * ∑' (b : ℕ), coeff r (1 - r) (1 / 2) 1 1 b * z ^ b := by
    unfold hypergeom
    ring
  rw [e, hv]
  exact this

theorem fin_gen (r A B C sc : ℝ) (fr : ℕ → ℝ)
    (hfr : ∀ n, fr n = sc ^ n * coeff r (1 - r) (1 / 2) 1 1 n) (hr0 : 0 < r) (hr1 : r < 1)
    (hz : |sc / C| ≤ 1 / 8) :
    HasSum (fun n : ℕ => fr n * (1 / C) ^ n * (A * n + B) / Real.sqrt (-C))
      ((B * hypergeom r (1 - r) (1 / 2) 1 1 (sc / C) +
        (A * (sc * r * (1 - r) * (1 / 2)) / C) *
          hypergeom (r + 1) (2 - r) (3 / 2) 2 2 (sc / C)) / Real.sqrt (-C)) := by
  have := (gen r (sc / C) A B hr0 hr1 hz).div_const (Real.sqrt (-C))
  have e : (fun n : ℕ => fr n * (1 / C) ^ n * (A * n + B) / Real.sqrt (-C)) =
      (fun n : ℕ => (A * n + B) * (coeff r (1 - r) (1 / 2) 1 1 n * (sc / C) ^ n) / Real.sqrt (-C)) := by
    funext n
    have hc : (sc / C) ^ n = sc ^ n * (1 / C) ^ n := by
      rw [← mul_pow]; congr 1; ring
    rw [hfr, hc]
    ring
  have hv : (B * hypergeom r (1 - r) (1 / 2) 1 1 (sc / C) +
        (A * (sc * r * (1 - r) * (1 / 2)) / C) *
          hypergeom (r + 1) (2 - r) (3 / 2) 2 2 (sc / C)) =
      (B * hypergeom r (1 - r) (1 / 2) 1 1 (sc / C) +
        A * ((sc / C) * (r * (1 - r) * (1 / 2))) * hypergeom (r + 1) (2 - r) (3 / 2) 2 2 (sc / C)) := by
    ring
  rw [e, hv]
  exact this

theorem OMA.solution : type_of% @OMA.S_mo_207654.main := by
  intro i
  fin_cases i
  · exact fin_gen (1 / 6) 6541681608 163096908 (-640320 ^ 3) 1728
      (fun n => fac (6 * n) / (fac (3 * n) * fac n ^ 3)) (fun n => poch0 n)
      (by norm_num) (by norm_num) (by rw [abs_le]; constructor <;> norm_num)
  · exact fin_gen (1 / 4) 85840 4492 (-14112 ^ 2) 256
      (fun n => fac (4 * n) / fac n ^ 4) (fun n => poch1 n)
      (by norm_num) (by norm_num) (by rw [abs_le]; constructor <;> norm_num)
  · exact fin_gen (1 / 3) 28302 1654 (-300 ^ 3) 108
      (fun n => fac (2 * n) * fac (3 * n) / fac n ^ 5) (fun n => poch2 n)
      (by norm_num) (by norm_num) (by rw [abs_le]; constructor <;> norm_num)
  · exact fin_gen (1 / 2) 48 8 (-2 ^ 9) 64
      (fun n => fac (2 * n) ^ 3 / fac n ^ 6) (fun n => poch3 n)
      (by norm_num) (by norm_num) (by rw [abs_le]; constructor <;> norm_num)
