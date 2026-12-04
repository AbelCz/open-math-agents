import OMAStatements.S_arxiv_2509_03065

namespace OMA.Fab

open ProbabilityTheory OMA.S_arxiv_2509_03065

/-- falling factorial x (x-1) ... (x-j+1) -/
def P : ℕ → ℝ → ℝ
  | 0, _ => 1
  | (j + 1), x => x * P j (x - 1)

lemma hP (j : ℕ) : HasSum (fun n : ℕ => P j n / (n.factorial : ℝ)) (Real.exp 1) := by
  induction j with
  | zero =>
    have h := NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)
    rw [← Real.exp_eq_exp_ℝ] at h
    simpa [P] using h
  | succ j ih =>
    have h' : HasSum (fun n : ℕ => P (j + 1) ((n + 1 : ℕ) : ℝ) / (((n + 1).factorial : ℕ) : ℝ))
        (Real.exp 1) := by
      convert ih using 1
      funext n
      have hf : ((n.factorial : ℕ) : ℝ) ≠ 0 := by positivity
      have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
      simp only [P, Nat.factorial_succ]
      push_cast
      rw [add_sub_cancel_right]
      field_simp
    have := (hasSum_nat_add_iff (f := fun n : ℕ => P (j + 1) (n : ℝ) / ((n.factorial : ℕ) : ℝ)) 1).1 h'
    simpa [P] using this

lemma moment (k a0 a1 a2 a3 a4 a5 a6 a7 a8 : ℝ) :
    ∫ n : ℕ, k * (a0 * P 0 n + a1 * P 1 n + a2 * P 2 n + a3 * P 3 n + a4 * P 4 n + a5 * P 5 n +
      a6 * P 6 n + a7 * P 7 n + a8 * P 8 n) ∂(poissonMeasure 1) =
    k * (a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8) := by
  rw [integral_poissonMeasure]
  apply HasSum.tsum_eq
  have H1 := ((hP 0).mul_left a0).add ((hP 1).mul_left a1)
  have H2 := H1.add ((hP 2).mul_left a2)
  have H3 := H2.add ((hP 3).mul_left a3)
  have H4 := H3.add ((hP 4).mul_left a4)
  have H5 := H4.add ((hP 5).mul_left a5)
  have H6 := H5.add ((hP 6).mul_left a6)
  have H7 := H6.add ((hP 7).mul_left a7)
  have H8 := H7.add ((hP 8).mul_left a8)
  have H := H8.mul_left (Real.exp (-1) * k)
  have he : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
  have hval : k * (a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8) = Real.exp (-1) * k *
      (a0 * Real.exp 1 + a1 * Real.exp 1 + a2 * Real.exp 1 + a3 * Real.exp 1 + a4 * Real.exp 1 +
        a5 * Real.exp 1 + a6 * Real.exp 1 + a7 * Real.exp 1 + a8 * Real.exp 1) := by
    linear_combination (-(k * (a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8))) * he
  rw [hval]
  refine H.congr_fun ?_
  intro n
  simp only [NNReal.coe_one, one_pow, smul_eq_mul]
  ring

lemma Sexp (α : ℝ) (n : ℕ) (m : ℕ) :
    S α n ^ m = ((Real.sqrt (1 + 2 * α ^ 2))⁻¹) ^ m *
      (((n : ℝ) - 1) + α * (((n : ℝ) - 1) ^ 2 - n)) ^ m := by
  unfold S; rw [mul_pow]

lemma m2 (α : ℝ) : ∫ n, S α n ^ 2 ∂(poissonMeasure 1) =
    ((Real.sqrt (1 + 2 * α ^ 2))⁻¹) ^ 2 * (2 * α ^ 2 + 1) := by
  have := moment (((Real.sqrt (1 + 2 * α ^ 2))⁻¹) ^ 2) (α ^ 2 - 2 * α + 1) (2 * α - 1) (1 - 2 * α)
    (2 * α) (α ^ 2) 0 0 0 0
  rw [show (α ^ 2 - 2 * α + 1) + (2 * α - 1) + (1 - 2 * α) + (2 * α) + (α ^ 2) + 0 + 0 + 0 + 0 =
    2 * α ^ 2 + 1 by ring] at this
  rw [← this]
  congr 1
  funext n
  rw [Sexp]
  simp only [P]
  ring

lemma m3 (α : ℝ) : ∫ n, S α n ^ 3 ∂(poissonMeasure 1) =
    ((Real.sqrt (1 + 2 * α ^ 2))⁻¹) ^ 3 * (12 * α ^ 3 + 12 * α ^ 2 + 6 * α + 1) := by
  have := moment (((Real.sqrt (1 + 2 * α ^ 2))⁻¹) ^ 3) (α ^ 3 - 3 * α ^ 2 + 3 * α - 1)
    (-2 * α ^ 3 + 3 * α ^ 2 - 3 * α + 1) (α ^ 3) (3 * α + 1) (5 * α ^ 3 + 9 * α ^ 2 + 3 * α)
    (6 * α ^ 3 + 3 * α ^ 2) (α ^ 3) 0 0
  rw [show (α ^ 3 - 3 * α ^ 2 + 3 * α - 1) + (-2 * α ^ 3 + 3 * α ^ 2 - 3 * α + 1) + (α ^ 3) +
    (3 * α + 1) + (5 * α ^ 3 + 9 * α ^ 2 + 3 * α) + (6 * α ^ 3 + 3 * α ^ 2) + (α ^ 3) + 0 + 0 =
    12 * α ^ 3 + 12 * α ^ 2 + 6 * α + 1 by ring] at this
  rw [← this]
  congr 1
  funext n
  rw [Sexp]
  simp only [P]
  ring

lemma m4 (α : ℝ) : ∫ n, S α n ^ 4 ∂(poissonMeasure 1) =
    ((Real.sqrt (1 + 2 * α ^ 2))⁻¹) ^ 4 *
      (212 * α ^ 4 + 224 * α ^ 3 + 108 * α ^ 2 + 24 * α + 4) := by
  have := moment (((Real.sqrt (1 + 2 * α ^ 2))⁻¹) ^ 4) (α ^ 4 - 4 * α ^ 3 + 6 * α ^ 2 - 4 * α + 1)
    (4 * α ^ 3 - 6 * α ^ 2 + 4 * α - 1) (-4 * α ^ 3 + 6 * α ^ 2 - 4 * α + 1) (4 * α ^ 3 + 8 * α + 2)
    (26 * α ^ 4 + 60 * α ^ 3 + 54 * α ^ 2 + 16 * α + 1)
    (96 * α ^ 4 + 116 * α ^ 3 + 42 * α ^ 2 + 4 * α) (72 * α ^ 4 + 44 * α ^ 3 + 6 * α ^ 2)
    (16 * α ^ 4 + 4 * α ^ 3) (α ^ 4)
  rw [show (α ^ 4 - 4 * α ^ 3 + 6 * α ^ 2 - 4 * α + 1) + (4 * α ^ 3 - 6 * α ^ 2 + 4 * α - 1) +
    (-4 * α ^ 3 + 6 * α ^ 2 - 4 * α + 1) + (4 * α ^ 3 + 8 * α + 2) +
    (26 * α ^ 4 + 60 * α ^ 3 + 54 * α ^ 2 + 16 * α + 1) +
    (96 * α ^ 4 + 116 * α ^ 3 + 42 * α ^ 2 + 4 * α) + (72 * α ^ 4 + 44 * α ^ 3 + 6 * α ^ 2) +
    (16 * α ^ 4 + 4 * α ^ 3) + (α ^ 4) =
    212 * α ^ 4 + 224 * α ^ 3 + 108 * α ^ 2 + 24 * α + 4 by ring] at this
  rw [← this]
  congr 1
  funext n
  rw [Sexp]
  simp only [P]
  ring

lemma root : ∃ α : ℝ, α ∈ Set.Icc (-(1 / 10) : ℝ) 0 ∧
    200 * α ^ 4 + 224 * α ^ 3 + 96 * α ^ 2 + 24 * α + 1 = 0 := by
  have hc : ContinuousOn (fun α : ℝ => 200 * α ^ 4 + 224 * α ^ 3 + 96 * α ^ 2 + 24 * α + 1)
      (Set.Icc (-(1 / 10) : ℝ) 0) := by fun_prop
  have h := intermediate_value_Icc (by norm_num : (-(1 / 10) : ℝ) ≤ 0) hc
  have h0 : (0 : ℝ) ∈ Set.Icc
      ((fun α : ℝ => 200 * α ^ 4 + 224 * α ^ 3 + 96 * α ^ 2 + 24 * α + 1) (-(1 / 10)))
      ((fun α : ℝ => 200 * α ^ 4 + 224 * α ^ 3 + 96 * α ^ 2 + 24 * α + 1) 0) := by
    constructor <;> norm_num
  obtain ⟨α, hα, hα0⟩ := h h0
  exact ⟨α, hα, hα0⟩

end OMA.Fab

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_03065.main := by
  obtain ⟨α, ⟨hl, hu⟩, hQ⟩ := OMA.Fab.root
  have hpos : (0 : ℝ) < 1 + 2 * α ^ 2 := by positivity
  have hs : Real.sqrt (1 + 2 * α ^ 2) ^ 2 = 1 + 2 * α ^ 2 := Real.sq_sqrt hpos.le
  have hs0 : 0 < Real.sqrt (1 + 2 * α ^ 2) := Real.sqrt_pos.2 hpos
  have hc2 : ((Real.sqrt (1 + 2 * α ^ 2))⁻¹) ^ 2 = (1 + 2 * α ^ 2)⁻¹ := by
    rw [inv_pow, hs]
  refine ⟨α, ?_, ?_, ?_⟩
  · rw [OMA.Fab.m2, hc2]
    field_simp
    ring
  · rw [OMA.Fab.m4]
    have hc4 : ((Real.sqrt (1 + 2 * α ^ 2))⁻¹) ^ 4 = ((1 + 2 * α ^ 2)⁻¹) ^ 2 := by
      rw [← hc2, ← pow_mul]
    rw [hc4]
    field_simp
    linear_combination hQ
  · rw [OMA.Fab.m3]
    apply mul_ne_zero
    · exact pow_ne_zero _ (inv_ne_zero hs0.ne')
    · have : 0 < 12 * α ^ 3 + 12 * α ^ 2 + 6 * α + 1 := by
        nlinarith [sq_nonneg α, mul_nonneg (sq_nonneg α) (by linarith : (0:ℝ) ≤ α + 1 / 10)]
      exact this.ne'
