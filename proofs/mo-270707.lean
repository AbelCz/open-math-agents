import OMAStatements.S_mo_270707

open MeasureTheory ProbabilityTheory
open scoped ENNReal

lemma uni_int {D : ℕ} (f : Fin D → ℝ) :
    ∫ x, f x ∂(uniformOn (Set.univ : Set (Fin D))) = (∑ k, f k) / D := by
  have : uniformOn (Set.univ : Set (Fin D)) = (D : ENNReal)⁻¹ • Measure.count := by
    simp [uniformOn, ProbabilityTheory.cond, Measure.count_univ]
  rw [this, integral_smul_measure, integral_fintype .of_finite]
  simp [Measure.real, Finset.sum_div, div_eq_inv_mul, Finset.mul_sum, mul_comm]

lemma sum_fin_val (D : ℕ) : (∑ k : Fin D, (k.val : ℝ)) = D * (D - 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => (k : ℝ)) D]
  induction D with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma part1 (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (n D : ℕ) (hn : 0 < n) (hD : 0 < D)
      (X : Fin n → Ω → Fin D) (ε : ℝ) (hε : 0 ≤ ε)
      (hlaw : ∀ i, HasLaw (X i) (uniformOn Set.univ) P)
      (hind : ∀ i j, i ≠ j → IndepFun (X i) (X j) P) :
        P {ω | |(∑ i, ((X i ω).val : ℝ)) - (n : ℝ) * D / 2| ≤ ε} ≤
          ENNReal.ofReal (16 * (ε + (D : ℝ)^2) / n) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hDR : (1 : ℝ) ≤ D := by exact_mod_cast hD
  set g : Fin D → ℝ := fun k => (k.val : ℝ) with hg
  have hgm : Measurable g := measurable_of_finite g
  set Y : Fin n → Ω → ℝ := fun i => g ∘ X i with hY
  have hYm : ∀ i, AEMeasurable (Y i) P := fun i => hgm.comp_aemeasurable (hlaw i).aemeasurable
  have hbd : ∀ i ω, Y i ω ∈ Set.Icc (0:ℝ) (D - 1) := by
    intro i ω
    have h1 := (X i ω).isLt
    refine ⟨by simp [hY, hg], ?_⟩
    have : ((X i ω).val : ℝ) + 1 ≤ D := by exact_mod_cast h1
    simp only [hY, hg, Function.comp]; linarith
  have hL : ∀ i, MemLp (Y i) 2 P := by
    intro i
    refine MemLp.of_bound (hYm i).aestronglyMeasurable (D : ℝ) (ae_of_all _ fun ω => ?_)
    have := hbd i ω
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [this.1, this.2]
  have hmean : ∀ i, P[Y i] = ((D:ℝ) - 1) / 2 := by
    intro i
    have := (hlaw i).integral_comp (f := g) hgm.aestronglyMeasurable
    rw [hY]; simp only [this]
    rw [uni_int]
    simp only [hg]
    rw [sum_fin_val]; field_simp
  have hvar : ∀ i, variance (Y i) P ≤ (((D:ℝ) - 1) / 2) ^ 2 := by
    intro i
    have := variance_le_sq_of_bounded (μ := P) (a := 0) (b := (D:ℝ) - 1) (X := Y i)
      (ae_of_all _ (hbd i)) (hYm i)
    simpa using this
  set Z : Ω → ℝ := ∑ i, Y i with hZ
  have hZL : MemLp Z 2 P := memLp_finsetSum' _ (fun i _ => hL i)
  have hZe : P[Z] = n * (((D:ℝ) - 1) / 2) := by
    rw [hZ]; simp only [Finset.sum_apply]
    rw [integral_finsetSum _ (fun i _ => (hL i).integrable (by norm_num))]
    simp [hmean]
  have hZv : variance Z P ≤ n * (((D:ℝ) - 1) / 2) ^ 2 := by
    rw [hZ, IndepFun.variance_sum (fun i _ => hL i)]
    · calc ∑ i, variance (Y i) P ≤ ∑ _i : Fin n, (((D:ℝ) - 1) / 2) ^ 2 :=
            Finset.sum_le_sum fun i _ => hvar i
        _ = _ := by simp
    · intro i _ j _ hij
      exact (hind i j hij).comp hgm hgm
  by_cases hbig : (n : ℝ) / 4 < ε
  · calc P _ ≤ 1 := prob_le_one
      _ ≤ ENNReal.ofReal (16 * (ε + (D : ℝ)^2) / n) := by
        rw [← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        rw [le_div_iff₀ hnR]
        nlinarith
  · push_neg at hbig
    set c : ℝ := n / 2 - ε with hc
    have hcpos : 0 < c := by rw [hc]; linarith
    have hsub : {ω | |(∑ i, ((X i ω).val : ℝ)) - (n : ℝ) * D / 2| ≤ ε} ⊆
        {ω | c ≤ |Z ω - P[Z]|} := by
      intro ω hω
      simp only [Set.mem_setOf_eq] at hω ⊢
      have hz : Z ω = ∑ i, ((X i ω).val : ℝ) := by simp [hZ, hY, hg, Finset.sum_apply]
      rw [hz, hZe]
      have := (abs_le.mp hω).1
      rw [le_abs]; left; rw [hc]; nlinarith
    refine (measure_mono hsub).trans ((meas_ge_le_variance_div_sq hZL hcpos).trans ?_)
    apply ENNReal.ofReal_le_ofReal
    have hc4 : (n:ℝ) / 4 ≤ c := by rw [hc]; linarith
    rw [div_le_div_iff₀ (by positivity) hnR]
    have h1 : variance Z P * n ≤ (n * (((D:ℝ) - 1) / 2) ^ 2) * n :=
      mul_le_mul_of_nonneg_right hZv hnR.le
    have h2 : ((n:ℝ)/4)^2 ≤ c^2 := pow_le_pow_left₀ (by positivity) hc4 2
    have h3 : (((D:ℝ) - 1) / 2) ^ 2 ≤ D^2 := by nlinarith
    have h4 : 0 ≤ (ε : ℝ) * (D:ℝ)^2 := by positivity
    have hvn : 0 ≤ variance Z P := variance_nonneg _ _
    nlinarith [mul_le_mul_of_nonneg_left h3 (mul_nonneg hnR.le hnR.le), mul_nonneg hvn hnR.le,
      mul_le_mul_of_nonneg_left h2 hvn]

lemma part2 (n : ℕ) (hn : 0 < n) :
      let P : Measure (Fin 2) := uniformOn Set.univ
      ∃ X : Fin n → Fin 2 → Fin 2,
        (∀ i, HasLaw (X i) (uniformOn Set.univ) P) ∧
        P {ω | (∑ i, ((X i ω).val : ℝ)) = (n : ℝ) * 2 / 2} = 1/2 := by
  intro P
  refine ⟨fun _ => id, fun _ => HasLaw.id, ?_⟩
  have hs : {ω : Fin 2 | (∑ _i : Fin n, (((id ω : Fin 2)).val : ℝ)) = (n : ℝ) * 2 / 2} = {1} := by
    ext ω
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    fin_cases ω <;> simp [hn']
  rw [hs]
  simp [P, uniformOn_univ, Measure.count_singleton]

theorem OMA.solution : type_of% @OMA.S_mo_270707.main := by
  refine ⟨?_, part2⟩
  intro Ω _ P _ n D hn hD X ε hε hl hi
  exact part1 Ω P n D hn hD X ε hε hl hi
