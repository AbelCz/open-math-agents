import OMAStatements.S_mo_455929

open OMA.S_mo_455929 Filter Topology
open scoped NNReal

lemma sqrt_lip (d : ℝ) (hd : 0 < d) (x y : ℝ) :
    |Real.sqrt (max x d) - Real.sqrt (max y d)| ≤ |x - y| / (2 * Real.sqrt d) := by
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  have ha : d ≤ max x d := le_max_right _ _
  have hb : d ≤ max y d := le_max_right _ _
  have h1 : Real.sqrt d ≤ Real.sqrt (max x d) := Real.sqrt_le_sqrt ha
  have h2 : Real.sqrt d ≤ Real.sqrt (max y d) := Real.sqrt_le_sqrt hb
  have hsum : 0 < Real.sqrt (max x d) + Real.sqrt (max y d) := by linarith
  have hprod : (Real.sqrt (max x d) - Real.sqrt (max y d)) *
      (Real.sqrt (max x d) + Real.sqrt (max y d)) = max x d - max y d := by
    have e1 := Real.sq_sqrt (show 0 ≤ max x d by linarith)
    have e2 := Real.sq_sqrt (show 0 ≤ max y d by linarith)
    nlinarith
  have habs : |Real.sqrt (max x d) - Real.sqrt (max y d)| =
      |max x d - max y d| / (Real.sqrt (max x d) + Real.sqrt (max y d)) := by
    rw [← hprod, abs_mul, abs_of_pos hsum]; field_simp
  rw [habs]
  calc |max x d - max y d| / (Real.sqrt (max x d) + Real.sqrt (max y d))
      ≤ |max x d - max y d| / (2 * Real.sqrt d) :=
        div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by linarith)
    _ ≤ |x - y| / (2 * Real.sqrt d) :=
        div_le_div_of_nonneg_right (abs_max_sub_max_le_abs x y d) (by positivity)

lemma lip_phi (d : ℝ) (hd : 0 < d) : ∃ K : ℝ≥0, LipschitzWith K (fun y : ℝ => Real.sqrt (max y d)) := by
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  refine ⟨Real.toNNReal (1 / (2 * Real.sqrt d)), LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.dist_eq]
  calc _ ≤ |x - y| / (2 * Real.sqrt d) := sqrt_lip d hd x y
    _ = _ := by ring

lemma lip2 (d s m : ℝ) (hd : 0 < d) :
    ∃ K : ℝ≥0, LipschitzWith K (fun y : ℝ => 2 * Real.sqrt (max (y + s) d) + m) := by
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  refine ⟨Real.toNNReal (1 / Real.sqrt d), LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.dist_eq]
  have h := sqrt_lip d hd (x + s) (y + s)
  have e : 2 * Real.sqrt (max (x + s) d) + m - (2 * Real.sqrt (max (y + s) d) + m)
      = 2 * (Real.sqrt (max (x + s) d) - Real.sqrt (max (y + s) d)) := by ring
  rw [e, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have e2 : x + s - (y + s) = x - y := by ring
  rw [e2] at h
  calc 2 * |Real.sqrt (max (x + s) d) - Real.sqrt (max (y + s) d)|
      ≤ 2 * (|x - y| / (2 * Real.sqrt d)) := by linarith
    _ = 1 / Real.sqrt d * |x - y| := by field_simp

lemma odd_bd (w δ : ℝ) (hw : 0 ≤ w) (hδ : 0 < δ) :
    |2 * Real.sqrt (w + δ ^ 2) - 2 * Real.sqrt w| ≤ 2 * δ := by
  have h1 : Real.sqrt w ≤ Real.sqrt (w + δ ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  have h2 : Real.sqrt (w + δ ^ 2) ≤ Real.sqrt w + δ := by
    have : w + δ ^ 2 ≤ (Real.sqrt w + δ) ^ 2 := by
      have := Real.sq_sqrt hw
      nlinarith [Real.sqrt_nonneg w]
    calc Real.sqrt (w + δ ^ 2) ≤ Real.sqrt ((Real.sqrt w + δ) ^ 2) := Real.sqrt_le_sqrt this
      _ = Real.sqrt w + δ := Real.sqrt_sq (by positivity)
  rw [abs_le]; constructor <;> linarith

lemma even_bd (y δ : ℝ) (hδ : 0 < δ) :
    |2 * Real.sqrt (max y (δ ^ 2)) - 2 * δ - 2 * Real.sqrt (max y 0)| ≤ 2 * δ := by
  have hs : Real.sqrt (δ ^ 2) = δ := Real.sqrt_sq hδ.le
  rcases le_total y (δ ^ 2) with h | h
  · rw [max_eq_right h, hs]
    have h0 : Real.sqrt (max y 0) ≤ δ := by
      rw [← hs]; exact Real.sqrt_le_sqrt (max_le h (by positivity))
    have := Real.sqrt_nonneg (max y 0)
    rw [abs_le]; constructor <;> linarith
  · rw [max_eq_left h]
    have : max y 0 = y := max_eq_left (le_trans (by positivity) h)
    rw [this]
    rw [abs_le]; constructor <;> linarith

theorem OMA.solution : type_of% @OMA.S_mo_455929.main := by
  let δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hδ : ∀ n, 0 < δ n := fun n => by simp only [δ]; positivity
  have hδ2 : ∀ n, Real.sqrt (δ n ^ 2) = δ n := fun n => Real.sqrt_sq (hδ n).le
  have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let bN : ℕ → ℝ → ℝ := fun n y =>
    if Even n then 2 * Real.sqrt (max y (δ n ^ 2)) - 2 * δ n
    else 2 * Real.sqrt (max y 0 + δ n ^ 2)
  let Y : ℕ → ℝ → ℝ := fun n t => if Even n then 0 else t ^ 2 + 2 * δ n * t
  have hbd : ∀ n y, |bN n y - 2 * Real.sqrt (max y 0)| ≤ 2 * δ n := by
    intro n y
    by_cases hn : Even n
    · simp only [bN, if_pos hn]; exact even_bd y (δ n) (hδ n)
    · simp only [bN, if_neg hn]; exact odd_bd (max y 0) (δ n) (le_max_right _ _) (hδ n)
  refine ⟨fun y => 2 * Real.sqrt (max y 0), bN, Y, ?_, ?_, ?_, ?_⟩
  · intro n
    by_cases hn : Even n
    · have e : bN n = fun y => 2 * Real.sqrt (max (y + 0) (δ n ^ 2)) + (-(2 * δ n)) := by
        ext y; simp only [bN, if_pos hn]; ring_nf
      rw [e]; exact lip2 _ _ _ (by have := hδ n; positivity)
    · have e : bN n = fun y => 2 * Real.sqrt (max (y + δ n ^ 2) (δ n ^ 2)) + 0 := by
        ext y; simp only [bN, if_neg hn]
        have h := max_add_add_right y 0 (δ n ^ 2)
        rw [zero_add] at h; rw [← h]; simp
      rw [e]; exact lip2 _ _ _ (by have := hδ n; positivity)
  · intro K _
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have := hδlim.eventually (gt_mem_nhds (show (0:ℝ) < ε / 2 by positivity))
    filter_upwards [this] with n hn x _
    rw [Real.dist_eq, abs_sub_comm]
    have := hbd n x
    linarith
  · intro n
    by_cases hn : Even n
    · have e0 : Y n 0 = 0 := by simp [Y, hn]
      refine ⟨e0, fun t ht => ?_⟩
      have eY : Y n = fun _ => 0 := by ext t; simp [Y, hn]
      have ev : bN n (Y n t) = 0 := by
        simp only [eY, bN, if_pos hn]
        rw [max_eq_right (by positivity), hδ2]; ring
      rw [ev, eY]
      exact (hasDerivAt_const t (0:ℝ)).hasDerivWithinAt
    · refine ⟨by simp [Y, hn], fun t ht => ?_⟩
      have eY : Y n = fun t => t ^ 2 + 2 * δ n * t := by ext t; simp [Y, hn]
      have hd : HasDerivAt (fun t : ℝ => t ^ 2 + 2 * δ n * t) (2 * t + 2 * δ n) t := by
        have h1 := hasDerivAt_pow 2 t
        have h2 := (hasDerivAt_id t).const_mul (2 * δ n)
        exact (h1.add h2).congr_deriv (by norm_num)
      have ev : bN n (Y n t) = 2 * t + 2 * δ n := by
        have ht0 := ht.1
        have hnn : 0 ≤ t ^ 2 + 2 * δ n * t := by have := hδ n; positivity
        simp only [eY, bN, if_neg hn]
        rw [max_eq_left hnn]
        have : t ^ 2 + 2 * δ n * t + δ n ^ 2 = (t + δ n) ^ 2 := by ring
        rw [this, Real.sqrt_sq (by have := hδ n; positivity)]; ring
      rw [ev, eY]
      exact hd.hasDerivWithinAt
  · rintro ⟨y, hy⟩
    have hφ : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop :=
      tendsto_atTop_mono (fun k => by simp only [id]; omega) tendsto_id
    have hφ' : Tendsto (fun k : ℕ => 2 * k) atTop atTop :=
      tendsto_atTop_mono (fun k => by simp only [id]; omega) tendsto_id
    have h1 : y ≤ 0 := le_of_tendsto' (hy.comp hφ') (fun k => by
      simp [Y, show Even (2 * k) from ⟨k, by ring⟩])
    have h2 : 1 ≤ y := ge_of_tendsto' (hy.comp hφ) (fun k => by
      have hn : ¬ Even (2 * k + 1) := by simp
      simp only [Function.comp, Y, if_neg hn]
      have := hδ (2 * k + 1)
      nlinarith)
    linarith
