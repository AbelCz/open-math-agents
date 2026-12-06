import OMAStatements.S_arxiv_1911_03687
open OMA.S_arxiv_1911_03687 Filter Topology

noncomputable def LV : Network 2 3 where
  input := ![![1,0],![1,1],![0,1]]
  output := ![![2,0],![0,2],![0,0]]
  rate := fun _ => 1
  rate_pos := fun _ => one_pos
  changes := by
    intro i h
    fin_cases i <;> simp [funext_iff, Fin.forall_fin_two] at h

lemma LV_field (x : State 2) : field LV x = ![x 0 - x 0 * x 1, x 0 * x 1 - x 1] := by
  ext j
  fin_cases j <;> simp [field, flux, change, LV, Fin.sum_univ_three, Fin.prod_univ_two] <;> ring

lemma LV_zero : field LV ![1,1] = 0 := by
  rw [LV_field]; ext j; fin_cases j <;> simp

lemma LV_stoich (z : State 2) : z ∈ stoich LV := by
  have h0 : change LV 0 = ![1,0] := by ext j; fin_cases j <;> simp [change, LV] <;> norm_num
  have h1 : change LV 1 = ![-1,1] := by ext j; fin_cases j <;> simp [change, LV] <;> norm_num
  have h2 : change LV 2 = ![0,-1] := by ext j; fin_cases j <;> simp [change, LV] <;> norm_num
  have hm : ∀ i, change LV i ∈ stoich LV := fun i => Submodule.subset_span ⟨i, rfl⟩
  have e : z = (z 0 + z 1) • change LV 0 + (z 1) • change LV 1 := by
    rw [h0, h1]; ext j; fin_cases j <;> simp
  rw [e]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hm 0)) (Submodule.smul_mem _ _ (hm 1))

noncomputable def Hf (z : State 2) : ℝ := z 0 - Real.log (z 0) + (z 1 - Real.log (z 1))

lemma Hf_cons (T : ℝ) (hT : 0 ≤ T) (u : ℝ → State 2)
    (hu : ∀ t ∈ Set.Icc (0:ℝ) T, u t ∈ positive 2 ∧ HasDerivWithinAt u (field LV (u t)) (Set.Icc 0 T) t) :
    ∀ t ∈ Set.Icc (0:ℝ) T, Hf (u t) = Hf (u 0) := by
  have hd : ∀ t ∈ Set.Icc (0:ℝ) T, HasDerivWithinAt (fun s => Hf (u s)) 0 (Set.Icc 0 T) t := by
    intro t ht
    obtain ⟨hp, hv⟩ := hu t ht
    have h0 := (hasDerivWithinAt_pi.mp hv) 0
    have h1 := (hasDerivWithinAt_pi.mp hv) 1
    have p0 : 0 < u t 0 := hp 0
    have p1 : 0 < u t 1 := hp 1
    have a0 := h0.log p0.ne'
    have a1 := h1.log p1.ne'
    have := (h0.sub a0).add (h1.sub a1)
    refine this.congr_deriv ?_
    rw [LV_field]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    ring
  have hc : ContinuousOn (fun s => Hf (u s)) (Set.Icc 0 T) :=
    fun t ht => (hd t ht).continuousWithinAt
  intro t ht
  have := constant_of_has_deriv_right_zero hc (fun x hx => by
    refine (hd x ⟨hx.1, hx.2.le⟩).mono_of_mem_nhdsWithin ?_
    exact Filter.mem_of_superset (Icc_mem_nhdsGE hx.2) (Set.Icc_subset_Icc hx.1 le_rfl)) t ht
  exact this

lemma lvh_up (s : ℝ) (hs : 0 < s) : s - Real.log s - 1 ≤ (s - 1) ^ 2 / s := by
  have h := Real.one_sub_inv_le_log_of_pos hs
  have : (s - 1) ^ 2 / s = s - 2 + s⁻¹ := by field_simp; ring
  rw [this]; linarith

lemma lvh_low (s : ℝ) (hs : 0 < s) : (Real.sqrt s - 1) ^ 2 ≤ s - Real.log s - 1 := by
  have hr : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have h1 : Real.log s = 2 * Real.log (Real.sqrt s) := by
    conv_lhs => rw [← Real.sq_sqrt hs.le]
    rw [Real.log_pow]; push_cast; ring
  have h2 := Real.log_le_sub_one_of_pos hr
  have h3 := Real.sq_sqrt hs.le
  nlinarith

lemma lvh_close (e : ℝ) (he : 0 < e) (he1 : e ≤ 1) (s : ℝ) (hs : 0 < s)
    (hh : s - Real.log s - 1 ≤ e ^ 2 / 120) : |s - 1| < e := by
  have h1 := lvh_low s hs
  have hr : 0 ≤ Real.sqrt s := Real.sqrt_nonneg s
  have h3 := Real.sq_sqrt hs.le
  have h4 : (Real.sqrt s - 1) ^ 2 ≤ (e / 10) ^ 2 := by nlinarith
  have h5 : |Real.sqrt s - 1| ≤ e / 10 := by
    have := abs_le_of_sq_le_sq' h4 (by positivity)
    exact abs_le.mpr this
  rw [abs_le] at h5
  rw [abs_lt]
  constructor <;> nlinarith [h5.1, h5.2]

lemma lvh_start (e : ℝ) (he : 0 < e) (he1 : e ≤ 1) (s : ℝ) (hs : |s - 1| < e / 16) :
    s - Real.log s - 1 ≤ e ^ 2 / 240 := by
  rw [abs_lt] at hs
  have hs0 : 15 / 16 ≤ s := by linarith [hs.1]
  have hs1 : 0 < s := by linarith
  refine (lvh_up s hs1).trans ?_
  rw [div_le_iff₀ hs1]
  nlinarith [sq_nonneg e, hs.1, hs.2, mul_pos he he]

lemma lvh_nonneg (s : ℝ) (hs : 0 < s) : 0 ≤ s - Real.log s - 1 :=
  le_trans (sq_nonneg _) (lvh_low s hs)

lemma LV_stable : IsStable LV ![1,1] := by
  intro ε hε
  set e := min ε 1 with he
  have he0 : 0 < e := lt_min hε one_pos
  have he1 : e ≤ 1 := min_le_right _ _
  have hee : e ≤ ε := min_le_left _ _
  refine ⟨e / 16, by positivity, ?_⟩
  intro T hT u hu hu0 hd t ht
  have hcons := Hf_cons T hT u hu t ht
  have hd' : ∀ j, ‖((u 0 - ![1,1] : State 2)) j‖ < e / 16 := fun j =>
    (pi_norm_lt_iff (by positivity)).mp hd j
  have b0 := lvh_start e he0 he1 (u 0 0) (by simpa using hd' 0)
  have b1 := lvh_start e he0 he1 (u 0 1) (by simpa using hd' 1)
  have hp := (hu t ht).1
  have p0 : 0 < u t 0 := hp 0
  have p1 : 0 < u t 1 := hp 1
  have n0 := lvh_nonneg _ p0
  have n1 := lvh_nonneg _ p1
  have hcons' : u t 0 - Real.log (u t 0) + (u t 1 - Real.log (u t 1)) =
      u 0 0 - Real.log (u 0 0) + (u 0 1 - Real.log (u 0 1)) := hcons
  refine (pi_norm_lt_iff hε).mpr ?_
  intro j
  have key : ∀ j, ‖((u t - ![1,1] : State 2)) j‖ < e := by
    intro j
    fin_cases j
    · have := lvh_close e he0 he1 (u t 0) p0 (by nlinarith)
      simpa using this
    · have := lvh_close e he0 he1 (u t 1) p1 (by nlinarith)
      simpa using this
  exact lt_of_lt_of_le (key j) hee

lemma Hf_cont : ContinuousAt Hf ![1,1] := by
  unfold Hf
  have c0 : ContinuousAt (fun z : State 2 => z 0) ![1,1] := (continuous_apply 0).continuousAt
  have c1 : ContinuousAt (fun z : State 2 => z 1) ![1,1] := (continuous_apply 1).continuousAt
  exact (c0.sub (c0.log (by simp))).add (c1.sub (c1.log (by simp)))

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1911_03687.main) := by
  intro h
  have hpos : (![1,1] : State 2) ∈ positive 2 := by
    intro j; fin_cases j <;> simp
  obtain ⟨f, B, -, -, -, δ, hδ, hatt⟩ := h 2 3 (by norm_num) (by norm_num) LV ![1,1] hpos LV_zero LV_stable
  set d := min (δ / 2) 1 with hd
  have hd0 : 0 < d := lt_min (by positivity) one_pos
  have hdδ : d < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hx : (![1 + d, 1] : State 2) ∈ positiveClass LV ![1,1] := by
    refine ⟨?_, LV_stoich _⟩
    intro j; fin_cases j <;> simp <;> linarith
  have hxn : ‖(![1 + d, 1] : State 2) - ![1,1]‖ < δ := by
    refine (pi_norm_lt_iff hδ).mpr ?_
    intro j; fin_cases j <;> simp [abs_of_pos hd0, hdδ, hδ]
  obtain ⟨⟨u, hu⟩, hconv⟩ := hatt _ hx hxn
  have htend := hconv u hu
  have hcons : ∀ t, 0 ≤ t → Hf (u t) = Hf (u 0) := by
    intro t ht
    refine Hf_cons t ht u (fun s hs => ⟨(hu.2 s hs.1).1, ?_⟩) t ⟨ht, le_rfl⟩
    exact (hu.2 s hs.1).2.mono (Set.Icc_subset_Ici_self)
  have hlim : Tendsto (fun t => Hf (u t)) atTop (𝓝 (Hf ![1,1])) :=
    Hf_cont.tendsto.comp htend
  have hconst : Tendsto (fun t => Hf (u t)) atTop (𝓝 (Hf (u 0))) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht using (hcons t ht).symm)
  have heq := tendsto_nhds_unique hlim hconst
  rw [hu.1] at heq
  have hlog := Real.log_lt_sub_one_of_pos (show 0 < 1 + d by linarith) (by linarith)
  simp [Hf] at heq
  linarith
