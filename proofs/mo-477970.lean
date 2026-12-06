import OMAStatements.S_mo_477970
import Mathlib

open MeasureTheory Set Filter Topology OMA.S_mo_477970

/-- the averaging functionals -/
noncomputable def son18_a (n : ℕ) (f : ℝ →ₘ[μ] ℝ) : ℝ :=
  (Real.exp n / n) * ∫ x in Icc (0:ℝ) (Real.exp (-n)), (f : ℝ → ℝ) x ∂μ

lemma son18_young (t : ℝ) (n : ℕ) :
    Real.exp n * t ≤ Φ t + 1 - Real.exp n + n * Real.exp n := by
  have h := Real.add_one_le_exp (t - n)
  have h2 : Real.exp (t - n) = Real.exp t / Real.exp n := Real.exp_sub _ _
  have hp : 0 < Real.exp n := Real.exp_pos _
  rw [h2, le_div_iff₀ hp] at h
  have h4 : Real.exp t ≤ Real.exp |t| := Real.exp_le_exp.mpr (le_abs_self t)
  unfold Φ
  nlinarith

lemma son18_abs_le_Phi (t : ℝ) : |t| ≤ Φ t := by
  unfold Φ
  have := Real.add_one_le_exp |t|
  linarith

lemma son18_mu_Icc (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) : μ (Icc 0 δ) = ENNReal.ofReal δ := by
  unfold μ
  rw [Measure.restrict_apply measurableSet_Icc]
  have : Icc (0:ℝ) δ ∩ Icc 0 1 = Icc 0 δ := by
    ext x; simp only [mem_inter_iff, mem_Icc]; constructor
    · intro h; exact h.1
    · intro h; exact ⟨h, h.1, h.2.trans h1⟩
  rw [this, Real.volume_Icc]; simp

lemma son18_Phi_nonneg (t : ℝ) : 0 ≤ Φ t := le_trans (abs_nonneg t) (son18_abs_le_Phi t)

lemma son18_Phi_cont : Continuous Φ := by
  unfold Φ
  exact (Real.continuous_exp.comp continuous_abs).sub continuous_const

lemma son18_integrable_u (f : ℝ →ₘ[μ] ℝ) (k : ℝ) (hk : k ∈ lux f) :
    Integrable (fun x => Φ ((f : ℝ → ℝ) x / k)) μ := by
  obtain ⟨hk0, hk1⟩ := hk
  have hm : AEStronglyMeasurable (f : ℝ → ℝ) μ := f.aestronglyMeasurable
  refine ⟨?_, ?_⟩
  · exact son18_Phi_cont.comp_aestronglyMeasurable (by simpa [div_eq_mul_inv] using MeasureTheory.AEStronglyMeasurable.mul_const hm k⁻¹)
  · unfold HasFiniteIntegral
    have : ∀ x, ‖Φ ((f : ℝ → ℝ) x / k)‖ₑ = ENNReal.ofReal (Φ ((f : ℝ → ℝ) x / k)) := fun x =>
      Real.enorm_eq_ofReal (son18_Phi_nonneg _)
    simp only [this]
    exact lt_of_le_of_lt hk1 ENNReal.one_lt_top

lemma son18_key (f : ℝ →ₘ[μ] ℝ) (k : ℝ) (hk : k ∈ lux f) (n : ℕ) (hn : 1 ≤ n) :
    Integrable (f : ℝ → ℝ) μ ∧ |son18_a n f| ≤ 2 * k := by
  have hu := son18_integrable_u f k hk
  obtain ⟨hk0, hk1⟩ := hk
  set g : ℝ → ℝ := (f : ℝ → ℝ) with hg
  have hgabs : ∀ x, |g x| ≤ k * Φ (g x / k) := by
    intro x
    have := son18_abs_le_Phi (g x / k)
    rw [abs_div, abs_of_pos hk0, div_le_iff₀ hk0] at this
    linarith
  have hint : Integrable g μ := by
    have hm : AEStronglyMeasurable (f : ℝ → ℝ) μ := f.aestronglyMeasurable
    refine Integrable.mono' (hu.const_mul k) hm (Eventually.of_forall ?_)
    intro x
    simpa [Real.norm_eq_abs] using hgabs x
  refine ⟨hint, ?_⟩
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  set δ : ℝ := Real.exp (-n) with hδ
  have hδ0 : 0 < δ := Real.exp_pos _
  have hδ1 : δ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hen : Real.exp n * δ = 1 := by rw [hδ, ← Real.exp_add]; simp
  have hepos : 0 < Real.exp n := Real.exp_pos _
  set A : Set ℝ := Icc 0 δ with hA
  have hmA : μ.real A = δ := by
    rw [Measure.real, hA, son18_mu_Icc δ hδ0.le hδ1, ENNReal.toReal_ofReal hδ0.le]
  have hgA : IntegrableOn (fun x => |g x|) A μ := hint.abs.integrableOn
  have huA : IntegrableOn (fun x => Φ (g x / k)) A μ := hu.integrableOn
  have hpt : ∀ x ∈ A, Real.exp n * (|g x| / k) ≤ Φ (g x / k) + (1 - Real.exp n + n * Real.exp n) := by
    intro x _
    have := son18_young (|g x| / k) n
    have hΦ : Φ (|g x| / k) = Φ (g x / k) := by
      simp [Φ, abs_div, abs_of_pos hk0]
    rw [hΦ] at this
    linarith
  have hmono := setIntegral_mono_on (μ := μ) (s := A)
    ((hgA.div_const k).const_mul (Real.exp n))
    (huA.add (integrableOn_const (by
      rw [hA]; exact (son18_mu_Icc δ hδ0.le hδ1 ▸ ENNReal.ofReal_ne_top))))
    measurableSet_Icc hpt
  have hu1 : ∫ x, Φ (g x / k) ∂μ ≤ 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun x => son18_Phi_nonneg _)) hu.aestronglyMeasurable]
    have := ENNReal.toReal_mono ENNReal.one_ne_top hk1
    simpa using this
  have hu2 : ∫ x in A, Φ (g x / k) ∂μ ≤ 1 :=
    le_trans (setIntegral_le_integral hu (Eventually.of_forall (fun x => son18_Phi_nonneg _))) hu1
  simp only [Pi.add_apply] at hmono
  rw [integral_add huA (integrableOn_const (by
      rw [hA]; exact (son18_mu_Icc δ hδ0.le hδ1 ▸ ENNReal.ofReal_ne_top))),
    setIntegral_const, hmA, integral_const_mul, integral_div] at hmono
  set I : ℝ := ∫ x in A, |g x| ∂μ with hI
  have hI0 : 0 ≤ I := setIntegral_nonneg measurableSet_Icc (fun x _ => abs_nonneg _)
  have h5 : Real.exp n / k * I ≤ n + 1 := by
    have e1 : δ • (1 - Real.exp n + n * Real.exp n) = δ - 1 + n := by
      rw [smul_eq_mul]
      have : δ * Real.exp n = 1 := by rw [mul_comm]; exact hen
      nlinarith
    have hδ' : δ ≤ 1 := hδ1
    calc Real.exp n / k * I = Real.exp n * (I / k) := by ring
      _ ≤ _ := hmono
      _ ≤ 1 + (δ - 1 + n) := by rw [e1] at *; linarith
      _ ≤ n + 1 := by linarith
  have h6 : |∫ x in A, g x ∂μ| ≤ I := by
    simpa [hI, Real.norm_eq_abs] using abs_integral_le_integral_abs (μ := μ.restrict A) (f := g)
  unfold son18_a
  rw [abs_mul, abs_of_pos (div_pos hepos hn0)]
  calc Real.exp n / n * |∫ x in A, g x ∂μ| ≤ Real.exp n / n * I :=
        mul_le_mul_of_nonneg_left h6 (div_pos hepos hn0).le
    _ = (Real.exp n / k * I) * (k / n) := by field_simp
    _ ≤ (n + 1) * (k / n) := mul_le_mul_of_nonneg_right h5 (div_pos hk0 hn0).le
    _ ≤ 2 * k := by
        rw [← mul_div_assoc, div_le_iff₀ hn0]
        nlinarith

lemma son18_a_add (n : ℕ) (f g : ℝ →ₘ[μ] ℝ) (hf : Integrable (f : ℝ → ℝ) μ)
    (hg : Integrable (g : ℝ → ℝ) μ) : son18_a n (f + g) = son18_a n f + son18_a n g := by
  unfold son18_a
  rw [← mul_add]
  congr 1
  have h : ∫ x in Icc (0:ℝ) (Real.exp (-n)), ((f + g : ℝ →ₘ[μ] ℝ) : ℝ → ℝ) x ∂μ
      = ∫ x in Icc (0:ℝ) (Real.exp (-n)), ((f : ℝ → ℝ) x + (g : ℝ → ℝ) x) ∂μ :=
    integral_congr_ae (ae_restrict_of_ae (AEEqFun.coeFn_add f g))
  rw [h, integral_add hf.integrableOn hg.integrableOn]

lemma son18_a_smul (n : ℕ) (c : ℝ) (f : ℝ →ₘ[μ] ℝ) : son18_a n (c • f) = c * son18_a n f := by
  unfold son18_a
  have h : ∫ x in Icc (0:ℝ) (Real.exp (-n)), ((c • f : ℝ →ₘ[μ] ℝ) : ℝ → ℝ) x ∂μ
      = ∫ x in Icc (0:ℝ) (Real.exp (-n)), c * (f : ℝ → ℝ) x ∂μ :=
    integral_congr_ae (ae_restrict_of_ae ((AEEqFun.coeFn_smul c f).mono (fun x hx => by simpa using hx)))
  rw [h, integral_const_mul]; ring

lemma son18_a_zero (n : ℕ) : son18_a n 0 = 0 := by
  have := son18_a_smul n 0 0
  simpa using this

noncomputable def son18_F : Submodule ℝ (ℝ →ₘ[μ] ℝ) where
  carrier := {f | Integrable (f : ℝ → ℝ) μ ∧ ∃ C : ℝ, ∀ n, |son18_a n f| ≤ C}
  zero_mem' := by
    refine ⟨?_, 0, fun n => by simp [son18_a_zero]⟩
    exact (integrable_zero ℝ ℝ μ).congr (AEEqFun.coeFn_zero.symm)
  add_mem' := by
    rintro f g ⟨hf, C, hC⟩ ⟨hg, D, hD⟩
    refine ⟨(hf.add hg).congr (AEEqFun.coeFn_add f g).symm, C + D, fun n => ?_⟩
    rw [son18_a_add n f g hf hg]
    exact (abs_add_le _ _).trans (add_le_add (hC n) (hD n))
  smul_mem' := by
    rintro c f ⟨hf, C, hC⟩
    refine ⟨(hf.smul c).congr (AEEqFun.coeFn_smul c f).symm, |c| * C, fun n => ?_⟩
    rw [son18_a_smul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hC n) (abs_nonneg c)

noncomputable def son18_U : Ultrafilter ℕ := Filter.hyperfilter ℕ

lemma son18_U_le : (son18_U : Filter ℕ) ≤ atTop := by
  have := Filter.hyperfilter_le_cofinite (α := ℕ)
  rw [Nat.cofinite_eq_atTop] at this
  exact this

lemma son18_tendsto (f : ℝ →ₘ[μ] ℝ) (hf : f ∈ son18_F) :
    Tendsto (fun n => son18_a n f) (son18_U : Filter ℕ)
      (𝓝 (limUnder (son18_U : Filter ℕ) (fun n => son18_a n f))) := by
  obtain ⟨_, C, hC⟩ := hf
  apply tendsto_nhds_limUnder
  have hs : IsCompact (Icc (-C) C) := isCompact_Icc
  have hle : ((son18_U.map (fun n => son18_a n f) : Ultrafilter ℝ) : Filter ℝ) ≤ 𝓟 (Icc (-C) C) := by
    rw [Ultrafilter.coe_map, le_principal_iff]
    refine Filter.mem_map.mpr (Eventually.of_forall ?_)
    intro n
    exact abs_le.mp (hC n)
  obtain ⟨x, _, hx⟩ := hs.ultrafilter_le_nhds _ hle
  exact ⟨x, by rw [Ultrafilter.coe_map] at hx; exact hx⟩

noncomputable def son18_phi0 : son18_F →ₗ[ℝ] ℝ where
  toFun f := limUnder (son18_U : Filter ℕ) (fun n => son18_a n (f : ℝ →ₘ[μ] ℝ))
  map_add' f g := by
    have hf := son18_tendsto f f.2
    have hg := son18_tendsto g g.2
    have hfg := hf.add hg
    have : (fun n => son18_a n ((f : ℝ →ₘ[μ] ℝ) + g)) = fun n => son18_a n f + son18_a n g :=
      funext fun n => son18_a_add n f g f.2.1 g.2.1
    show limUnder _ (fun n => son18_a n ((f : ℝ →ₘ[μ] ℝ) + g)) = _
    rw [this]
    exact hfg.limUnder_eq
  map_smul' c f := by
    have hf := son18_tendsto f f.2
    have h2 := son18_tendsto (c • (f : ℝ →ₘ[μ] ℝ)) (Submodule.smul_mem _ c f.2)
    have : (fun n => son18_a n (c • (f : ℝ →ₘ[μ] ℝ))) = fun n => c * son18_a n f :=
      funext fun n => son18_a_smul n c f
    simp only [RingHom.id_apply, smul_eq_mul]
    show limUnder _ (fun n => son18_a n (c • (f : ℝ →ₘ[μ] ℝ))) = c * limUnder _ _
    rw [this]
    exact (hf.const_mul c).limUnder_eq

lemma son18_mem (f : ℝ →ₘ[μ] ℝ) (hne : (lux f).Nonempty) : f ∈ son18_F := by
  obtain ⟨k, hk⟩ := hne
  refine ⟨(son18_key f k hk 1 le_rfl).1, 2 * k, fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hk0 := hk.1
    simp [son18_a]
    linarith
  · exact (son18_key f k hk n hn).2

lemma son18_lim_le (f : ℝ →ₘ[μ] ℝ) (hf : f ∈ son18_F) (C : ℝ) (hC : ∀ n, 1 ≤ n → |son18_a n f| ≤ C) :
    |limUnder (son18_U : Filter ℕ) (fun n => son18_a n f)| ≤ C := by
  have h := (son18_tendsto f hf).abs
  refine le_of_tendsto h ?_
  have : ∀ᶠ n in (atTop : Filter ℕ), 1 ≤ n := eventually_ge_atTop 1
  exact (this.filter_mono son18_U_le).mono (fun n hn => hC n hn)

lemma son18_bound (φ : (ℝ →ₘ[μ] ℝ) →ₗ[ℝ] ℝ) (hφ : ∀ f (hf : f ∈ son18_F), φ f = son18_phi0 ⟨f, hf⟩) :
    ∀ f : ℝ →ₘ[μ] ℝ, (lux f).Nonempty → |φ f| ≤ 2 * lnorm f := by
  intro f hne
  have hf := son18_mem f hne
  rw [hφ f hf]
  have h : ∀ k ∈ lux f, |son18_phi0 ⟨f, hf⟩| / 2 ≤ k := by
    intro k hk
    have := son18_lim_le f hf (2 * k) (fun n hn => (son18_key f k hk n hn).2)
    show |limUnder (son18_U : Filter ℕ) (fun n => son18_a n f)| / 2 ≤ k
    linarith
  have := le_csInf hne h
  unfold lnorm
  linarith

lemma son18_mu_univ : μ univ = 1 := by
  unfold μ
  rw [Measure.restrict_apply_univ, Real.volume_Icc]; simp

noncomputable def son18_ind (s : Set ℝ) (hs : MeasurableSet s) : ℝ →ₘ[μ] ℝ :=
  AEEqFun.mk (s.indicator (fun _ => (1:ℝ))) (measurable_const.indicator hs).aestronglyMeasurable

lemma son18_ind_coe (s : Set ℝ) (hs : MeasurableSet s) :
    ((son18_ind s hs : ℝ →ₘ[μ] ℝ) : ℝ → ℝ) =ᵐ[μ] s.indicator (fun _ => (1:ℝ)) :=
  AEEqFun.coeFn_mk _ _

lemma son18_exp_half : Real.exp (1/2) ≤ 2 := by
  have h1 : Real.exp (1/2) * Real.exp (1/2) = Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have h2 := Real.exp_one_lt_d9
  have h3 := Real.exp_pos (1/2)
  nlinarith

lemma son18_ind_lux (s : Set ℝ) (hs : MeasurableSet s) : (2:ℝ) ∈ lux (son18_ind s hs) := by
  refine ⟨by norm_num, ?_⟩
  have hpt : ∀ x, ENNReal.ofReal (Φ ((s.indicator (fun _ => (1:ℝ))) x / 2)) ≤ 1 := by
    intro x
    have : Φ ((s.indicator (fun _ => (1:ℝ))) x / 2) ≤ 1 := by
      unfold Φ
      by_cases hx : x ∈ s
      · simp only [Set.indicator_of_mem hx]
        have := son18_exp_half
        rw [abs_of_pos (by norm_num)]
        linarith
      · simp [Set.indicator_of_notMem hx]
    calc ENNReal.ofReal _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal this
      _ = 1 := by simp
  calc ∫⁻ x, ENNReal.ofReal (Φ (((son18_ind s hs : ℝ →ₘ[μ] ℝ) : ℝ → ℝ) x / 2)) ∂μ
      = ∫⁻ x, ENNReal.ofReal (Φ ((s.indicator (fun _ => (1:ℝ))) x / 2)) ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [son18_ind_coe s hs] with x hx
        rw [hx]
    _ ≤ ∫⁻ x, 1 ∂μ := lintegral_mono hpt
    _ = 1 := by simp [son18_mu_univ]

lemma son18_a_ind (s : Set ℝ) (hs : MeasurableSet s) (n : ℕ) (hn : 1 ≤ n) :
    |son18_a n (son18_ind s hs)| ≤ 1 / n := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  unfold son18_a
  set δ : ℝ := Real.exp (-n) with hδ
  have hδ0 : 0 < δ := Real.exp_pos _
  have hδ1 : δ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hen : Real.exp n * δ = 1 := by rw [hδ, ← Real.exp_add]; simp
  have hepos : 0 < Real.exp n := Real.exp_pos _
  have hmA : μ.real (Icc (0:ℝ) δ) = δ := by
    rw [Measure.real, son18_mu_Icc δ hδ0.le hδ1, ENNReal.toReal_ofReal hδ0.le]
  have hI : ‖∫ x in Icc (0:ℝ) δ, ((son18_ind s hs : ℝ →ₘ[μ] ℝ) : ℝ → ℝ) x ∂μ‖ ≤ 1 * μ.real (Icc (0:ℝ) δ) := by
    refine norm_setIntegral_le_of_norm_le_const_ae
      (by rw [son18_mu_Icc δ hδ0.le hδ1]; exact ENNReal.ofReal_lt_top) ?_
    refine ae_restrict_of_ae ?_
    filter_upwards [son18_ind_coe s hs] with x hx
    rw [hx]
    by_cases hxs : x ∈ s <;> simp [hxs]
  rw [hmA, one_mul, Real.norm_eq_abs] at hI
  rw [abs_mul, abs_of_pos (div_pos hepos hn0)]
  calc Real.exp n / n * |∫ x in Icc (0:ℝ) δ, ((son18_ind s hs : ℝ →ₘ[μ] ℝ) : ℝ → ℝ) x ∂μ|
      ≤ Real.exp n / n * δ := mul_le_mul_of_nonneg_left hI (div_pos hepos hn0).le
    _ = 1 / n := by
        rw [div_mul_eq_mul_div, hen]

lemma son18_phi_ind (φ : (ℝ →ₘ[μ] ℝ) →ₗ[ℝ] ℝ) (hφ : ∀ f (hf : f ∈ son18_F), φ f = son18_phi0 ⟨f, hf⟩)
    (s : Set ℝ) (hs : MeasurableSet s) : φ (son18_ind s hs) = 0 := by
  have hmem := son18_mem _ ⟨2, son18_ind_lux s hs⟩
  rw [hφ _ hmem]
  have ht : Tendsto (fun n : ℕ => son18_a n (son18_ind s hs)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall (fun n => abs_nonneg _)) ?_ tendsto_one_div_atTop_nhds_zero_nat
    filter_upwards [eventually_ge_atTop 1] with n hn using son18_a_ind s hs n hn
  exact (ht.mono_left son18_U_le).limUnder_eq

noncomputable def son18_h : ℝ →ₘ[μ] ℝ :=
  AEEqFun.mk (fun x => -Real.log x) (Real.measurable_log.neg).aestronglyMeasurable

lemma son18_h_coe : ((son18_h : ℝ →ₘ[μ] ℝ) : ℝ → ℝ) =ᵐ[μ] fun x => -Real.log x :=
  AEEqFun.coeFn_mk _ _

lemma son18_set_eq (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (F : ℝ → ℝ) :
    ∫ x in Icc (0:ℝ) δ, F x ∂μ = ∫ x in (0:ℝ)..δ, F x := by
  unfold μ
  rw [Measure.restrict_restrict measurableSet_Icc]
  have : Icc (0:ℝ) δ ∩ Icc 0 1 = Icc 0 δ := by
    ext x; simp only [mem_inter_iff, mem_Icc]; constructor
    · intro h; exact h.1
    · intro h; exact ⟨h, h.1, h.2.trans h1⟩
  rw [this, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h0]

lemma son18_a_h (n : ℕ) (hn : 1 ≤ n) : son18_a n son18_h = (n + 1) / n := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  unfold son18_a
  set δ : ℝ := Real.exp (-n) with hδ
  have hδ0 : 0 < δ := Real.exp_pos _
  have hδ1 : δ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hen : Real.exp n * δ = 1 := by rw [hδ, ← Real.exp_add]; simp
  have hlog : Real.log δ = -n := by rw [hδ, Real.log_exp]
  have h1 : ∫ x in Icc (0:ℝ) δ, ((son18_h : ℝ →ₘ[μ] ℝ) : ℝ → ℝ) x ∂μ
      = ∫ x in Icc (0:ℝ) δ, -Real.log x ∂μ :=
    integral_congr_ae (ae_restrict_of_ae son18_h_coe)
  rw [h1, son18_set_eq δ hδ0.le hδ1, intervalIntegral.integral_neg, integral_log]
  simp only [Real.log_zero, mul_zero, zero_mul, sub_zero, zero_sub, hlog, add_zero]
  have : Real.exp n / n * -(δ * -(n:ℝ) - δ) = (Real.exp n * δ) * (n + 1) / n := by
    field_simp; ring
  rw [this, hen]; simp

noncomputable def son18_f0 (x : ℝ) : ℝ := x ^ (-(1/3 : ℝ)) - 1

lemma son18_f0_int : IntervalIntegrable son18_f0 MeasureTheory.volume 0 1 := by
  unfold son18_f0
  exact (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).sub intervalIntegrable_const

lemma son18_f0_integral : ∫ x in (0:ℝ)..1, son18_f0 x = 1 / 2 := by
  unfold son18_f0
  rw [intervalIntegral.integral_sub (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
    intervalIntegrable_const, integral_rpow (Or.inl (by norm_num))]
  simp only [intervalIntegral.integral_const]
  rw [Real.zero_rpow (by norm_num), Real.one_rpow]
  norm_num

lemma son18_Phi_log (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    Φ ((-Real.log x) / 3) = son18_f0 x := by
  unfold Φ son18_f0
  have hl : Real.log x ≤ 0 := Real.log_nonpos hx0.le hx1
  rw [abs_of_nonneg (by linarith), Real.rpow_def_of_pos hx0]
  congr 2
  ring

lemma son18_h_lux : (3:ℝ) ∈ lux son18_h := by
  refine ⟨by norm_num, ?_⟩
  have hae : ∀ᵐ x ∂μ, x ∈ Ioc (0:ℝ) 1 := by
    unfold μ
    rw [ae_restrict_iff' measurableSet_Icc]
    have : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by
      simpa using (Measure.ae_ne volume (0:ℝ))
    filter_upwards [this] with x hx hxI
    exact ⟨lt_of_le_of_ne hxI.1 (Ne.symm hx), hxI.2⟩
  have h1 : ∫⁻ x, ENNReal.ofReal (Φ (((son18_h : ℝ →ₘ[μ] ℝ) : ℝ → ℝ) x / 3)) ∂μ
      = ∫⁻ x, ENNReal.ofReal (son18_f0 x) ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [son18_h_coe, hae] with x hx hxI
    rw [hx, son18_Phi_log x hxI.1 hxI.2]
  rw [h1]
  have hint : Integrable son18_f0 μ := by
    unfold μ
    have := (intervalIntegrable_iff_integrableOn_Icc_of_le (zero_le_one' ℝ)).mp son18_f0_int
    exact this
  have hnn : 0 ≤ᵐ[μ] son18_f0 := by
    filter_upwards [hae] with x hxI
    unfold son18_f0
    have := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hxI.1 hxI.2 (by norm_num : -(1/3:ℝ) ≤ 0)
    simp only [Pi.zero_apply]
    linarith
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  have : ∫ x, son18_f0 x ∂μ = 1 / 2 := by
    show ∫ x in Icc (0:ℝ) 1, son18_f0 x = 1 / 2
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (zero_le_one' ℝ)]
    exact son18_f0_integral
  rw [this]
  norm_num

lemma son18_h_phi (φ : (ℝ →ₘ[μ] ℝ) →ₗ[ℝ] ℝ) (hφ : ∀ f (hf : f ∈ son18_F), φ f = son18_phi0 ⟨f, hf⟩) :
    φ son18_h = 1 := by
  have hmem := son18_mem _ ⟨3, son18_h_lux⟩
  rw [hφ _ hmem]
  have ht : Tendsto (fun n : ℕ => son18_a n son18_h) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => 1 + 1 / (n:ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [son18_a_h n hn]
    have : (n:ℝ) ≠ 0 := by positivity
    field_simp
  exact (ht.mono_left son18_U_le).limUnder_eq

lemma son18_abs_le_Psi (t : ℝ) : |t| ≤ Real.exp 1 + Ψ t := by
  unfold Ψ
  by_cases h : |t| ≤ Real.exp 1
  · have := le_max_left 0 (Real.log |t|)
    have h0 : 0 ≤ |t| * max 0 (Real.log |t|) := mul_nonneg (abs_nonneg _) this
    linarith
  · push_neg at h
    have hp : 0 < |t| := lt_trans (Real.exp_pos 1) h
    have : 1 ≤ Real.log |t| := by
      rw [Real.le_log_iff_exp_le hp]; exact h.le
    have h2 : 1 ≤ max 0 (Real.log |t|) := le_trans this (le_max_right _ _)
    have : |t| * 1 ≤ |t| * max 0 (Real.log |t|) := mul_le_mul_of_nonneg_left h2 hp.le
    have := (Real.exp_pos 1).le
    linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_477970.main) := by
  intro H
  haveI : IsFiniteMeasure μ := ⟨by rw [son18_mu_univ]; simp⟩
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend son18_phi0
  have hφ' : ∀ f (hf : f ∈ son18_F), φ f = son18_phi0 ⟨f, hf⟩ := by
    intro f hf
    have := LinearMap.congr_fun hφ ⟨f, hf⟩
    simpa using this
  obtain ⟨g, hg, hrep⟩ := H φ ⟨2, son18_bound φ hφ'⟩
  have hgm : AEStronglyMeasurable (g : ℝ → ℝ) μ := g.aestronglyMeasurable
  have hgint : Integrable (g : ℝ → ℝ) μ := by
    refine ⟨hgm, ?_⟩
    unfold HasFiniteIntegral
    have hΨm : Measurable Ψ := by
      unfold Ψ
      exact (continuous_abs.measurable).mul ((measurable_const.max (Real.measurable_log.comp continuous_abs.measurable)))
    have hmeasΨ : AEMeasurable (fun x => ENNReal.ofReal (Ψ ((g : ℝ → ℝ) x))) μ :=
      (ENNReal.measurable_ofReal.comp hΨm).comp_aemeasurable hgm.aemeasurable
    have hle : ∀ x, ‖(g : ℝ → ℝ) x‖ₑ ≤ ENNReal.ofReal (Real.exp 1) + ENNReal.ofReal (Ψ ((g : ℝ → ℝ) x)) := by
      intro x
      rw [← ENNReal.ofReal_add (Real.exp_pos 1).le]
      · rw [Real.enorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (son18_abs_le_Psi _)
      · unfold Ψ
        exact mul_nonneg (abs_nonneg _) (le_max_left _ _)
    calc ∫⁻ x, ‖(g : ℝ → ℝ) x‖ₑ ∂μ
        ≤ ∫⁻ x, (ENNReal.ofReal (Real.exp 1) + ENNReal.ofReal (Ψ ((g : ℝ → ℝ) x))) ∂μ := lintegral_mono hle
      _ = ENNReal.ofReal (Real.exp 1) * μ univ + ∫⁻ x, ENNReal.ofReal (Ψ ((g : ℝ → ℝ) x)) ∂μ := by
          rw [lintegral_add_right' _ hmeasΨ, lintegral_const]
      _ < ⊤ := by
          rw [son18_mu_univ]
          exact ENNReal.add_lt_top.mpr ⟨by simp, hg⟩
  have hzero : ∀ A : Set ℝ, MeasurableSet A → ∫ x in A, (g : ℝ → ℝ) x ∂μ = 0 := by
    intro A hA
    have h1 := hrep (son18_ind A hA) ⟨2, son18_ind_lux A hA⟩
    rw [son18_phi_ind φ hφ' A hA] at h1
    have h2 : ∫ x, ((son18_ind A hA : ℝ →ₘ[μ] ℝ) : ℝ → ℝ) x * (g : ℝ → ℝ) x ∂μ
        = ∫ x, A.indicator (fun x => (g : ℝ → ℝ) x) x ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [son18_ind_coe A hA] with x hx
      rw [hx]
      by_cases hxA : x ∈ A <;> simp [hxA]
    rw [h2, integral_indicator hA] at h1
    exact h1.symm
  have hg0 : (g : ℝ → ℝ) =ᵐ[μ] 0 :=
    ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite
      (fun s _ _ => hgint.integrableOn) (fun s hs _ => hzero s hs)
  have h3 := hrep son18_h ⟨3, son18_h_lux⟩
  rw [son18_h_phi φ hφ'] at h3
  have h4 : ∫ x, (son18_h : ℝ → ℝ) x * (g : ℝ → ℝ) x ∂μ = 0 := by
    have : (fun x => (son18_h : ℝ → ℝ) x * (g : ℝ → ℝ) x) =ᵐ[μ] fun _ => (0:ℝ) := by
      filter_upwards [hg0] with x hx
      simp [hx]
    rw [integral_congr_ae this]; simp
  rw [h4] at h3
  exact one_ne_zero h3
