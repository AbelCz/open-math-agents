import OMAStatements.S_mo_289869
import Mathlib

open MeasureTheory

theorem OMA.exists_basis_in {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [TopologicalSpace.SeparableSpace E] (V : Submodule ℝ E)
    (hV : Dense (V : Set E)) (hne : V ≠ ⊤) :
    ∃ b : HilbertBasis ℕ ℝ E, ∀ n, b n ∈ V := by
  have : SecondCountableTopology E := UniformSpace.secondCountable_of_separable E
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq V
  have hv : DenseRange (fun n => (u n : E)) := hV.denseRange_val.comp hu continuous_subtype_val
  set v : ℕ → E := fun n => (u n : E) with hvdef
  set w := InnerProductSpace.gramSchmidtNormed ℝ v with hw
  have hvV : Submodule.span ℝ (Set.range v) ≤ V := by
    rw [Submodule.span_le]; rintro _ ⟨n, rfl⟩; exact (u n).2
  have hspan : Submodule.span ℝ (Set.range w) = Submodule.span ℝ (Set.range v) := by
    rw [hw, InnerProductSpace.span_gramSchmidtNormed_range, InnerProductSpace.span_gramSchmidt]
  have horth := InnerProductSpace.gramSchmidtNormed_orthonormal' (𝕜 := ℝ) v
  have hle : Submodule.span ℝ (Set.range w) ≤
      Submodule.span ℝ (Set.range fun i : {i | w i ≠ 0} => w i) := by
    rw [Submodule.span_le]; rintro _ ⟨n, rfl⟩
    by_cases h : w n = 0
    · rw [h]; exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨⟨n, h⟩, rfl⟩
  have hle' : Submodule.span ℝ (Set.range fun i : {i | w i ≠ 0} => w i) ≤
      Submodule.span ℝ (Set.range w) := by
    rw [Submodule.span_le]; rintro _ ⟨n, rfl⟩
    exact Submodule.subset_span ⟨n, rfl⟩
  have hdense : Dense (Submodule.span ℝ (Set.range fun i : {i | w i ≠ 0} => w i) : Set E) := by
    refine Dense.mono ?_ hv
    intro x hx
    exact hle (hspan ▸ Submodule.subset_span hx)
  have hinf : Infinite {i | w i ≠ 0} := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range fun i : {i | w i ≠ 0} => w i)) :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
    have hcl := Submodule.closed_of_finiteDimensional
      (Submodule.span ℝ (Set.range fun i : {i | w i ≠ 0} => w i))
    have htop : (Submodule.span ℝ (Set.range fun i : {i | w i ≠ 0} => w i) : Set E) = Set.univ := by
      rw [← hcl.closure_eq]; exact hdense.closure_eq
    apply hne
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ (Submodule.span ℝ (Set.range fun i : {i | w i ≠ 0} => w i) : Set E) := by
      rw [htop]; trivial
    exact hvV (hspan ▸ hle' hx)
  have : Encodable {i | w i ≠ 0} := Encodable.ofCountable _
  have := Denumerable.ofEncodableOfInfinite {i | w i ≠ 0}
  let e : {i | w i ≠ 0} ≃ ℕ := Denumerable.eqv _
  have horth2 : Orthonormal ℝ (fun n : ℕ => w (e.symm n)) := horth.comp _ e.symm.injective
  have hrange : Set.range (fun n : ℕ => w (e.symm n)) = Set.range fun i : {i | w i ≠ 0} => w i :=
    e.symm.surjective.range_comp (fun i : {i | w i ≠ 0} => w i)
  have hd2 : ⊤ ≤ (Submodule.span ℝ (Set.range (fun n : ℕ => w (e.symm n)))).topologicalClosure := by
    rw [hrange, top_le_iff, ← Submodule.dense_iff_topologicalClosure_eq_top]
    exact hdense
  refine ⟨HilbertBasis.mk horth2 hd2, fun n => ?_⟩
  rw [HilbertBasis.coe_mk]
  have : w (e.symm n) ∈ Submodule.span ℝ (Set.range w) := Submodule.subset_span ⟨_, rfl⟩
  exact hvV (hspan ▸ this)

namespace OMA

def V : Submodule ℝ (Lp ℝ 2 (volume : Measure ℝ)) where
  carrier := {f | Integrable f volume ∧ ∫ x, f x = 0}
  add_mem' := by
    rintro a b ⟨ha, ha0⟩ ⟨hb, hb0⟩
    refine ⟨(ha.add hb).congr (Lp.coeFn_add a b).symm, ?_⟩
    rw [integral_congr_ae (Lp.coeFn_add a b)]
    simp only [Pi.add_apply]
    rw [integral_add ha hb, ha0, hb0, add_zero]
  zero_mem' := by
    refine ⟨(integrable_zero ℝ ℝ volume).congr (Lp.coeFn_zero ℝ 2 volume).symm, ?_⟩
    rw [integral_congr_ae (Lp.coeFn_zero ℝ 2 volume)]
    simp
  smul_mem' := by
    rintro c a ⟨ha, ha0⟩
    refine ⟨(ha.smul c).congr (Lp.coeFn_smul c a).symm, ?_⟩
    rw [integral_congr_ae (Lp.coeFn_smul c a)]
    simp only [Pi.smul_apply]
    rw [integral_smul, ha0, smul_zero]

theorem sub_smul_mem (a φ : Lp ℝ 2 (volume : Measure ℝ)) (ha : Integrable a volume)
    (hφ : Integrable φ volume) (hφ1 : ∫ x, φ x = 1) : a - (∫ x, a x) • φ ∈ V := by
  have h1 : ((a - (∫ x, a x) • φ : Lp ℝ 2 (volume : Measure ℝ)) : ℝ → ℝ) =ᵐ[volume]
      fun x => a x - (∫ x, a x) * φ x := by
    filter_upwards [Lp.coeFn_sub a ((∫ x, a x) • φ), Lp.coeFn_smul (∫ x, a x) φ] with x h1 h2
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul]
  refine ⟨(ha.sub (hφ.const_mul _)).congr h1.symm, ?_⟩
  rw [integral_congr_ae h1, integral_sub ha (hφ.const_mul _), integral_const_mul, hφ1, mul_one,
    sub_self]

theorem V_dense : Dense (V : Set (Lp ℝ 2 (volume : Measure ℝ))) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff]
  intro f _
  have : Fact ((1 : ENNReal) ≤ 2) := ⟨by norm_num⟩
  refine Lp.induction (p := 2) (by norm_num) (fun f => f ∈ V.topologicalClosure) ?_ ?_ ?_ f
  · intro c s hs hμs
    rw [Lp.simpleFunc.coe_indicatorConst]
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
    intro ε hε
    set a := indicatorConstLp 2 hs hμs.ne c with ha
    set t := ∫ x, a x with ht
    set R : ℝ := |t| / ε + 1 with hR
    have hR1 : 1 ≤ R := by rw [hR]; have := div_nonneg (abs_nonneg t) hε.le; linarith
    have hR0 : 0 < R := by linarith
    have hfin : volume (Set.Icc (0 : ℝ) (R ^ 2)) ≠ ⊤ := by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
    set φ := indicatorConstLp 2 (measurableSet_Icc (a := (0 : ℝ)) (b := R ^ 2)) hfin (1 / R ^ 2)
      with hφ
    have hvol : volume.real (Set.Icc (0 : ℝ) (R ^ 2)) = R ^ 2 := by
      rw [Real.volume_real_Icc_of_le (by positivity)]; ring
    have hφ1 : ∫ x, φ x = 1 := by
      rw [hφ, integral_indicatorConstLp, hvol, smul_eq_mul]; field_simp
    have hnorm : ‖φ‖ = 1 / R := by
      rw [hφ, norm_indicatorConstLp (by norm_num) (by norm_num), hvol]
      have : (1 / (2 : ENNReal).toReal) = (1 / 2 : ℝ) := by norm_num
      rw [this, ← Real.sqrt_eq_rpow, Real.sqrt_sq hR0.le, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      field_simp
    refine ⟨a - t • φ, sub_smul_mem a φ (integrable_indicatorConstLp hs hμs.ne c)
      (integrable_indicatorConstLp _ _ _) hφ1, ?_⟩
    rw [dist_eq_norm, sub_sub_cancel, norm_smul, hnorm, Real.norm_eq_abs]
    rw [mul_one_div, div_lt_iff₀ hR0, hR]
    have := div_nonneg (abs_nonneg t) hε.le
    have h2 : ε * (|t| / ε) = |t| := by field_simp
    nlinarith
  · intro f g hf hg _ h1 h2
    exact Submodule.add_mem _ h1 h2
  · exact V.isClosed_topologicalClosure

theorem V_ne_top : V ≠ ⊤ := by
  intro h
  have hfin : volume (Set.Icc (0 : ℝ) 1) ≠ ⊤ := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  have hm : indicatorConstLp 2 (measurableSet_Icc (a := (0 : ℝ)) (b := 1)) hfin (1 : ℝ) ∈ V := by
    rw [h]; trivial
  have := hm.2
  rw [integral_indicatorConstLp, Real.volume_real_Icc_of_le (by norm_num)] at this
  norm_num at this

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_289869.main := by
  intro H
  have : Fact ((1 : ENNReal) ≤ 2) := ⟨by norm_num⟩
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨b, hb⟩ := OMA.exists_basis_in OMA.V OMA.V_dense OMA.V_ne_top
  have hmem : ∀ n, MemLp (b n) 1 volume := fun n => memLp_one_iff_integrable.mpr (hb n).1
  have hfin : volume (Set.Icc (0 : ℝ) 1) ≠ ⊤ := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  obtain ⟨c, hc, -⟩ := H 1 ENNReal.one_ne_top b hmem
    (indicatorConstLp 1 (measurableSet_Icc (a := (0 : ℝ)) (b := 1)) hfin (1 : ℝ))
  have hI : ∀ N, ∫ x, (∑ n ∈ Finset.range N, c n • (hmem n).toLp (b n) : Lp ℝ 1 volume) x = 0 := by
    intro N
    induction N with
    | zero =>
      rw [Finset.range_zero, Finset.sum_empty, integral_congr_ae (Lp.coeFn_zero ℝ 1 volume)]
      simp
    | succ N ih =>
      rw [Finset.sum_range_succ, integral_congr_ae (Lp.coeFn_add _ _)]
      simp only [Pi.add_apply]
      rw [integral_add (L1.integrable_coeFn _) (L1.integrable_coeFn _), ih, zero_add,
        integral_congr_ae (Lp.coeFn_smul _ _)]
      simp only [Pi.smul_apply]
      rw [integral_smul, integral_congr_ae (MemLp.coeFn_toLp (hmem N)), (hb N).2, smul_zero]
  have h1 := (continuous_integral.tendsto _).comp hc
  have h2 : (fun N => ∫ x, (∑ n ∈ Finset.range N, c n • (hmem n).toLp (b n) : Lp ℝ 1 volume) x)
      = fun _ => (0 : ℝ) := funext hI
  simp only [Function.comp_def] at h1
  rw [h2] at h1
  have h3 := tendsto_nhds_unique h1 tendsto_const_nhds
  rw [integral_indicatorConstLp, Real.volume_real_Icc_of_le (by norm_num)] at h3
  norm_num at h3
