import OMAStatements.S_mo_28079

-- Problem: Points on binary hemispheres of the n-sphere
-- Upstream: formal-conjectures statements/mo-28079.lean:0 (declaration OMA.S_mo_28079.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)

open OMA.S_mo_28079 MeasureTheory

namespace SON6

open MeasureTheory Metric
open scoped Pointwise

abbrev E3 (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def σ (n : ℕ) : Measure (sphere (0 : E3 n) 1) := (volume : Measure (E3 n)).toSphere

instance σ_fin (n : ℕ) : IsFiniteMeasure (σ n) :=
  inferInstanceAs (IsFiniteMeasure (volume : Measure (E3 n)).toSphere)

instance σ_open (n : ℕ) : (σ n).IsOpenPosMeasure :=
  inferInstanceAs ((volume : Measure (E3 n)).toSphere.IsOpenPosMeasure)

noncomputable def vec {n : ℕ} (s : Fin n → Bool) : E3 n :=
  WithLp.toLp 2 (fun k => if s k then (1:ℝ) else -1)

lemma g_eq {n : ℕ} (s : Fin n → Bool) (x : E3 n) :
    ∑ k : Fin n, x k * (if s k then (1 : ℝ) else -1) = inner ℝ x (vec s) := by
  simp [vec, PiLp.inner_apply, mul_comm]

lemma vec_ne_zero {n : ℕ} [NeZero n] (s : Fin n → Bool) : vec s ≠ 0 := by
  intro h
  have := congrArg (fun v : E3 n => v 0) h
  simp [vec] at this
  split_ifs at this <;> simp at this

def H {n : ℕ} (s : Fin n → Bool) : Set (sphere (0 : E3 n) 1) :=
  {x | 0 ≤ inner ℝ (x : E3 n) (vec s)}

lemma measurableSet_H {n : ℕ} (s : Fin n → Bool) : MeasurableSet (H s) := by
  apply IsClosed.measurableSet
  exact isClosed_le continuous_const (continuous_subtype_val.inner continuous_const)

lemma σ_null {n : ℕ} [NeZero n] (v : E3 n) (hv : v ≠ 0) :
    σ n {x | inner ℝ (x : E3 n) v = 0} = 0 := by
  have hm : MeasurableSet {x : sphere (0 : E3 n) 1 | inner ℝ (x : E3 n) v = 0} :=
    (isClosed_eq (continuous_subtype_val.inner continuous_const) continuous_const).measurableSet
  rw [σ, Measure.toSphere_apply' volume hm]
  have hK : (ℝ ∙ v)ᗮ ≠ ⊤ := by
    intro h
    rw [Submodule.orthogonal_eq_top_iff, Submodule.span_singleton_eq_bot] at h
    exact hv h
  have : volume (((Set.Ioo (0:ℝ) 1) • (Subtype.val '' {x : sphere (0 : E3 n) 1 | inner ℝ (x : E3 n) v = 0})) : Set (E3 n)) = 0 := by
    refine measure_mono_null ?_ (Measure.addHaar_submodule volume _ hK)
    intro y hy
    obtain ⟨t, ht, z, hz, rfl⟩ := Set.mem_smul.1 hy
    obtain ⟨x, hx, rfl⟩ := hz
    have hx' : inner ℝ (x : E3 n) v = 0 := hx
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
    simp [inner_smul_left, hx']
  rw [this, mul_zero]

def negS {n : ℕ} (x : sphere (0 : E3 n) 1) : sphere (0 : E3 n) 1 := ⟨-(x : E3 n), by simp⟩

lemma negS_negS {n : ℕ} (x : sphere (0 : E3 n) 1) : negS (negS x) = x := Subtype.ext (neg_neg _)

lemma σ_neg {n : ℕ} (A : Set (sphere (0 : E3 n) 1)) (hA : MeasurableSet A) :
    σ n (negS ⁻¹' A) = σ n A := by
  have hm : MeasurableSet (negS ⁻¹' A) := by
    have : Continuous (negS : sphere (0 : E3 n) 1 → sphere (0 : E3 n) 1) :=
      Continuous.subtype_mk (continuous_neg.comp continuous_subtype_val) _
    exact this.measurable hA
  rw [σ, Measure.toSphere_apply' volume hm, Measure.toSphere_apply' volume hA]
  congr 1
  have : (Set.Ioo (0:ℝ) 1) • (Subtype.val '' (negS ⁻¹' A)) = -((Set.Ioo (0:ℝ) 1) • (Subtype.val '' A)) := by
    ext y
    simp only [Set.mem_smul, Set.mem_image, Set.mem_neg, Set.mem_preimage, smul_eq_mul]
    constructor
    · rintro ⟨t, ht, z, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨t, ht, -(x : E3 n), ⟨negS x, hx, rfl⟩, by simp⟩
    · rintro ⟨t, ht, z, ⟨x, hx, rfl⟩, h⟩
      refine ⟨t, ht, -(x : E3 n), ⟨negS x, ?_, rfl⟩, ?_⟩
      · rw [negS_negS]; exact hx
      · rw [smul_neg, h]; simp
  rw [this, Measure.measure_neg]

def ns {n : ℕ} (s : Fin n → Bool) : Fin n → Bool := fun k => !s k

lemma vec_ns {n : ℕ} (s : Fin n → Bool) : vec (ns s) = -vec s := by
  ext k
  simp only [vec, ns, PiLp.neg_apply]
  by_cases h : s k = true <;> simp [h]

lemma H_ns {n : ℕ} (s : Fin n → Bool) : H (ns s) = negS ⁻¹' H s := by
  ext x
  simp [H, vec_ns, negS, inner_neg_left, inner_neg_right]

lemma σ_H_half {n : ℕ} [NeZero n] (s : Fin n → Bool) : 2 * σ n (H s) = σ n Set.univ := by
  have h1 : σ n (H (ns s)) = σ n (H s) := by
    rw [H_ns, σ_neg _ (measurableSet_H s)]
  have h2 : H s ∪ H (ns s) = Set.univ := by
    ext x
    simp only [Set.mem_union, H, Set.mem_setOf_eq, vec_ns, inner_neg_right, Set.mem_univ, iff_true]
    rcases le_total 0 (inner ℝ (x : E3 n) (vec s)) with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have h3 : σ n (H s ∩ H (ns s)) = 0 := by
    refine measure_mono_null ?_ (σ_null (vec s) (vec_ne_zero s))
    intro x hx
    simp only [H, Set.mem_inter_iff, Set.mem_setOf_eq, vec_ns, inner_neg_right] at hx
    simp only [Set.mem_setOf_eq]
    linarith [hx.1, hx.2]
  have := measure_union_add_inter (μ := σ n) (H s) (measurableSet_H (ns s))
  rw [h2, h3, h1, add_zero] at this
  rw [this, two_mul]

lemma inner_vec_self (s : Fin 3 → Bool) : inner ℝ (vec s) (vec s) = 3 := by
  simp only [vec, PiLp.inner_apply, Fin.sum_univ_three]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> simp <;> norm_num

lemma inner_vec_le (s s' : Fin 3 → Bool) (h : s ≠ s') : inner ℝ (vec s') (vec s) ≤ 1 := by
  have key : ∀ a0 a1 a2 b0 b1 b2 : Bool, ¬ (a0 = b0 ∧ a1 = b1 ∧ a2 = b2) →
      (if b0 then (1:ℝ) else -1) * (if a0 then 1 else -1) + (if b1 then (1:ℝ) else -1) * (if a1 then 1 else -1)
        + (if b2 then (1:ℝ) else -1) * (if a2 then 1 else -1) ≤ 1 := by
    intro a0 a1 a2 b0 b1 b2
    cases a0 <;> cases a1 <;> cases a2 <;> cases b0 <;> cases b1 <;> cases b2 <;> simp <;> norm_num
  simp only [vec, PiLp.inner_apply, Fin.sum_univ_three]
  have h' : ¬ (s 0 = s' 0 ∧ s 1 = s' 1 ∧ s 2 = s' 2) := by
    rintro ⟨h0, h1, h2⟩
    apply h
    funext k
    fin_cases k <;> simp [h0, h1, h2]
  have := key (s 0) (s 1) (s 2) (s' 0) (s' 1) (s' 2) h'
  simpa [mul_comm] using this

lemma σ_inter_lt (s s' : Fin 3 → Bool) (h : s ≠ s') : σ 3 (H s ∩ H s') < σ 3 (H s) := by
  set O : Set (sphere (0 : E3 3) 1) := {x | 0 < inner ℝ (x : E3 3) (vec s) ∧ inner ℝ (x : E3 3) (vec s') < 0} with hO
  have hOo : IsOpen O := by
    have c1 : Continuous (fun x : sphere (0 : E3 3) 1 => inner ℝ (x : E3 3) (vec s)) :=
      continuous_subtype_val.inner continuous_const
    have c2 : Continuous (fun x : sphere (0 : E3 3) 1 => inner ℝ (x : E3 3) (vec s')) :=
      continuous_subtype_val.inner continuous_const
    exact (isOpen_lt continuous_const c1).inter (isOpen_lt c2 continuous_const)
  have hc := inner_vec_le s s' h
  have hss := inner_vec_self s
  have hss' := inner_vec_self s'
  set w : E3 3 := (2:ℝ) • vec s - vec s' with hw
  have hcomm : inner ℝ (vec s) (vec s') = inner ℝ (vec s') (vec s) := real_inner_comm _ _
  have hw1 : inner ℝ w (vec s) > 0 := by
    rw [hw, inner_sub_left, inner_smul_left, hss]
    simp only [conj_trivial]; linarith
  have hw2 : inner ℝ w (vec s') < 0 := by
    rw [hw, inner_sub_left, inner_smul_left, hss']
    simp only [conj_trivial]; linarith
  have hw0 : w ≠ 0 := by
    intro h0; rw [h0] at hw1; simp at hw1
  have hnorm : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw0
  have hx : ‖(‖w‖⁻¹ : ℝ) • w‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm]
  let x : sphere (0 : E3 3) 1 := ⟨(‖w‖⁻¹ : ℝ) • w, by simpa using hx⟩
  have hxO : x ∈ O := by
    refine ⟨?_, ?_⟩
    · show 0 < inner ℝ ((‖w‖⁻¹ : ℝ) • w) (vec s)
      rw [inner_smul_left]; simp only [conj_trivial]
      exact mul_pos (inv_pos.2 (norm_pos_iff.2 hw0)) hw1
    · show inner ℝ ((‖w‖⁻¹ : ℝ) • w) (vec s') < 0
      rw [inner_smul_left]; simp only [conj_trivial]
      exact mul_neg_of_pos_of_neg (inv_pos.2 (norm_pos_iff.2 hw0)) hw2
  have hOpos : 0 < σ 3 O := hOo.measure_pos (σ 3) ⟨x, hxO⟩
  have hsub : O ⊆ H s \ H s' := by
    intro y hy
    refine ⟨le_of_lt hy.1, ?_⟩
    intro h2
    exact absurd hy.2 (not_lt.2 h2)
  have hsplit := measure_inter_add_sdiff (μ := σ 3) (H s) (measurableSet_H s')
  have hlt : σ 3 (H s ∩ H s') < σ 3 (H s ∩ H s') + σ 3 (H s \ H s') := by
    apply ENNReal.lt_add_right (measure_ne_top _ _)
    exact (lt_of_lt_of_le hOpos (measure_mono hsub)).ne'
  rw [hsplit] at hlt
  exact hlt

end SON6
namespace SON7

open MeasureTheory

lemma pw (m : ℕ) : (m : ℝ) - ((m : ℝ) ^ 2 - m) / 2 ≤ if m = 0 then 0 else 1 := by
  rcases m with _ | _ | m
  · simp
  · norm_num
  · have : (m : ℝ) ≥ 0 := Nat.cast_nonneg m
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false]
    nlinarith

lemma bonferroni {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] [Fintype ι]
    [DecidableEq ι] (E : ι → Set Ω) (hE : ∀ i, MeasurableSet (E i)) :
    ∑ i, μ.real (E i) - (1 / 2) * ∑ i, ∑ j, (if i = j then 0 else μ.real (E i ∩ E j))
      ≤ μ.real (⋃ i, E i) := by
  classical
  let ind : Set Ω → Ω → ℝ := fun A => A.indicator (fun _ => (1:ℝ))
  have hI : ∀ A : Set Ω, MeasurableSet A → Integrable (ind A) μ :=
    fun A hA => (integrable_const (1:ℝ)).indicator hA
  have hR : ∀ A : Set Ω, MeasurableSet A → μ.real A = ∫ x, ind A x ∂μ :=
    fun A hA => (integral_indicator_one hA).symm
  have hU : MeasurableSet (⋃ i, E i) := MeasurableSet.iUnion hE
  have hIJ : ∀ i j, Integrable (fun x => if i = j then (0:ℝ) else ind (E i ∩ E j) x) μ := by
    intro i j
    by_cases h : i = j
    · simp only [h, if_true]; exact integrable_zero _ _ _
    · simp only [h, if_false]; exact hI _ ((hE i).inter (hE j))
  have hRJ : ∀ i j, (if i = j then 0 else μ.real (E i ∩ E j)) = ∫ x, (if i = j then (0:ℝ) else ind (E i ∩ E j) x) ∂μ := by
    intro i j
    by_cases h : i = j
    · simp [h]
    · simp only [h, if_false]; exact hR _ ((hE i).inter (hE j))
  have e1 : ∑ i, μ.real (E i) = ∫ x, ∑ i, ind (E i) x ∂μ := by
    rw [integral_finsetSum _ (fun i _ => hI _ (hE i))]
    exact Finset.sum_congr rfl (fun i _ => hR _ (hE i))
  have e2 : ∑ i, ∑ j, (if i = j then 0 else μ.real (E i ∩ E j)) =
      ∫ x, ∑ i, ∑ j, (if i = j then (0:ℝ) else ind (E i ∩ E j) x) ∂μ := by
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hIJ i j))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [integral_finsetSum _ (fun j _ => hIJ i j)]
    exact Finset.sum_congr rfl (fun j _ => hRJ i j)
  have hi1 : Integrable (fun x => ∑ i, ind (E i) x) μ := integrable_finsetSum _ (fun i _ => hI _ (hE i))
  have hi2 : Integrable (fun x => ∑ i, ∑ j, (if i = j then (0:ℝ) else ind (E i ∩ E j) x)) μ :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hIJ i j))
  rw [e1, e2, hR _ hU, ← integral_const_mul, ← integral_sub hi1 (hi2.const_mul _)]
  apply integral_mono (hi1.sub (hi2.const_mul _)) (hI _ hU)
  intro x
  have hc : ∀ A : Set Ω, ind A x = if x ∈ A then 1 else 0 := by
    intro A; simp [ind, Set.indicator]
  have hcc : ∀ i j, ind (E i ∩ E j) x = ind (E i) x * ind (E j) x := by
    intro i j
    simp only [hc, Set.mem_inter_iff]
    by_cases h1 : x ∈ E i <;> by_cases h2 : x ∈ E j <;> simp [h1, h2]
  set k := (Finset.univ.filter (fun i => x ∈ E i)).card with hk
  have hm : ∑ i, ind (E i) x = (k : ℝ) := by
    simp only [hc]
    rw [Finset.sum_boole]
  have hsq : ∑ i, ind (E i) x * ind (E i) x = (k : ℝ) := by
    rw [← hm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hc]; split_ifs <;> simp
  have hpair : ∑ i, ∑ j, (if i = j then (0:ℝ) else ind (E i ∩ E j) x) = (k : ℝ) ^ 2 - k := by
    have : ∀ i j, (if i = j then (0:ℝ) else ind (E i ∩ E j) x) =
        ind (E i) x * ind (E j) x - (if i = j then ind (E i) x * ind (E i) x else 0) := by
      intro i j
      by_cases h : i = j
      · subst h; simp
      · simp [h, hcc]
    simp only [this, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul_sum, hm]
    simp [Finset.sum_ite_eq, hsq, sq]
  show ∑ i, ind (E i) x - 1 / 2 * ∑ i, ∑ j, (if i = j then (0:ℝ) else ind (E i ∩ E j) x) ≤ ind (⋃ i, E i) x
  rw [hm, hpair, hc]
  have := pw k
  have hk0 : (k = 0) ↔ ¬ (x ∈ ⋃ i, E i) := by
    rw [hk, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    simp [Set.mem_iUnion]
  by_cases hx : x ∈ ⋃ i, E i
  · have : k ≠ 0 := fun h => (hk0.1 h) hx
    simp only [hx, if_true, this, if_false] at *
    linarith
  · have h0 : k = 0 := hk0.2 hx
    simp [hx, h0]

end SON7
namespace SON8

open MeasureTheory SON6 SON7 Metric
open scoped Pointwise

abbrev S3 := sphere (0 : E3 3) 1

noncomputable def Tt : ℝ := (σ 3 Set.univ).toReal

lemma Tt_pos : 0 < Tt := by
  have : 0 < σ 3 Set.univ := by
    rw [Measure.measure_univ_pos]
    exact (Measure.toSphere_ne_zero _)
  exact ENNReal.toReal_pos this.ne' (measure_ne_top _ _)

lemma real_H (s : Fin 3 → Bool) : (σ 3 (H s)).toReal = Tt / 2 := by
  have := σ_H_half (n := 3) s
  have h2 : (2 : ENNReal) * σ 3 (H s) = σ 3 Set.univ := this
  have := congrArg ENNReal.toReal h2
  rw [ENNReal.toReal_mul] at this
  simp at this
  unfold Tt; linarith

lemma real_inter_lt (s s' : Fin 3 → Bool) (h : s ≠ s') : (σ 3 (H s ∩ H s')).toReal < Tt / 2 := by
  rw [← real_H s]
  exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).2 (σ_inter_lt s s' h)

lemma exists_alpha : ∃ α : ℝ, 0 ≤ α ∧ α < 1 / 2 ∧
    ∀ s s' : Fin 3 → Bool, s ≠ s' → (σ 3 (H s ∩ H s')).toReal ≤ α * Tt := by
  classical
  let F : Finset ((Fin 3 → Bool) × (Fin 3 → Bool)) := Finset.univ.filter (fun q => q.1 ≠ q.2)
  have hne : F.Nonempty := by
    refine ⟨(fun _ => true, fun _ => false), ?_⟩
    simp [F, funext_iff]
  obtain ⟨q0, hq0, hmax⟩ := Finset.exists_max_image F (fun q => (σ 3 (H q.1 ∩ H q.2)).toReal) hne
  have hq0' : q0.1 ≠ q0.2 := by simpa [F] using hq0
  have hT := Tt_pos
  refine ⟨(σ 3 (H q0.1 ∩ H q0.2)).toReal / Tt, ?_, ?_, ?_⟩
  · exact div_nonneg ENNReal.toReal_nonneg hT.le
  · rw [div_lt_iff₀ hT]
    have := real_inter_lt _ _ hq0'
    linarith
  · intro s s' h
    have := hmax (s, s') (by simp [F, h])
    rw [div_mul_cancel₀ _ hT.ne']
    exact this

lemma real_pi (p : ℕ) (A : Set S3) :
    (Measure.pi (fun _ : Fin p => σ 3)).real (Set.univ.pi (fun _ => A)) = ((σ 3 A).toReal) ^ p := by
  rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  simp

lemma sphere_lower (p α : ℝ) : True := trivial

theorem lower (p : ℕ) (α : ℝ) (hα : 0 ≤ α)
    (hb : ∀ s s' : Fin 3 → Bool, s ≠ s' → (σ 3 (H s ∩ H s')).toReal ≤ α * Tt) :
    8 * (Tt / 2) ^ p - 28 * (α * Tt) ^ p ≤
      (Measure.pi (fun _ : Fin p => σ 3)).real (⋃ s : Fin 3 → Bool, Set.univ.pi (fun _ : Fin p => H s)) := by
  classical
  set μ := Measure.pi (fun _ : Fin p => σ 3) with hμ
  have hmeas : ∀ s : Fin 3 → Bool, MeasurableSet (Set.univ.pi (fun _ : Fin p => H s)) :=
    fun s => MeasurableSet.univ_pi (fun _ => measurableSet_H s)
  have hB := bonferroni μ (fun s : Fin 3 → Bool => Set.univ.pi (fun _ : Fin p => H s)) hmeas
  have e1 : ∑ s : Fin 3 → Bool, μ.real (Set.univ.pi (fun _ : Fin p => H s)) = 8 * (Tt / 2) ^ p := by
    simp only [hμ, real_pi, real_H]
    simp
  have e2 : ∑ s : Fin 3 → Bool, ∑ s' : Fin 3 → Bool,
      (if s = s' then 0 else μ.real (Set.univ.pi (fun _ : Fin p => H s) ∩ Set.univ.pi (fun _ : Fin p => H s')))
        ≤ 56 * (α * Tt) ^ p := by
    have : ∀ s s' : Fin 3 → Bool,
        (if s = s' then 0 else μ.real (Set.univ.pi (fun _ : Fin p => H s) ∩ Set.univ.pi (fun _ : Fin p => H s')))
          ≤ if s = s' then 0 else (α * Tt) ^ p := by
      intro s s'
      by_cases h : s = s'
      · simp [h]
      · simp only [h, if_false]
        rw [← Set.pi_inter_distrib]
        simp only [hμ, real_pi]
        exact pow_le_pow_left₀ ENNReal.toReal_nonneg (hb s s' h) p
    calc _ ≤ ∑ s : Fin 3 → Bool, ∑ s' : Fin 3 → Bool, (if s = s' then (0:ℝ) else (α * Tt) ^ p) :=
          Finset.sum_le_sum (fun s _ => Finset.sum_le_sum (fun s' _ => this s s'))
      _ = 56 * (α * Tt) ^ p := by
          have h8 : Fintype.card (Fin 3 → Bool) = 8 := by simp
          have : ∀ s s' : Fin 3 → Bool, (if s = s' then (0:ℝ) else (α * Tt) ^ p)
              = (α * Tt) ^ p - (if s = s' then (α * Tt) ^ p else 0) := by
            intro s s'; split_ifs <;> simp
          simp only [this, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_ite_eq, Finset.mem_univ,
            if_true, Finset.card_univ, h8, nsmul_eq_mul]
          norm_num
          ring
  linarith

end SON8
namespace SON9

open OMA.S_mo_28079

lemma card_Ak (p : ℕ) (hp : 1 ≤ p) (k : Fin 3) :
    Fintype.card {f : Fin p → Fin 3 → Bool // ∀ i j, f i k = f j k} ≤ 2 * 4 ^ p := by
  classical
  let i0 : Fin p := ⟨0, hp⟩
  let φ : {f : Fin p → Fin 3 → Bool // ∀ i j, f i k = f j k} →
      Bool × (Fin p → {j : Fin 3 // j ≠ k} → Bool) :=
    fun f => (f.1 i0 k, fun i j => f.1 i j.1)
  have hinj : Function.Injective φ := by
    intro f f' h
    simp only [φ, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    apply Subtype.ext
    funext i j
    by_cases hj : j = k
    · subst hj
      rw [f.2 i i0, f'.2 i i0, h1]
    · exact congrFun (congrFun h2 i) ⟨j, hj⟩
  have := Fintype.card_le_of_injective φ hinj
  refine this.trans (le_of_eq ?_)
  simp [Fintype.card_fun, Fintype.card_subtype_compl, pow_mul]

lemma string_bound (p : ℕ) (hp : 1 ≤ p) : stringProb 3 p ≤ 6 / 2 ^ p := by
  classical
  unfold stringProb
  have hc : Nat.card {f : Fin p → Fin 3 → Bool // ∃ k : Fin 3, ∀ i j, f i k = f j k} ≤ 6 * 4 ^ p := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    calc (Finset.univ.filter (fun f : Fin p → Fin 3 → Bool => ∃ k : Fin 3, ∀ i j, f i k = f j k)).card
        ≤ (Finset.univ.biUnion (fun k : Fin 3 =>
            Finset.univ.filter (fun f : Fin p → Fin 3 → Bool => ∀ i j, f i k = f j k))).card := by
          apply Finset.card_le_card
          intro f hf
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
          obtain ⟨k, hk⟩ := hf
          exact Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, by simpa using hk⟩
      _ ≤ ∑ k : Fin 3, (Finset.univ.filter (fun f : Fin p → Fin 3 → Bool => ∀ i j, f i k = f j k)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ k : Fin 3, 2 * 4 ^ p := by
          apply Finset.sum_le_sum
          intro k _
          have := card_Ak p hp k
          rw [Fintype.card_subtype] at this
          exact this
      _ = 6 * 4 ^ p := by simp; ring
  have h2 : (0:ℝ) < 2 ^ p := by positivity
  rw [div_le_div_iff₀ (by positivity) h2]
  have hc' : (Nat.card {f : Fin p → Fin 3 → Bool // ∃ k : Fin 3, ∀ i j, f i k = f j k} : ℝ) ≤ 6 * 4 ^ p := by
    exact_mod_cast hc
  have : (2:ℝ) ^ (3 * p) = 4 ^ p * 2 ^ p := by
    rw [pow_mul, show (2:ℝ) ^ 3 = 4 * 2 by norm_num, mul_pow]
  rw [this]
  nlinarith [pow_pos (show (0:ℝ) < 4 by norm_num) p]

end SON9
namespace SON10

open MeasureTheory SON6 SON7 SON8 SON9 Metric OMA.S_mo_28079

lemma sphere_eq (p : ℕ) :
    sphereProb 3 p = (Measure.pi (fun _ : Fin p => σ 3)).real
      (⋃ s : Fin 3 → Bool, Set.univ.pi (fun _ : Fin p => H s)) / Tt ^ p := by
  have hset : {x : Fin p → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | ∃ s : Fin 3 → Bool, ∀ j : Fin p,
        0 ≤ ∑ k : Fin 3, (x j : EuclideanSpace ℝ (Fin 3)) k * (if s k then (1 : ℝ) else -1)} =
      ⋃ s : Fin 3 → Bool, Set.univ.pi (fun _ : Fin p => H s) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_pi, Set.mem_univ, true_implies, H, g_eq]
  have huniv : (Measure.pi (fun _ : Fin p => σ 3)).real Set.univ = Tt ^ p := by
    have := real_pi p Set.univ
    rw [Set.pi_univ] at this
    simpa [Tt] using this
  unfold sphereProb
  simp only []
  rw [hset]
  have : ((Measure.pi (fun _ : Fin p => (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere)) Set.univ).toReal = Tt ^ p := huniv
  rw [this]
  rfl

theorem disproof_aux : ¬ ∀ n p : ℕ, 1 ≤ n → sphereProb n p = stringProb n p := by
  intro H
  obtain ⟨α, hα0, hα, hb⟩ := exists_alpha
  have hT := Tt_pos
  have h2α : 2 * α < 1 := by linarith
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < 1 / 14 by norm_num) h2α
  set p := max N 1 with hp
  have hp1 : 1 ≤ p := le_max_right _ _
  have hpN : (2 * α) ^ p ≤ (2 * α) ^ N :=
    pow_le_pow_of_le_one (by linarith) h2α.le (le_max_left _ _)
  have hlow := lower p α hα0 hb
  have hs := H 3 p (by norm_num)
  rw [sphere_eq] at hs
  have hstr := string_bound p hp1
  have hTp : 0 < Tt ^ p := pow_pos hT p
  have h1 : 8 * (Tt / 2) ^ p - 28 * (α * Tt) ^ p ≤ stringProb 3 p * Tt ^ p := by
    rw [← hs, div_mul_cancel₀ _ hTp.ne']
    exact hlow
  have h2 : stringProb 3 p * Tt ^ p ≤ 6 / 2 ^ p * Tt ^ p := mul_le_mul_of_nonneg_right hstr hTp.le
  have h3 : (8:ℝ) * (Tt / 2) ^ p = 8 / 2 ^ p * Tt ^ p := by
    rw [div_pow]; ring
  have h4 : (28:ℝ) * (α * Tt) ^ p = 28 * α ^ p * Tt ^ p := by
    rw [mul_pow]; ring
  have h5 : 28 * α ^ p * 2 ^ p < 2 := by
    have : α ^ p * 2 ^ p = (2 * α) ^ p := by rw [mul_pow, mul_comm]
    have h6 : (2 * α) ^ p < 1 / 14 := lt_of_le_of_lt hpN hN
    nlinarith
  have h7 : 28 * α ^ p < 2 / 2 ^ p := by
    rw [lt_div_iff₀ (by positivity)]; exact h5
  have h8 : (8:ℝ) / 2 ^ p * Tt ^ p = 6 / 2 ^ p * Tt ^ p + 2 / 2 ^ p * Tt ^ p := by ring
  linarith [mul_lt_mul_of_pos_right h7 hTp]

end SON10

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_28079.main) := SON10.disproof_aux
