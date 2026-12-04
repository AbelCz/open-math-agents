import OMAStatements.S_arxiv_2406_17619

namespace Fab4AB
open Set MeasureTheory ProbabilityTheory OMA.S_arxiv_2406_17619

variable (ψ : ℕ → ℝ) (T : ℕ)

theorem S_succ (i : ℕ) (hi : i < T) :
    tailMass ψ T i = (1 - ψ (i + 1)) * tailMass ψ T (i + 1) := by
  unfold tailMass
  rw [← Finset.prod_Ioc_consecutive (fun j => 1 - ψ j) (Nat.le_succ i) hi, Nat.Ioc_succ_singleton,
    Finset.prod_singleton]

theorem S_ge (i : ℕ) (hi : T ≤ i) : tailMass ψ T i = 1 := by
  unfold tailMass
  rw [Finset.Ioc_eq_empty (not_lt.mpr hi), Finset.prod_empty]

theorem S_nonneg (h1 : ψ 1 = 1) (h2 : ∀ i, 1 < i → i ≤ T → 0 < ψ i ∧ ψ i < 1) (i : ℕ) :
    0 ≤ tailMass ψ T i := by
  unfold tailMass
  apply Finset.prod_nonneg
  intro j hj
  rw [Finset.mem_Ioc] at hj
  by_cases hj1 : j = 1
  · rw [hj1, h1]; norm_num
  · have := h2 j (by omega) hj.2
    linarith

theorem S_pos (h2 : ∀ i, 1 < i → i ≤ T → 0 < ψ i ∧ ψ i < 1) (i : ℕ) (hi : 1 ≤ i) :
    0 < tailMass ψ T i := by
  unfold tailMass
  apply Finset.prod_pos
  intro j hj
  rw [Finset.mem_Ioc] at hj
  have := h2 j (by omega) hj.2
  linarith

theorem S_mono (h1 : ψ 1 = 1) (h2 : ∀ i, 1 < i → i ≤ T → 0 < ψ i ∧ ψ i < 1) :
    Monotone (tailMass ψ T) := by
  apply monotone_nat_of_le_succ
  intro i
  by_cases hi : i < T
  · rw [S_succ ψ T i hi]
    have hnn := S_nonneg ψ T h1 h2 (i + 1)
    have hψ : 0 ≤ ψ (i + 1) := by
      by_cases hi0 : i + 1 = 1
      · rw [hi0, h1]; norm_num
      · exact (h2 (i + 1) (by omega) hi).1.le
    nlinarith
  · rw [S_ge ψ T i (by omega), S_ge ψ T (i + 1) (by omega)]

theorem pre_succ (S : ℕ → ℝ) (k : ℕ) :
    endpoint S ⁻¹' {k + 1} = Ico (S k) (S (k + 1)) \ ⋃ i ∈ Finset.range k, Ico (S i) (S (i + 1)) := by
  classical
  ext x
  simp only [mem_preimage, mem_singleton_iff, mem_diff, mem_iUnion, Finset.mem_range, exists_prop,
    not_exists, not_and]
  unfold endpoint
  by_cases h : ∃ i : ℕ, x ∈ Ico (S i) (S (i + 1))
  · rw [dif_pos h, Nat.succ_inj, Nat.find_eq_iff]
  · rw [dif_neg h]
    constructor
    · intro h0
      omega
    · intro hx
      exact absurd ⟨k, hx.1⟩ h

theorem pre_zero (S : ℕ → ℝ) :
    endpoint S ⁻¹' {0} = (⋃ i : ℕ, Ico (S i) (S (i + 1)))ᶜ := by
  classical
  ext x
  simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion, not_exists]
  unfold endpoint
  by_cases h : ∃ i : ℕ, x ∈ Ico (S i) (S (i + 1))
  · rw [dif_pos h]
    constructor
    · intro h0
      omega
    · intro hx
      obtain ⟨i, hi⟩ := h
      exact absurd hi (hx i)
  · rw [dif_neg h]
    simp only [true_iff]
    intro i hi
    exact h ⟨i, hi⟩

theorem meas_pre_succ (S : ℕ → ℝ) (k : ℕ) : MeasurableSet (endpoint S ⁻¹' {k + 1}) := by
  rw [pre_succ]
  exact measurableSet_Ico.diff (Finset.measurableSet_biUnion _ (fun i _ => measurableSet_Ico))

theorem meas_endpoint (S : ℕ → ℝ) : Measurable (endpoint S) := by
  apply measurable_to_countable'
  intro v
  cases v with
  | zero =>
    rw [pre_zero]
    exact (MeasurableSet.iUnion (fun i => measurableSet_Ico)).compl
  | succ k => exact meas_pre_succ S k

theorem inter_eq (h1 : ψ 1 = 1) (h2 : ∀ i, 1 < i → i ≤ T → 0 < ψ i ∧ ψ i < 1) (k t : ℕ)
    (hkt : k + 1 ≤ t - 1) :
    Ico 0 (tailMass ψ T (t - 1)) ∩ endpoint (tailMass ψ T) ⁻¹' {k + 1}
      = Ico (tailMass ψ T k) (tailMass ψ T (k + 1)) := by
  rw [pre_succ]
  have hm := S_mono ψ T h1 h2
  ext x
  constructor
  · rintro ⟨_, hx, _⟩
    exact hx
  · intro hx
    refine ⟨⟨(S_nonneg ψ T h1 h2 k).trans hx.1, lt_of_lt_of_le hx.2 (hm hkt)⟩, hx, ?_⟩
    simp only [mem_iUnion, Finset.mem_range, exists_prop, not_exists, not_and]
    intro i hi hxi
    have : tailMass ψ T (i + 1) ≤ tailMass ψ T k := hm (by omega)
    linarith [hxi.2, hx.1]

end Fab4AB

open Fab4AB Set MeasureTheory ProbabilityTheory OMA.S_arxiv_2406_17619 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2406_17619.main := by
  intro Ω _ P _ T m hT hm ψ h1 h2 U hU hind hlaw
  refine ⟨hind.comp (fun _ => endpoint (tailMass ψ T)) (fun _ => meas_endpoint _), ?_⟩
  intro e v hv hvt
  obtain ⟨k, rfl⟩ : ∃ k, v = k + 1 := ⟨v - 1, by omega⟩
  have ht := e.1.2
  have hc : 0 < tailMass ψ T (e.1.val - 1) := S_pos ψ T h2 _ (by omega)
  rw [preimage_comp, ← Measure.map_apply (hU e) (meas_pre_succ _ k), hlaw e,
    cond_apply measurableSet_Ico, inter_eq ψ T h1 h2 k e.1.val (by omega), Real.volume_Ico,
    Real.volume_Ico, sub_zero]
  have hk : k < T := by omega
  have hdiff : tailMass ψ T (k + 1) - tailMass ψ T k = ψ (k + 1) * tailMass ψ T (k + 1) := by
    rw [S_succ ψ T k hk]
    ring
  rw [hdiff, ENNReal.ofReal_div_of_pos hc, div_eq_mul_inv, mul_comm]
