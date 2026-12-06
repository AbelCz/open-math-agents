import OMAStatements.S_mo_344658

open Finset Set OMA.S_mo_344658

lemma son52_val (ι : Type) [Fintype ι] [Nonempty ι] (ε : ℝ) (hε : 0 < ε) (y : ι → ℝ) :
    IsGreatest (entropyValue ε y '' stdSimplex ℝ ι) (ε * Real.log (∑ i, Real.exp (y i / ε))) := by
  set Z := ∑ i, Real.exp (y i / ε) with hZ
  have hZpos : 0 < Z := Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  set q : ι → ℝ := fun i => Real.exp (y i / ε) / Z with hq
  have hqpos : ∀ i, 0 < q i := fun i => div_pos (Real.exp_pos _) hZpos
  have hqsum : ∑ i, q i = 1 := by
    simp only [hq, ← Finset.sum_div]; exact div_self hZpos.ne'
  have hlogq : ∀ i, Real.log (q i) = y i / ε - Real.log Z := by
    intro i
    simp only [hq]
    rw [Real.log_div (Real.exp_pos _).ne' hZpos.ne', Real.log_exp]
  constructor
  · refine ⟨q, ⟨fun i => (hqpos i).le, hqsum⟩, ?_⟩
    unfold entropyValue
    have : ∀ i, q i * y i - ε * (q i * Real.log (q i)) = q i * (ε * Real.log Z) := by
      intro i
      rw [hlogq i]; field_simp; ring
    simp only [this, ← Finset.sum_mul, hqsum, one_mul]
  · rintro _ ⟨p, ⟨hp0, hpsum⟩, rfl⟩
    unfold entropyValue
    have key : ∀ i, p i * y i - ε * (p i * Real.log (p i))
        = p i * (ε * Real.log Z) + ε * (p i * Real.log (q i / p i)) * 1 := by
      intro i
      rcases (hp0 i).eq_or_lt with h | h
      · rw [← h]; simp
      · rw [Real.log_div (hqpos i).ne' h.ne', hlogq i]
        field_simp; ring
    have ineq : ∀ i, p i * Real.log (q i / p i) ≤ q i - p i := by
      intro i
      rcases (hp0 i).eq_or_lt with h | h
      · rw [← h]; simp; exact (hqpos i).le
      · have := Real.log_le_sub_one_of_pos (div_pos (hqpos i) h)
        calc p i * Real.log (q i / p i) ≤ p i * (q i / p i - 1) :=
              mul_le_mul_of_nonneg_left this h.le
          _ = q i - p i := by field_simp
    simp only [key, Finset.sum_add_distrib, ← Finset.sum_mul, hpsum, one_mul, mul_one]
    have : ∑ i, ε * (p i * Real.log (q i / p i)) ≤ 0 := by
      rw [← Finset.mul_sum]
      have : ∑ i, p i * Real.log (q i / p i) ≤ 0 := by
        calc ∑ i, p i * Real.log (q i / p i) ≤ ∑ i, (q i - p i) := Finset.sum_le_sum (fun i _ => ineq i)
          _ = 0 := by rw [Finset.sum_sub_distrib, hqsum, hpsum]; ring
      nlinarith
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_344658.main := by
  intro ι _ _ ε hε
  have hform : ∀ y : ι → ℝ, entropyConjugate ε y = ε * Real.log (∑ i, Real.exp (y i / ε)) :=
    fun y => (son52_val ι ε hε y).csSup_eq
  refine ⟨hform, ?_⟩
  have : (entropyConjugate (ι := ι) ε) = fun y => ε * Real.log (∑ i, Real.exp (y i / ε)) := by
    funext y; exact hform y
  rw [this]
  apply ContDiff.mul contDiff_const
  apply ContDiff.log
  · apply ContDiff.sum
    intro i _
    exact Real.contDiff_exp.comp ((contDiff_apply ℝ ℝ i).div_const ε)
  · intro y
    exact (Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty).ne'
