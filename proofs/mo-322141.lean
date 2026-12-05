import OMAStatements.S_mo_322141

-- Problem: Quartic optimization problem over the unit Euclidean sphere
-- Upstream: formal-conjectures statements/mo-322141.lean:0 (declaration OMA.S_mo_322141.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)

import Mathlib

open OMA.S_mo_322141 Set

lemma q_contDiff (n m : ℕ) (M : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    ContDiff ℝ ⊤ (quartic n m M) := by
  unfold quartic
  have hx : ∀ i : Fin n, ContDiff ℝ ⊤ (fun x : Space n => x i) := fun i =>
    (EuclideanSpace.proj i : Space n →L[ℝ] ℝ).contDiff
  fun_prop

lemma N_contDiff (n : ℕ) : ContDiff ℝ ⊤ (normSquare n) := by
  unfold normSquare
  exact contDiff_norm_sq ℝ

theorem OMA.solution : type_of% @OMA.S_mo_322141.main := by
  intro n m hn M sphere q
  have hnorm : ∀ x : Space n, normSquare n x = 1 ↔ ‖x‖ = 1 := fun x => by
    unfold normSquare
    exact pow_eq_one_iff_of_nonneg (norm_nonneg x) two_ne_zero
  have hsph : sphere = Metric.sphere (0 : Space n) 1 := by
    ext x
    simp [sphere, hnorm]
  have hne : ∃ e : Space n, e ∈ sphere := by
    refine ⟨EuclideanSpace.single ⟨0, hn⟩ 1, ?_⟩
    simp [sphere, hnorm]
  refine ⟨?_, ?_⟩
  · obtain ⟨e, he⟩ := hne
    intro hc
    have he' : ‖e‖ = 1 := (hnorm e).1 he
    have hne' : -e ∈ sphere := (hnorm _).2 (by simpa using he')
    have := hc he hne' (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    have h0 : (1/2 : ℝ) • e + (1/2 : ℝ) • (-e) = 0 := by simp
    rw [h0] at this
    have h3 := (hnorm 0).1 this
    simp at h3
  · have hcomp : IsCompact sphere := by rw [hsph]; exact isCompact_sphere 0 1
    have hcont : Continuous q := (q_contDiff n m M).continuous
    obtain ⟨y, hy, hmax⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
    have hyN : normSquare n y = 1 := hy
    refine ⟨y, hy, ?_, ?_⟩
    · refine ⟨⟨y, hy, rfl⟩, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      exact hmax hz
    · refine ⟨⟨y, ⟨hy, ?_⟩, rfl⟩, ?_⟩
      · have hext : IsLocalExtrOn q {x | normSquare n x = normSquare n y} y := by
          have : {x | normSquare n x = normSquare n y} = sphere := by
            ext x; simp [sphere, hyN]
          rw [this]
          exact (hmax.filter_mono inf_le_right).isExtr
        have h1 := ((N_contDiff n).contDiffAt (x := y)).hasStrictFDerivAt (by simp)
        have h2 := ((q_contDiff n m M).contDiffAt (x := y)).hasStrictFDerivAt (by simp)
        obtain ⟨a, b, hab, hrel⟩ := hext.exists_multipliers_of_hasStrictFDerivAt_1d h1 h2
        have hf' : fderiv ℝ (normSquare n) y = 2 • innerSL ℝ y :=
          (hasStrictFDerivAt_norm_sq y).hasFDerivAt.fderiv
        have hq' : fderiv ℝ (quartic n m M) y = fderiv ℝ q y := rfl
        have h1' : fderiv ℝ (normSquare n) y = fderiv ℝ (normSquare n) y := rfl
        have hy1 : ‖y‖ = 1 := (hnorm y).1 hyN
        have hval : ∀ v : Space n, a * (2 * inner ℝ y v) + b * fderiv ℝ q y v = 0 := by
          intro v
          have := congrArg (fun L : StrongDual ℝ (Space n) => L v) hrel
          simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
            ContinuousLinearMap.zero_apply, smul_eq_mul] at this
          have h3 : (fderiv ℝ (normSquare n) y) v = 2 * inner ℝ y v := by
            rw [hf']; simp
          rw [h3] at this
          exact this
        have hb : b ≠ 0 := by
          intro hb0
          subst hb0
          have := hval y
          rw [real_inner_self_eq_norm_sq, hy1] at this
          have ha : a = 0 := by simpa using this
          exact hab (by simp [ha])
        refine ⟨-a / b, ?_⟩
        ext v
        have := hval v
        simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
        have h3 : (fderiv ℝ (normSquare n) y) v = 2 * inner ℝ y v := by
          rw [hf']; simp
        rw [h3]
        field_simp
        linarith
      · rintro _ ⟨z, ⟨hz, _⟩, rfl⟩
        exact hmax hz
