import OMAStatements.S_mo_286399
import Mathlib

open Matrix Filter Topology

noncomputable def son18Rz (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos t, -Real.sin t, 0; Real.sin t, Real.cos t, 0; 0, 0, 1]

noncomputable def son18Ry (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos t, 0, Real.sin t; 0, 1, 0; -Real.sin t, 0, Real.cos t]

lemma son18_Rz_mem (t : ℝ) : son18Rz t ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  rw [mem_specialOrthogonalGroup_iff, mem_unitaryGroup_iff]
  have h := Real.sin_sq_add_cos_sq t
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [son18Rz, Matrix.mul_apply, Fin.sum_univ_three, star] <;> nlinarith
  · simp [son18Rz, Matrix.det_fin_three]; nlinarith

lemma son18_Ry_mem (t : ℝ) : son18Ry t ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  rw [mem_specialOrthogonalGroup_iff, mem_unitaryGroup_iff]
  have h := Real.sin_sq_add_cos_sq t
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [son18Ry, Matrix.mul_apply, Fin.sum_univ_three, star] <;> nlinarith
  · simp [son18Ry, Matrix.det_fin_three]; nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_286399.main := by
  intro Rz Ry euler SO
  have hRz : Rz = son18Rz := rfl
  have hRy : Ry = son18Ry := rfl
  have e02 : ∀ a : ℝ × ℝ × ℝ, euler a 0 2 = Real.cos a.1 * Real.sin a.2.1 := by
    intro a
    simp [euler, Rz, Ry, Matrix.mul_apply, Fin.sum_univ_three]
  have e20 : ∀ a : ℝ × ℝ × ℝ, euler a 2 0 = -(Real.sin a.2.1 * Real.cos a.2.2) := by
    intro a
    simp [euler, Rz, Ry, Matrix.mul_apply, Fin.sum_univ_three]
  refine ⟨fun a => ?_, fun R => 1 - R 0 2 * R 2 0, ?_, ?_, ?_, ?_⟩
  · exact mul_mem (mul_mem (son18_Rz_mem _) (son18_Ry_mem _)) (son18_Rz_mem _)
  · fun_prop
  · intro R hR
    have hR' : R * star R = 1 := (mem_unitaryGroup_iff.mp (mem_specialOrthogonalGroup_iff.mp hR).1)
    have h0 := congrFun (congrFun hR' 0) 0
    have h2 := congrFun (congrFun hR' 2) 2
    simp [Matrix.mul_apply, Fin.sum_univ_three] at h0 h2
    show 0 ≤ 1 - R 0 2 * R 2 0
    nlinarith [sq_nonneg (R 0 0), sq_nonneg (R 0 1), sq_nonneg (R 2 0), sq_nonneg (R 2 1),
      sq_nonneg (R 0 2 + R 2 0), sq_nonneg (R 0 2 - R 2 0), sq_nonneg (R 2 2)]
  · have h1 : ∀ᶠ a in 𝓝 (0 : ℝ × ℝ × ℝ), 0 < Real.cos a.1 :=
      (Real.continuous_cos.comp continuous_fst).continuousAt.eventually (lt_mem_nhds (by simp))
    have h2 : ∀ᶠ a in 𝓝 (0 : ℝ × ℝ × ℝ), 0 < Real.cos a.2.2 :=
      (Real.continuous_cos.comp (continuous_snd.comp continuous_snd)).continuousAt.eventually
        (lt_mem_nhds (by simp))
    unfold IsLocalMin IsMinFilter
    filter_upwards [h1, h2] with a ha hc
    simp only [Function.comp]
    rw [e02, e20, e02, e20]
    have := mul_nonneg (mul_pos ha hc).le (sq_nonneg (Real.sin a.2.1))
    simp
    nlinarith
  · let Q : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun θ => son18Ry (Real.pi / 4) * son18Rz θ * son18Ry (-(Real.pi / 4))
    have hQmem : ∀ θ, Q θ ∈ SO := fun θ =>
      mul_mem (mul_mem (son18_Ry_mem _) (son18_Rz_mem _)) (son18_Ry_mem _)
    have hQ0 : Q 0 = 1 := by
      ext i j
      have hs := Real.mul_self_sqrt (show (0:ℝ) ≤ 2 by norm_num)
      fin_cases i <;> fin_cases j <;>
        simp [Q, son18Ry, son18Rz, Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith [hs]
    have hQc : Continuous Q := by
      apply continuous_matrix
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [Q, son18Ry, son18Rz, Matrix.mul_apply, Fin.sum_univ_three] <;> fun_prop
    have hQv : ∀ θ, Q θ 0 2 * Q θ 2 0 = (1 - Real.cos θ) ^ 2 / 4 := by
      intro θ
      simp [Q, son18Ry, son18Rz, Matrix.mul_apply, Fin.sum_univ_three, Real.cos_pi_div_four,
        Real.sin_pi_div_four]
      ring_nf
      have h4 : Real.sqrt 2 ^ 4 = 4 := by
        rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by norm_num)]; norm_num
      rw [h4]; ring
    intro h
    have ht : Tendsto Q (𝓝[>] 0) (𝓝[SO] 1) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall hQmem⟩
      have := hQc.tendsto 0
      rw [hQ0] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hev := ht.eventually h
    obtain ⟨θ, hθ, hθ'⟩ := (hev.and (Ioo_mem_nhdsGT (show (0:ℝ) < Real.pi from Real.pi_pos))).exists
    simp only at hθ
    have h1 : (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 2 = 0 := by simp
    have h2 : (1 : Matrix (Fin 3) (Fin 3) ℝ) 2 0 = 0 := by simp
    rw [h1, h2, hQv] at hθ
    have hc : Real.cos θ ≠ 1 := by
      intro hc
      have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hθ'.1, Real.pi_pos]) (by linarith [hθ'.2, Real.pi_pos])).mp hc
      linarith [hθ'.1]
    have : (1 - Real.cos θ) ^ 2 > 0 := by
      have : 1 - Real.cos θ ≠ 0 := sub_ne_zero.mpr (Ne.symm hc)
      positivity
    nlinarith
