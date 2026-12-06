import OMAStatements.S_mo_110304

open OMA.S_mo_110304

noncomputable def son52_th (s : ℝ) : ℝ := s + s ^ 2 / 2

lemma son52_th_deriv (s : ℝ) : HasDerivAt son52_th (1 + s) s := by
  have h1 := (hasDerivAt_id s).add ((hasDerivAt_pow 2 s).div_const 2)
  exact h1.congr_deriv (by norm_num)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_110304.main) := by
  intro H
  let T : ℝ → V := fun s => ![Real.cos (son52_th s), Real.sin (son52_th s), 0]
  let N : ℝ → V := fun s => ![-Real.sin (son52_th s), Real.cos (son52_th s), 0]
  let B : ℝ → V := fun _ => ![0, 0, 1]
  have hF : Frenet 1 T N B (fun s => 1 + s) (fun _ => 0) := by
    intro s hs
    have hd := son52_th_deriv s
    have hc := hd.cos
    have hsn := hd.sin
    have e := Real.cos_sq_add_sin_sq (son52_th s)
    refine ⟨by linarith [hs.1], ?_, ?_, ?_, ?_, ?_⟩
    · simp [dot, T, Fin.sum_univ_three]; nlinarith
    · simp [dot, N, Fin.sum_univ_three]; nlinarith
    · simp [dot, T, N, Fin.sum_univ_three]; ring
    · ext i; fin_cases i <;> simp [B, T, N, cross] <;> nlinarith
    · intro i
      have z : ∀ (f : ℝ → ℝ) (d : ℝ), (∀ t, f t = 0) → d = 0 → HasDerivAt f d s := by
        intro f d hf hd0
        have : f = fun _ => 0 := funext hf
        subst this; rw [hd0]; exact hasDerivAt_const _ _
      fin_cases i
      · refine ⟨?_, ?_, ?_⟩
        · show HasDerivAt (fun t => Real.cos (son52_th t)) _ s
          exact hc.congr_deriv (by simp [N] <;> ring)
        · show HasDerivAt (fun t => -Real.sin (son52_th t)) _ s
          exact hsn.neg.congr_deriv (by simp [T, B] <;> ring)
        · exact z _ _ (fun t => rfl) (by simp [N])
      · refine ⟨?_, ?_, ?_⟩
        · show HasDerivAt (fun t => Real.sin (son52_th t)) _ s
          exact hsn.congr_deriv (by simp [N] <;> ring)
        · show HasDerivAt (fun t => Real.cos (son52_th t)) _ s
          exact hc.congr_deriv (by simp [T, B] <;> ring)
        · exact z _ _ (fun t => rfl) (by simp [N])
      · refine ⟨?_, ?_, ?_⟩
        · exact z _ _ (fun t => rfl) (by simp [N])
        · exact z _ _ (fun t => rfl) (by simp [T, B])
        · exact (hasDerivAt_const s (1:ℝ)).congr_deriv (by simp [N])
  have hc2 : chord 1 T 2 = 0 := by simp [chord, T]
  have hc0 : 0 < chord 1 T 0 := by
    simp only [chord, T]
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
    · apply Continuous.intervalIntegrable
      have : Continuous son52_th := by unfold son52_th; fun_prop
      exact Real.continuous_cos.comp this
    · intro x hx
      simp only [Matrix.cons_val_zero]
      apply Real.cos_pos_of_mem_Ioo
      have h1 := hx.1; have h2 := hx.2
      have := Real.pi_gt_three
      unfold son52_th
      constructor <;> nlinarith
    · norm_num
  have hne : chord 1 T ≠ 0 := by
    intro h
    have := congrFun h 0
    simp only [Pi.zero_apply] at this
    linarith
  have key := H 1 T N B (fun s => 1 + s) (fun _ => 0) one_pos hF
    (fun a _ b _ hab => by simpa using hab) (fun a _ b _ _ => le_refl _) hne
  have hd : ∀ x : V, dot ![0, 0, 1] x = x 2 := by
    intro x; simp [dot, Fin.sum_univ_three]
  have heq := key.2 (by simp only [B])
  have := (heq 1 ⟨by norm_num, le_refl _⟩).1
  norm_num at this
