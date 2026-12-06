import OMAStatements.S_mo_138279

-- Problem: One-point compactification well-pointed
-- Upstream: formal-conjectures statements/mo-138279.lean:0 (declaration OMA.S_mo_138279.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

lemma son56_Gv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Set E) (c : E) :
    Continuous (fun x : unitInterval × s => c + (max 0 (1 - (x.1 : ℝ) / ‖(x.2 : E) - c‖)) • ((x.2 : E) - c)) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t0, y0⟩
  have hd : Continuous (fun x : unitInterval × s => ‖(x.2 : E) - c‖) := by fun_prop
  by_cases h0 : ‖(y0 : E) - c‖ = 0
  · have hy0 : (y0 : E) - c = 0 := norm_eq_zero.1 h0
    rw [ContinuousAt, show c + (max 0 (1 - (t0 : ℝ) / ‖(y0 : E) - c‖)) • ((y0 : E) - c) = c by rw [hy0]; simp]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ (g := fun x : unitInterval × s => ‖(x.2 : E) - c‖) ?_
    · refine Filter.Eventually.of_forall fun x => ?_
      simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      have ht : (0:ℝ) ≤ x.1 := x.1.2.1
      have : 0 ≤ (x.1 : ℝ) / ‖(x.2 : E) - c‖ := div_nonneg ht (norm_nonneg _)
      have h2 : |max 0 (1 - (x.1 : ℝ) / ‖(x.2 : E) - c‖)| ≤ 1 := by
        rw [abs_of_nonneg (le_max_left _ _)]; exact max_le zero_le_one (by linarith)
      calc _ ≤ 1 * ‖(x.2 : E) - c‖ := by gcongr
        _ = _ := one_mul _
    · have h := hd.tendsto (t0, y0)
      simpa [h0] using h
  · have : ContinuousAt (fun x : unitInterval × s => (x.1 : ℝ) / ‖(x.2 : E) - c‖) (t0, y0) :=
      ContinuousAt.div (by fun_prop) hd.continuousAt h0
    exact continuousAt_const.add (ContinuousAt.smul (Filter.Tendsto.max continuousAt_const (continuousAt_const.sub this)) (by fun_prop : Continuous (fun x : unitInterval × s => (x.2 : E) - c)).continuousAt)

lemma son56_core {E Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Z]
    (s : Set E) (c : s) (hs : StarConvex ℝ (c : E) s) (g : s → Z) (p : unitInterval → Z)
    (hg : Continuous g) (hp : Continuous p) (h0 : p 0 = g c) :
    ∃ F : unitInterval × s → Z, Continuous F ∧ (∀ y, F (0, y) = g y) ∧ ∀ t, F (t, c) = p t := by
  have mem : ∀ x : unitInterval × s, (c : E) + (max 0 (1 - (x.1 : ℝ) / ‖(x.2 : E) - c‖)) • ((x.2 : E) - c) ∈ s := by
    intro x
    have ht : (0:ℝ) ≤ x.1 := x.1.2.1
    have : 0 ≤ (x.1 : ℝ) / ‖(x.2 : E) - c‖ := div_nonneg ht (norm_nonneg _)
    set l := max 0 (1 - (x.1 : ℝ) / ‖(x.2 : E) - c‖) with hl
    have h1 : 0 ≤ l := le_max_left _ _
    have h2 : l ≤ 1 := max_le zero_le_one (by linarith)
    have := hs x.2.2 (sub_nonneg.2 h2) h1 (by ring)
    convert this using 1
    simp only [smul_sub, sub_smul, one_smul]; abel
  let G : unitInterval × s → s := fun x => ⟨_, mem x⟩
  have hG : Continuous G := (son56_Gv s c).subtype_mk _
  refine ⟨fun x => if (x.1 : ℝ) ≤ ‖(x.2 : E) - c‖ then g (G x) else p (Set.projIcc 0 1 zero_le_one ((x.1 : ℝ) - ‖(x.2 : E) - c‖)), ?_, ?_, ?_⟩
  · refine Continuous.if_le (hg.comp hG) (hp.comp (continuous_projIcc.comp (by fun_prop))) (by fun_prop) (by fun_prop) ?_
    intro x hx
    have : G x = c := by
      apply Subtype.ext
      show (c : E) + _ = c
      rw [hx]
      by_cases hz : ‖(x.2 : E) - c‖ = 0
      · have : (x.2 : E) - c = 0 := norm_eq_zero.1 hz
        rw [this]; simp
      · rw [div_self hz]; simp
    rw [this, ← h0]
    congr 1
    apply Subtype.ext
    simp [hx]
  · intro y
    have h : (((0 : unitInterval) : ℝ)) = 0 := rfl
    by_cases hz : ‖(y : E) - c‖ = 0
    · have hy : (y : E) - c = 0 := norm_eq_zero.1 hz
      have hyc : y = c := Subtype.ext (sub_eq_zero.1 hy)
      subst hyc
      simp only [h, hz, le_refl, if_true]
      congr 1; apply Subtype.ext; simp [G, hz]
    · have hpos : 0 < ‖(y : E) - c‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
      simp only [h, hpos.le, if_true]
      congr 1; apply Subtype.ext; simp [G]
  · intro t
    have hd : ‖((c : s) : E) - c‖ = 0 := by simp
    simp only [hd]
    by_cases ht : (t : ℝ) ≤ 0
    · have : t = 0 := Subtype.ext (le_antisymm ht t.2.1)
      subst this
      simp [h0]
      congr 1; apply Subtype.ext; simp [G]
    · rw [if_neg ht]; congr 1; apply Subtype.ext; simp [G]

open OMA.S_mo_138279 in
theorem OMA.solution : type_of% @OMA.S_mo_138279.main := by
  intro X E _ _ _ _ _ s e hs Z _ f p hf hp hpb
  obtain ⟨F, hF, h1, h2⟩ := son56_core s (e OnePoint.infty) hs (f ∘ e.symm) p
    (hf.comp e.symm.continuous) hp (by simpa using hpb)
  refine ⟨fun x => F (x.1, e x.2), hF.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd)), ?_, ?_⟩
  · intro y; simp [h1]
  · intro t; exact h2 t
