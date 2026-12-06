import OMAStatements.S_mo_435446

open EMetric Metric Filter Set Topology

lemma son56_lip {E : Type*} [NormedAddCommGroup E] (A : Set E) (T : E → E) (L : NNReal)
    (hA : A.Nonempty) (hT : LipschitzWith L T) (c : E) :
    infEDist (T c) (T '' A) ≤ (L : ENNReal) * infEDist c A := by
  obtain ⟨a0, ha0⟩ := hA
  by_cases hL : (L : ENNReal) = 0
  · rw [hL, zero_mul]
    have h0 : edist (T c) (T a0) = 0 := by
      have := hT.edist_le_mul c a0
      rw [hL, zero_mul] at this
      exact le_antisymm this bot_le
    exact (infEDist_le_edist_of_mem (Set.mem_image_of_mem T ha0)).trans h0.le
  · have key : infEDist (T c) (T '' A) / L ≤ infEDist c A := by
      refine le_infEDist.2 (fun a ha => ?_)
      rw [ENNReal.div_le_iff hL ENNReal.coe_ne_top]
      calc infEDist (T c) (T '' A) ≤ edist (T c) (T a) :=
            infEDist_le_edist_of_mem (Set.mem_image_of_mem T ha)
        _ ≤ L * edist c a := hT.edist_le_mul c a
        _ = edist c a * L := mul_comm _ _
    rw [ENNReal.div_le_iff hL ENNReal.coe_ne_top] at key
    rw [mul_comm]; exact key

lemma son56_part1 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (A : Set E) (T : E → E) (L : NNReal) (hA : A.Nonempty) (hT : LipschitzWith L T)
      (h : closure (convexHull ℝ (T '' A)) ⊆ T '' closure (convexHull ℝ A)) :
      hausdorffEDist (closure (convexHull ℝ (T '' A))) (T '' A) ≤
        (L : ENNReal) * hausdorffEDist (closure (convexHull ℝ A)) A := by
  apply hausdorffEDist_le_of_infEDist
  · intro x hx
    obtain ⟨c, hc, rfl⟩ := h hx
    exact (son56_lip A T L hA hT c).trans
      (by gcongr; exact infEDist_le_hausdorffEDist_of_mem hc)
  · intro y hy
    rw [infEDist_zero_of_mem (subset_closure (subset_convexHull ℝ _ hy))]
    exact bot_le

noncomputable def son56_nc (A : Set ℝ) : ENNReal := hausdorffEDist (closure (convexHull ℝ A)) A

def son56_X (n : ℕ) : Set ℝ := insert 0 (Set.range fun k : ℕ => ((k : ℝ) + (n + 1))⁻¹)

lemma son56_tend (n : ℕ) : Tendsto (fun k : ℕ => ((k : ℝ) + (n + 1))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

lemma son56_closed (n : ℕ) : IsClosed (son56_X n) :=
  ((son56_tend n).isCompact_insert_range).isClosed

lemma son56_anti : Antitone son56_X := by
  apply antitone_nat_of_succ_le
  intro n
  rintro x (rfl | ⟨k, rfl⟩)
  · exact Or.inl rfl
  · refine Or.inr ⟨k + 1, ?_⟩
    push_cast; ring_nf

lemma son56_nonconv (n : ℕ) : ¬ Convex ℝ (son56_X n) := by
  intro hc
  have hp : ((0:ℕ) + ((n:ℝ) + 1) : ℝ)⁻¹ ∈ son56_X n := Or.inr ⟨0, by simp⟩
  have hq : (((1:ℕ):ℝ) + ((n:ℝ) + 1))⁻¹ ∈ son56_X n := Or.inr ⟨1, rfl⟩
  have hm := hc hp hq (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
  have hn : (0:ℝ) < n + 1 := by positivity
  rcases hm with hm | ⟨k, hk⟩
  · have : (0:ℝ) < (1/2 : ℝ) • (((0:ℕ):ℝ) + ((n:ℝ) + 1))⁻¹ + (1/2 : ℝ) • (((1:ℕ):ℝ) + ((n:ℝ) + 1))⁻¹ := by
      simp only [smul_eq_mul]; positivity
    linarith
  · have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
    simp only [smul_eq_mul, Nat.cast_zero, Nat.cast_one, zero_add, add_comm (1:ℝ) ((n:ℝ)+1)] at hk
    have h1 : (((k:ℝ) + (n + 1))⁻¹) < ((n:ℝ) + 1)⁻¹ := by
      rw [hk]
      have : ((n:ℝ) + 1 + 1)⁻¹ < ((n:ℝ) + 1)⁻¹ := by
        apply inv_strictAnti₀ hn; linarith
      linarith
    have h2 : ((n:ℝ) + 1 + 1)⁻¹ < (((k:ℝ) + (n + 1))⁻¹) := by
      rw [hk]
      have : ((n:ℝ) + 1 + 1)⁻¹ < ((n:ℝ) + 1)⁻¹ := by
        apply inv_strictAnti₀ hn; linarith
      linarith
    have a1 : (n:ℝ) + 1 < k + (n + 1) := by
      by_contra hcon
      push Not at hcon
      have := inv_anti₀ (by positivity) hcon
      linarith
    have a2 : (k:ℝ) + (n + 1) < n + 1 + 1 := by
      by_contra hcon
      push Not at hcon
      have := inv_anti₀ (by positivity) hcon
      linarith
    have b1 : (0:ℝ) < k := by linarith
    have b2 : (k:ℝ) < 1 := by linarith
    have : (1:ℝ) ≤ k := by exact_mod_cast Nat.one_le_cast.mpr (by exact_mod_cast b1)
    linarith

lemma son56_small (n : ℕ) : son56_nc (son56_X n) ≤ ENNReal.ofReal (((n:ℝ) + 1)⁻¹) := by
  have hsub : son56_X n ⊆ Icc 0 (((n:ℝ) + 1)⁻¹) := by
    rintro x (rfl | ⟨k, rfl⟩)
    · exact ⟨le_rfl, by positivity⟩
    · refine ⟨by positivity, ?_⟩
      apply inv_anti₀ (by positivity)
      have : (0:ℝ) ≤ k := Nat.cast_nonneg k
      linarith
  have hcl : closure (convexHull ℝ (son56_X n)) ⊆ Icc 0 (((n:ℝ) + 1)⁻¹) :=
    closure_minimal (convexHull_min hsub (convex_Icc _ _)) isClosed_Icc
  apply hausdorffEDist_le_of_mem_edist
  · intro x hx
    refine ⟨0, Or.inl rfl, ?_⟩
    have hx' := hcl hx
    rw [edist_dist, Real.dist_eq, sub_zero, abs_of_nonneg hx'.1]
    exact ENNReal.ofReal_le_ofReal hx'.2
  · intro x hx
    exact ⟨x, subset_closure (subset_convexHull ℝ _ hx), by simp⟩

lemma son56_part2 : ∃ (C : Set ℝ) (T : ℝ → ℝ) (X : ℕ → Set ℝ),
      MapsTo T C C ∧ Antitone X ∧
      (∀ n, X n ⊆ C ∧ IsClosed (X n) ∧ ¬ Convex ℝ (X n) ∧ MapsTo T (X n) (X n)) ∧
      Tendsto (fun n => son56_nc (X n)) atTop (𝓝 0) := by
  refine ⟨univ, id, son56_X, fun _ h => h, son56_anti, fun n => ⟨subset_univ _, son56_closed n, son56_nonconv n, fun _ h => h⟩, ?_⟩
  have h0 : Tendsto (fun n : ℕ => ENNReal.ofReal (((n:ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
    have : Tendsto (fun n : ℕ => (((n:ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
      simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa using ENNReal.tendsto_ofReal this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun n => bot_le) (fun n => son56_small n)

theorem OMA.solution : type_of% @OMA.S_mo_435446.main := by
  refine ⟨?_, son56_part2⟩
  intro E _ _ A T L hA hT h
  exact son56_part1 E A T L hA hT h
