import OMAStatements.S_mo_294682
import Mathlib

open Bundle

theorem son18_kc_compact (B F : Type) [TopologicalSpace B] [CompactSpace B] [T2Space B]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (E : B → Type) [TopologicalSpace (TotalSpace F E)] [∀ b, NormedAddCommGroup (E b)]
    [∀ b, InnerProductSpace ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
    [IsContinuousRiemannianBundle F E] (hcont : Continuous (fun z : TotalSpace F E => ‖z.2‖ ^ 2))
    (ρ : ℝ) : IsCompact {z : TotalSpace F E | ‖z.2‖ ≤ ρ} := by
  have hclosed : IsClosed {z : TotalSpace F E | ‖z.2‖ ≤ ρ} := by
    have : Continuous (fun z : TotalSpace F E => ‖z.2‖) := by
      have := hcont.sqrt
      simpa [Real.sqrt_sq (norm_nonneg _)] using this
    exact isClosed_le this continuous_const
  have key : ∀ x : B, ∃ N : Set B, N ∈ nhds x ∧ IsCompact N ∧
      IsCompact {z : TotalSpace F E | ‖z.2‖ ≤ ρ ∧ z.1 ∈ N} := by
    intro x
    obtain ⟨C, hC, hev⟩ := eventually_norm_trivializationAt_lt F E x
    have h1 : {y | ‖(trivializationAt F E x).continuousLinearMapAt ℝ y‖ < C} ∩
        (trivializationAt F E x).baseSet ∈ nhds x :=
      Filter.inter_mem hev ((trivializationAt F E x).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt' x))
    obtain ⟨N, hNn, hNc, hNs⟩ := exists_mem_nhds_isClosed_subset h1
    have hNk : IsCompact N := hNc.isCompact
    refine ⟨N, hNn, hNk, ?_⟩
    set e := trivializationAt F E x with he
    have hQ : IsCompact ((fun p : B × F => (⟨p.1, e.symm p.1 p.2⟩ : TotalSpace F E)) ''
        (N ×ˢ Metric.closedBall (0 : F) (C * ρ))) := by
      refine (hNk.prod (isCompact_closedBall _ _)).image_of_continuousOn ?_
      refine e.continuousOn_symm.mono ?_
      intro p hp
      exact ⟨(hNs hp.1).2, trivial⟩
    refine hQ.of_isClosed_subset ?_ ?_
    · have : {z : TotalSpace F E | ‖z.2‖ ≤ ρ ∧ z.1 ∈ N} =
          {z : TotalSpace F E | ‖z.2‖ ≤ ρ} ∩ (TotalSpace.proj ⁻¹' N) := rfl
      rw [this]
      exact hclosed.inter (hNc.preimage (FiberBundle.continuous_proj F E))
    · rintro z ⟨hz, hzN⟩
      have hb : z.1 ∈ e.baseSet := (hNs hzN).2
      refine ⟨(z.1, (e z).2), ⟨hzN, ?_⟩, ?_⟩
      · have : (e z).2 = e.continuousLinearMapAt ℝ z.1 z.2 := by
          rw [Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply, if_pos hb]
        rw [mem_closedBall_zero_iff, this]
        calc _ ≤ ‖e.continuousLinearMapAt ℝ z.1‖ * ‖z.2‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ C * ρ := by
            have := (hNs hzN).1
            have h0 := norm_nonneg (e.continuousLinearMapAt ℝ z.1)
            have h3 := norm_nonneg z.2
            simp only [Set.mem_setOf_eq] at this
            nlinarith
      · show (⟨z.1, e.symm z.1 (e z).2⟩ : TotalSpace F E) = z
        have := e.symm_apply_apply_mk hb z.2
        rw [show e.symm z.proj (e z).2 = z.snd from this]
  choose N hN hNk hNc using key
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover N (fun x _ => hN x)
  have : {z : TotalSpace F E | ‖z.2‖ ≤ ρ} =
      ⋃ x ∈ t, {z : TotalSpace F E | ‖z.2‖ ≤ ρ ∧ z.1 ∈ N x} := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, exists_prop]
    constructor
    · intro hz
      have := ht (Set.mem_univ z.1)
      simp only [Set.mem_iUnion, exists_prop] at this
      obtain ⟨x, hx, hzx⟩ := this
      exact ⟨x, hx, hz, hzx⟩
    · rintro ⟨x, -, hz, -⟩
      exact hz
  rw [this]
  exact t.isCompact_biUnion fun x _ => hNc x

theorem OMA.solution : type_of% @OMA.S_mo_294682.main := by
  intro B F _ _ _ _ _ _ E _ _ _ _ _ _ S hS
  have hcont : Continuous (fun z : TotalSpace F E => ‖z.2‖ ^ 2) := by
    have := Continuous.inner_bundle (F := F) (E := E) (b := TotalSpace.proj)
      (v := fun z : TotalSpace F E => z.2) (w := fun z : TotalSpace F E => z.2)
      continuous_id continuous_id
    simpa [real_inner_self_eq_norm_sq] using this
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨hcont.comp continuous_subtype_val, fun K hK => ?_⟩
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
  have himg : Subtype.val '' ((fun z : S => ‖z.1.2‖ ^ 2) ⁻¹' K) =
      S ∩ (fun z : TotalSpace F E => ‖z.2‖ ^ 2) ⁻¹' K := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w.2, hw⟩
    · rintro ⟨hz, hzK⟩
      exact ⟨⟨z, hz⟩, hzK, rfl⟩
  rw [himg]
  refine (son18_kc_compact B F E hcont (|R| + 1)).of_isClosed_subset
    (hS.inter (hK.isClosed.preimage hcont)) ?_
  rintro z ⟨-, hwK⟩
  simp only [Set.mem_preimage] at hwK
  have h1 := hR hwK
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at h1
  have h3 : 0 ≤ ‖z.2‖ ^ 2 := by positivity
  rw [abs_of_nonneg h3] at h1
  show ‖z.2‖ ≤ |R| + 1
  nlinarith [norm_nonneg z.2, le_abs_self R]
