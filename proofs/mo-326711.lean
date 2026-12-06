import OMAStatements.S_mo_326711

open OMA.S_mo_326711 Set

lemma stab_eq {G : Type*} [Group G] {ι : Type*} (H : ι → Subgroup G) (x : ι → G) :
    MulAction.stabilizer G (tuplePoint H x) = commonStabilizer H x := by
  ext g
  simp only [MulAction.mem_stabilizer_iff, commonStabilizer, Subgroup.mem_iInf, Subgroup.mem_comap]
  constructor
  · intro h i
    have := (congrFun h i).symm
    simp only [tuplePoint, Pi.smul_apply] at this
    change (QuotientGroup.mk (x i) : G ⧸ H i) = QuotientGroup.mk (g * x i) at this
    rw [QuotientGroup.eq] at this
    simpa [MulAut.conj_symm_apply, mul_assoc] using this
  · intro h
    funext i
    have := h i
    simp only [tuplePoint, Pi.smul_apply]
    change (QuotientGroup.mk (g * x i) : G ⧸ H i) = QuotientGroup.mk (x i)
    rw [eq_comm, QuotientGroup.eq]
    simpa [MulAut.conj_symm_apply, mul_assoc] using this

theorem OMA.solution : type_of% @OMA.S_mo_326711.main := by
  refine ⟨?_, ?_⟩
  · intro G _ _ _ ι H x
    let e0 := (MulAction.orbitEquivQuotientStabilizer G (tuplePoint H x)).symm
    let e1 := Subgroup.quotientEquivOfEq (stab_eq H x).symm
    let e : (G ⧸ commonStabilizer H x) ≃ ↥(MulAction.orbit G (tuplePoint H x)) := e1.trans e0
    have hmk : ∀ g : G, (e (QuotientGroup.mk g)).val = fun i => (QuotientGroup.mk (g * x i) : G ⧸ H i) := by
      intro g
      simp only [e, e0, e1, Equiv.trans_apply, Subgroup.quotientEquivOfEq_mk,
        MulAction.orbitEquivQuotientStabilizer_symm_apply]
      funext i
      rfl
    refine ⟨e, ?_, ?_, ?_⟩
    · rw [(QuotientGroup.isQuotientMap_mk (commonStabilizer H x)).continuous_iff]
      have : (e ∘ (QuotientGroup.mk : G → G ⧸ commonStabilizer H x)) =
          fun g => (⟨fun i => (QuotientGroup.mk (g * x i) : G ⧸ H i), by
            refine ⟨g, ?_⟩; funext i; rfl⟩ : ↥(MulAction.orbit G (tuplePoint H x))) := by
        funext g
        apply Subtype.ext
        exact hmk g
      rw [this]
      apply Continuous.subtype_mk
      apply continuous_pi
      intro i
      exact continuous_quot_mk.comp (continuous_mul_const (x i))
    · intro g i
      rw [hmk]
    · intro g z
      induction z using QuotientGroup.induction_on with
      | H h =>
        have e1' : g • (QuotientGroup.mk h : G ⧸ commonStabilizer H x) = QuotientGroup.mk (g * h) := rfl
        rw [e1', hmk, hmk]
        funext i
        change (QuotientGroup.mk (g * h * x i) : G ⧸ H i) = g • (QuotientGroup.mk (h * x i) : G ⧸ H i)
        rw [mul_assoc]; rfl
  · intro G _ H K
    constructor
    · intro hall g
      obtain ⟨c, hc⟩ := hall ((QuotientGroup.mk 1 : G ⧸ H), (QuotientGroup.mk g : G ⧸ K))
      have h1 : (QuotientGroup.mk (c * 1) : G ⧸ H) = QuotientGroup.mk 1 := congrArg Prod.fst hc
      have h2 : (QuotientGroup.mk (c * 1) : G ⧸ K) = QuotientGroup.mk g := congrArg Prod.snd hc
      rw [QuotientGroup.eq] at h1 h2
      refine ⟨c, ?_, (g⁻¹ * c)⁻¹, ?_, ?_⟩
      · simpa using (H.inv_mem h1)
      · simpa using h2
      · group
    · intro hall y
      obtain ⟨y1, y2⟩ := y
      induction y1 using QuotientGroup.induction_on with
      | H a =>
        induction y2 using QuotientGroup.induction_on with
        | H b =>
          obtain ⟨h, hh, k, hk, hhk⟩ := hall (a⁻¹ * b)
          refine ⟨a * h, ?_⟩
          have e1 : (QuotientGroup.mk (a * h * 1) : G ⧸ H) = QuotientGroup.mk a := by
            rw [QuotientGroup.eq]; simpa using hh
          have e2 : (QuotientGroup.mk (a * h * 1) : G ⧸ K) = QuotientGroup.mk b := by
            rw [QuotientGroup.eq]
            have : b = a * h * k := by rw [mul_assoc, hhk]; group
            have : (a * h * 1)⁻¹ * b = k := by rw [this]; group
            rw [this]; exact hk
          exact Prod.ext e1 e2
