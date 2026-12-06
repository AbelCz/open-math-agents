import OMAStatements.S_mo_392521

open MeasureTheory in
lemma exists_homeo {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (N H : Subgroup G) [N.Normal] :
    ∃ e : ((G ⧸ N) ⧸ H.map (QuotientGroup.mk' N)) ≃ₜ (G ⧸ (H ⊔ N : Subgroup G)),
      (∀ g : G, e (QuotientGroup.mk (QuotientGroup.mk g : G ⧸ N)) = QuotientGroup.mk g) ∧
      (∀ (g : G) (x : (G ⧸ N) ⧸ H.map (QuotientGroup.mk' N)),
        e (QuotientGroup.mk' N g • x) = g • e x) := by
  have key1 : ∀ g g' : G, (QuotientGroup.mk (QuotientGroup.mk g : G ⧸ N) :
      (G ⧸ N) ⧸ H.map (QuotientGroup.mk' N)) = QuotientGroup.mk (QuotientGroup.mk g') ↔
      (QuotientGroup.mk g : G ⧸ (H ⊔ N : Subgroup G)) = QuotientGroup.mk g' := by
    intro g g'
    rw [QuotientGroup.eq, QuotientGroup.eq, Subgroup.mem_sup_of_normal_right]
    constructor
    · rintro ⟨h, hh, hx⟩
      have : (QuotientGroup.mk h : G ⧸ N) = QuotientGroup.mk (g⁻¹ * g') := by
        simpa using hx
      rw [QuotientGroup.eq] at this
      exact ⟨h, hh, h⁻¹ * (g⁻¹ * g'), this, by group⟩
    · rintro ⟨y, hy, z, hz, hyz⟩
      refine ⟨y, hy, ?_⟩
      show (QuotientGroup.mk y : G ⧸ N) = (QuotientGroup.mk g)⁻¹ * QuotientGroup.mk g'
      rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, QuotientGroup.eq, ← hyz]
      simpa using hz
  let Q := H.map (QuotientGroup.mk' N)
  have hQ : ∀ g g' : G, (QuotientGroup.mk (QuotientGroup.mk g : G ⧸ N) : (G ⧸ N) ⧸ Q) =
      QuotientGroup.mk (QuotientGroup.mk g') ↔
      (QuotientGroup.mk g : G ⧸ (H ⊔ N : Subgroup G)) = QuotientGroup.mk g' := key1
  let t1 : G ⧸ N → G ⧸ (H ⊔ N : Subgroup G) :=
    Quotient.lift (s := QuotientGroup.leftRel N) (fun g : G => (QuotientGroup.mk g : G ⧸ (H ⊔ N : Subgroup G)))
      (by
        intro a b hab
        exact QuotientGroup.eq.mpr (Subgroup.mem_sup_right (QuotientGroup.leftRel_apply.mp hab)))
  have t1_mk : ∀ g : G, t1 (QuotientGroup.mk g) = QuotientGroup.mk g := fun g => rfl
  have t1_cont : Continuous t1 :=
    Continuous.quotient_lift (QuotientGroup.isQuotientMap_mk _).continuous _
  let T : (G ⧸ N) ⧸ Q → G ⧸ (H ⊔ N : Subgroup G) :=
    Quotient.lift (s := QuotientGroup.leftRel Q) t1
      (by
        intro a b hab
        induction a using QuotientGroup.induction_on with | _ g => ?_
        induction b using QuotientGroup.induction_on with | _ g' => ?_
        rw [t1_mk, t1_mk]
        exact (hQ g g').mp (Quotient.sound hab))
  have T_mk : ∀ g : G, T (QuotientGroup.mk (QuotientGroup.mk g)) = QuotientGroup.mk g := fun g => rfl
  have T_cont : Continuous T := Continuous.quotient_lift t1_cont _
  let S : G ⧸ (H ⊔ N : Subgroup G) → (G ⧸ N) ⧸ Q :=
    Quotient.lift (s := QuotientGroup.leftRel (H ⊔ N : Subgroup G))
      (fun g : G => (QuotientGroup.mk (QuotientGroup.mk g : G ⧸ N) : (G ⧸ N) ⧸ Q))
      (fun a b hab => (hQ a b).mpr (QuotientGroup.eq.mpr (QuotientGroup.leftRel_apply.mp hab)))
  have S_mk : ∀ g : G, S (QuotientGroup.mk g) = QuotientGroup.mk (QuotientGroup.mk g) := fun g => rfl
  have S_cont : Continuous S :=
    Continuous.quotient_lift ((QuotientGroup.isQuotientMap_mk _).continuous.comp
      (QuotientGroup.isQuotientMap_mk _).continuous) _
  have hST : ∀ x, S (T x) = x := by
    intro x
    induction x using QuotientGroup.induction_on with | _ a => ?_
    induction a using QuotientGroup.induction_on with | _ g => ?_
    rw [T_mk, S_mk]
  have hTS : ∀ y, T (S y) = y := by
    intro y
    induction y using QuotientGroup.induction_on with | _ g => ?_
    rw [S_mk, T_mk]
  refine ⟨⟨⟨T, S, hST, hTS⟩, T_cont, S_cont⟩, T_mk, ?_⟩
  intro g x
  induction x using QuotientGroup.induction_on with | _ a => ?_
  induction a using QuotientGroup.induction_on with | _ g' => ?_
  show T (QuotientGroup.mk (QuotientGroup.mk g * QuotientGroup.mk g')) = _
  rw [← QuotientGroup.mk_mul]
  show T (QuotientGroup.mk (QuotientGroup.mk (g * g'))) = QuotientGroup.mk (g * g')
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_392521.main := by
  intro G _ _ _ N H _ Q
  obtain ⟨e, he1, he2⟩ := exists_homeo N H
  refine ⟨e, he1, he2, ?_⟩
  letI := borel ((G ⧸ N) ⧸ Q)
  letI := borel (G ⧸ (H ⊔ N : Subgroup G))
  haveI : BorelSpace ((G ⧸ N) ⧸ Q) := ⟨rfl⟩
  haveI : BorelSpace (G ⧸ (H ⊔ N : Subgroup G)) := ⟨rfl⟩
  intro μ hμ
  let e' : ((G ⧸ N) ⧸ Q) ≃ᵐ (G ⧸ (H ⊔ N : Subgroup G)) := e.toMeasurableEquiv
  have he' : ∀ x, e' x = e x := fun x => rfl
  have hmap : ∀ s, (MeasureTheory.Measure.map e μ) s = μ (e ⁻¹' s) := by
    intro s
    exact e'.map_apply s
  refine ⟨MeasureTheory.Measure.map e μ, ?_, ⟨e.continuous.measurable, rfl⟩, ?_⟩
  · refine ⟨fun g s hs => ?_⟩
    rw [hmap, hmap]
    have : e ⁻¹' ((fun x => g • x) ⁻¹' s) = (fun x => QuotientGroup.mk' N g • x) ⁻¹' (e ⁻¹' s) := by
      ext x
      show g • e x ∈ s ↔ e (QuotientGroup.mk' N g • x) ∈ s
      rw [he2]
    rw [this]
    exact hμ.measure_preimage_smul (QuotientGroup.mk' N g) (e.continuous.measurable hs)
  · rw [hmap]
    simp
