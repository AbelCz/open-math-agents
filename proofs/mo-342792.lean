import OMAStatements.S_mo_342792

open OMA.S_mo_342792

lemma son52_part1 {G H : Type*} [Group G] [Group H] (f : G →* H) (K : Subgroup G) :
    IsOrbitPushforward f K (K.map f) := by
  refine ⟨le_rfl, ?_⟩
  intro Y _ u hu
  let y0 : Y := u (QuotientGroup.mk 1)
  have hk : ∀ k ∈ K, f k • y0 = y0 := by
    intro k hk
    have h1 := hu k (QuotientGroup.mk 1)
    have h2 : (k • (QuotientGroup.mk 1 : G ⧸ K)) = QuotientGroup.mk 1 := by
      show (QuotientGroup.mk (k * 1) : G ⧸ K) = QuotientGroup.mk 1
      rw [mul_one]
      exact QuotientGroup.eq.2 (by simpa using hk)
    rw [h2] at h1
    exact h1.symm
  let v : H ⧸ K.map f → Y := Quotient.lift (s := QuotientGroup.leftRel (K.map f))
    (fun h => h • y0) (by
      intro a b hab
      have hab' := (QuotientGroup.leftRel_apply).mp hab
      obtain ⟨k, hkK, hke⟩ := Subgroup.mem_map.mp hab'
      have : b = a * f k := by rw [hke]; group
      show a • y0 = b • y0
      rw [this, mul_smul, hk k hkK])
  have hv : ∀ h : H, v (QuotientGroup.mk h) = h • y0 := fun h => rfl
  refine ⟨v, ⟨?_, ?_⟩, ?_⟩
  · intro h x
    induction x using QuotientGroup.induction_on with
    | H h' =>
      show v (QuotientGroup.mk (h * h')) = h • v (QuotientGroup.mk h')
      rw [hv, hv, mul_smul]
  · intro a
    rw [hv]
    have := hu a (QuotientGroup.mk 1)
    have h2 : (a • (QuotientGroup.mk 1 : G ⧸ K)) = QuotientGroup.mk a := by
      show (QuotientGroup.mk (a * 1) : G ⧸ K) = QuotientGroup.mk a
      rw [mul_one]
    rw [h2] at this
    exact this.symm
  · rintro w ⟨hw1, hw2⟩
    funext x
    induction x using QuotientGroup.induction_on with
    | H h =>
      rw [hv]
      have e1 : (QuotientGroup.mk h : H ⧸ K.map f) = h • (QuotientGroup.mk 1) := by
        show (QuotientGroup.mk h : H ⧸ K.map f) = QuotientGroup.mk (h * 1)
        rw [mul_one]
      rw [e1, hw1]
      have := hw2 1
      rw [map_one] at this
      rw [this]

theorem OMA.solution : type_of% @OMA.S_mo_342792.main := by
  refine ⟨fun f K => son52_part1 f K, ?_⟩
  intro n k hn hk
  have h : (period n).map (OMA.S_mo_342792.circleMap k) = period (k * n) := by
    unfold period OMA.S_mo_342792.circleMap
    rw [MonoidHom.map_zpowers]
    congr 1
    ext
    simp [mul_comm]
  rw [← h]
  exact son52_part1 _ _
