import OMAStatements.S_mo_329901

-- Problem: Coset representatives of a principal congruence subgroup by another principal congruence subgroup
-- Upstream: formal-conjectures statements/mo-329901.lean:0 (declaration OMA.S_mo_329901.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_329901 Matrix CongruenceSubgroup ModularGroup in
open scoped MatrixGroups in
theorem son44_words (M : ℕ) (hM : 0 < M) (g : SL(2, ℤ)) :
    ∃ w ∈ candidates (M ^ 4), reduce M w = reduce M g := by
  haveI : NeZero M := ⟨hM.ne'⟩
  let A : ℕ → Set (SL(2, ZMod M)) := fun k => {x | ∃ w ∈ candidates k, reduce M w = x}
  have hsucc : ∀ k, ∀ w, w ∈ candidates (k + 1) ↔
      w ∈ candidates k ∨ (∃ v ∈ candidates k, w = S * v) ∨ (∃ v ∈ candidates k, w = T * v) := by
    intro k w
    simp only [candidates, List.mem_append, List.mem_map]
    constructor
    · rintro ((h | ⟨v, hv, rfl⟩) | ⟨v, hv, rfl⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨v, hv, rfl⟩)
      · exact Or.inr (Or.inr ⟨v, hv, rfl⟩)
    · rintro (h | ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨v, hv, rfl⟩)
      · exact Or.inr ⟨v, hv, rfl⟩
  have hmono1 : ∀ k, A k ⊆ A (k + 1) := by
    rintro k x ⟨w, hw, rfl⟩
    exact ⟨w, (hsucc k w).2 (Or.inl hw), rfl⟩
  have hmono : Monotone A := monotone_nat_of_le_succ hmono1
  have hA0 : (1 : SL(2, ZMod M)) ∈ A 0 := ⟨1, by simp [candidates], map_one _⟩
  let S' := reduce M S
  let T' := reduce M T
  have hAS : ∀ k, ∀ y ∈ A k, S' * y ∈ A (k + 1) := by
    rintro k y ⟨w, hw, rfl⟩
    exact ⟨S * w, (hsucc k _).2 (Or.inr (Or.inl ⟨w, hw, rfl⟩)), map_mul _ _ _⟩
  have hAT : ∀ k, ∀ y ∈ A k, T' * y ∈ A (k + 1) := by
    rintro k y ⟨w, hw, rfl⟩
    exact ⟨T * w, (hsucc k _).2 (Or.inr (Or.inr ⟨w, hw, rfl⟩)), map_mul _ _ _⟩
  have hAeq : ∀ k, A (k + 1) = A k → ∀ j, A (k + j) = A k := by
    intro k hk j
    induction j with
    | zero => rfl
    | succ j ih =>
      apply Set.Subset.antisymm _ (hmono (Nat.le_add_right _ _))
      rintro x ⟨w, hw, rfl⟩
      have hw' : w ∈ candidates (k + j + 1) := hw
      rcases (hsucc (k + j) w).1 hw' with h | ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
      · have hx : reduce M w ∈ A (k + j) := ⟨w, h, rfl⟩
        rw [ih] at hx; exact hx
      · have hv' : reduce M v ∈ A (k + j) := ⟨v, hv, rfl⟩
        rw [ih] at hv'
        have := hAS k _ hv'
        rw [hk] at this
        rwa [map_mul]
      · have hv' : reduce M v ∈ A (k + j) := ⟨v, hv, rfl⟩
        rw [ih] at hv'
        have := hAT k _ hv'
        rw [hk] at this
        rwa [map_mul]
  have hcardle : Nat.card (SL(2, ZMod M)) ≤ M ^ 4 := by
    have h1 : Nat.card (SL(2, ZMod M)) ≤ Nat.card (Matrix (Fin 2) (Fin 2) (ZMod M)) :=
      Nat.card_le_card_of_injective (fun g => (g : Matrix (Fin 2) (Fin 2) (ZMod M)))
        Subtype.val_injective
    have h2 : Nat.card (Matrix (Fin 2) (Fin 2) (ZMod M)) = M ^ 4 := by
      rw [Nat.card_eq_fintype_card]
      show Fintype.card (Fin 2 → Fin 2 → ZMod M) = M ^ 4
      simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
      ring
    omega
  have hstab : ∃ k, k ≤ M ^ 4 ∧ A (k + 1) = A k := by
    by_contra hcon
    push_neg at hcon
    have hlt : ∀ k, k ≤ M ^ 4 → k + 1 ≤ (A k).ncard := by
      intro k
      induction k with
      | zero =>
        intro _
        have := (Set.ncard_pos (Set.toFinite (A 0))).2 ⟨1, hA0⟩
        omega
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have hne := hcon k (by omega)
        have hss : A k ⊂ A (k + 1) := lt_of_le_of_ne (hmono1 k) (Ne.symm hne)
        have := Set.ncard_lt_ncard hss (Set.toFinite _)
        omega
    have h1 := hlt (M ^ 4) le_rfl
    have h2 : (A (M ^ 4)).ncard ≤ Nat.card (SL(2, ZMod M)) := by
      rw [← Set.ncard_univ]
      exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    omega
  obtain ⟨k₀, hk₀, hk₀eq⟩ := hstab
  let W := Submonoid.closure ({S', T'} : Set (SL(2, ZMod M)))
  have hW : ∀ x ∈ W, x ∈ A k₀ := by
    intro x hx
    induction hx using Submonoid.closure_induction_left with
    | one => exact hmono (Nat.zero_le _) hA0
    | mul_left y hy z _ ih =>
      rcases hy with rfl | rfl
      · have := hAS k₀ z ih; rwa [hk₀eq] at this
      · have := hAT k₀ z ih; rwa [hk₀eq] at this
  let Sg : Subgroup (SL(2, ZMod M)) :=
    { carrier := W
      mul_mem' := fun ha hb => W.mul_mem ha hb
      one_mem' := W.one_mem
      inv_mem' := by
        intro x hx
        have h : x * x ^ (orderOf x - 1) = 1 := by
          rw [← pow_succ', Nat.sub_add_cancel (orderOf_pos x), pow_orderOf_eq_one]
        have : x⁻¹ = x ^ (orderOf x - 1) := inv_eq_of_mul_eq_one_right h
        rw [this]
        exact W.pow_mem hx _ }
  have hcl : Subgroup.closure ({S', T'} : Set (SL(2, ZMod M))) ≤ Sg := by
    rw [Subgroup.closure_le]
    intro x hx
    exact Submonoid.subset_closure hx
  have hg : reduce M g ∈ Subgroup.closure ({S', T'} : Set (SL(2, ZMod M))) := by
    have h1 : g ∈ Subgroup.closure ({S, T} : Set SL(2, ℤ)) := by
      rw [SpecialLinearGroup.SL2Z_generators]; trivial
    have h2 := Subgroup.mem_map_of_mem (reduce M) h1
    rw [MonoidHom.map_closure] at h2
    simpa [Set.image_pair] using h2
  have hx : reduce M g ∈ A k₀ := hW _ (hcl hg)
  obtain ⟨w, hw, hwx⟩ := hx
  have hsub : candidates k₀ ⊆ candidates (M ^ 4) := by
    have : ∀ k m, k ≤ m → candidates k ⊆ candidates m := by
      intro k m hkm
      induction hkm with
      | refl => exact fun _ h => h
      | step _ ih => exact fun w hw => (hsucc _ w).2 (Or.inl (ih hw))
    exact this _ _ hk₀
  exact ⟨w, hsub hw, hwx⟩

open OMA.S_mo_329901 Matrix CongruenceSubgroup ModularGroup in
open scoped MatrixGroups in
theorem OMA.solution : type_of% @OMA.S_mo_329901.main := by
  intro N M hM hNM
  have hker : ∀ g w : ZGroup, reduce M g = reduce M w ↔ g⁻¹ * w ∈ Gamma M := by
    intro g w
    have : g⁻¹ * w ∈ Gamma M ↔ reduce M (g⁻¹ * w) = 1 := Iff.rfl
    rw [this, map_mul, map_inv, inv_mul_eq_one]
  refine ⟨?_, fun g w => hker g w⟩
  intro g hg
  obtain ⟨w, hw, hwr⟩ := son44_words M hM g
  refine ⟨w, hw, ?_, (hker g w).1 hwr.symm⟩
  have hred : ∀ x : ZGroup, reduce N x =
      SpecialLinearGroup.map (ZMod.castHom hNM (ZMod N)) (reduce M x) := by
    intro x
    ext i j
    simp [reduce]
  have hg1 : reduce N g = 1 := hg
  show reduce N w = 1
  rw [hred, hwr, ← hred, hg1]
