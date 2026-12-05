import OMAStatements.S_mo_240470
open Equiv

lemma abel_bound : ∀ (N : ℕ) (X : Type) [Fintype X] [DecidableEq X] (T : Finset X),
    T.card = N → ∀ (A : Subgroup (Perm X)),
    (∀ g ∈ A, ∀ h ∈ A, g * h = h * g) → (∀ g ∈ A, ∀ y, y ∉ T → g y = y) →
    Nat.card A ≤ 2 ^ T.card := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro X _ _ T hT A hab hfix
    rcases T.eq_empty_or_nonempty with h | ⟨x, hx⟩
    · subst h
      have : A = ⊥ := by
        rw [eq_bot_iff]
        intro g hg
        rw [Subgroup.mem_bot]
        ext y
        simpa using hfix g hg y (by simp)
      subst this
      simp
    · -- orbit of x
      set O : Set X := MulAction.orbit A x with hO
      have hOT : ∀ y ∈ O, y ∈ T := by
        rintro y ⟨g, rfl⟩
        by_contra hc
        have h1 := hfix (g : Perm X) g.2 _ hc
        have h2 : (g : Perm X) (g • x) = (g : Perm X) x := by
          show (g : Perm X) ((g : Perm X) x) = (g : Perm X) x
          exact h1
        have h3 : (g : Perm X) x = x := ((g : Perm X).injective h2)
        exact hc (by simpa [Subgroup.smul_def, h3] using hx)
      classical
      have hfin : O.Finite := Set.toFinite O
      set O' : Finset X := hfin.toFinset with hO'
      have hO'T : O' ⊆ T := fun y hy => hOT y (by simpa [hO'] using hy)
      have hxO : x ∈ O' := by simpa [hO', hO] using MulAction.mem_orbit_self (G := A) x
      have hcardO : Nat.card O = O'.card := Nat.card_eq_card_finite_toFinset hfin
      set Stab := MulAction.stabilizer A x with hStab
      set B : Subgroup (Perm X) := Stab.map A.subtype with hB
      have hBc : Nat.card B = Nat.card Stab :=
        Subgroup.card_map_of_injective (Subgroup.subtype_injective A)
      have hos := MulAction.card_orbit_mul_card_stabilizer_eq_card_group A x
      have hT'card : (T \ O').card = T.card - O'.card := Finset.card_sdiff_of_subset hO'T
      have hlt : (T \ O').card < N := by
        have : 0 < O'.card := Finset.card_pos.mpr ⟨x, hxO⟩
        have : O'.card ≤ T.card := Finset.card_le_card hO'T
        omega
      have hBab : ∀ g ∈ B, ∀ h ∈ B, g * h = h * g := by
        rintro g ⟨g', _, rfl⟩ h ⟨h', _, rfl⟩
        exact hab _ g'.2 _ h'.2
      have hBfix : ∀ g ∈ B, ∀ y, y ∉ T \ O' → g y = y := by
        rintro g ⟨g', hg', rfl⟩ y hy
        by_cases hyT : y ∈ T
        · have hyO : y ∈ O' := by
            by_contra hc; exact hy (Finset.mem_sdiff.mpr ⟨hyT, hc⟩)
          have hyO2 : y ∈ O := by simpa [hO'] using hyO
          obtain ⟨a, rfl⟩ := hyO2
          have hg'x : g' • x = x := hg'
          show (g' : Perm X) ((a : Perm X) x) = (a : Perm X) x
          have hc := hab _ g'.2 _ a.2
          calc (g' : Perm X) ((a : Perm X) x) = ((g' : Perm X) * (a : Perm X)) x := rfl
            _ = ((a : Perm X) * (g' : Perm X)) x := by rw [hc]
            _ = (a : Perm X) ((g' : Perm X) x) := rfl
            _ = (a : Perm X) x := by rw [show (g' : Perm X) x = x from hg'x]
        · exact hfix _ g'.2 y hyT
      have hIH := ih _ hlt X (T \ O') rfl B hBab hBfix
      have hOle : Nat.card O ≤ 2 ^ O'.card := by rw [hcardO]; exact (Nat.lt_two_pow_self).le
      calc Nat.card A = Nat.card O * Nat.card Stab := by
            simp only [Nat.card_eq_fintype_card]
            exact hos.symm
        _ ≤ 2 ^ O'.card * 2 ^ (T \ O').card := by
            rw [← hBc]; exact Nat.mul_le_mul hOle hIH
        _ = 2 ^ T.card := by rw [← pow_add, hT'card]; congr 1; have := Finset.card_le_card hO'T; omega

theorem OMA.solution : type_of% @OMA.S_mo_240470.main := by
  intro m n hmn G H
  classical
  set a : Fin m ↪ Fin n := Fin.castLEEmb hmn.le with ha
  set p : Fin m → Fin n := fun i => a i with hp
  set Stab := MulAction.stabilizer G p with hStab
  set B : Subgroup (Perm (Fin n)) := Stab.map G.subtype with hB
  have hBc : Nat.card B = Nat.card Stab :=
    Subgroup.card_map_of_injective (Subgroup.subtype_injective G)
  have hmemStab : ∀ g : G, g ∈ Stab ↔ ∀ i, g.val (a i) = a i := by
    intro g
    rw [hStab, MulAction.mem_stabilizer_iff]
    constructor
    · intro h i
      exact congrFun h i
    · intro h
      funext i
      exact h i
  set T : Finset (Fin n) := (Finset.univ.image a)ᶜ with hT
  have hTc : T.card = n - m := by
    rw [hT, Finset.card_compl, Finset.card_image_of_injective _ a.injective]
    simp
  have hBab : ∀ g ∈ B, ∀ h ∈ B, g * h = h * g := by
    rintro g ⟨g', hg', rfl⟩ h ⟨h', hh', rfl⟩
    have := H a g' h' ((hmemStab g').mp hg') ((hmemStab h').mp hh')
    simpa using congrArg Subtype.val this
  have hBfix : ∀ g ∈ B, ∀ y, y ∉ T → g y = y := by
    rintro g ⟨g', hg', rfl⟩ y hy
    have : y ∈ Finset.univ.image a := by
      by_contra hc; exact hy (by simpa [hT] using hc)
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp this
    exact (hmemStab g').mp hg' i
  have hbound := abel_bound _ (Fin n) T rfl B hBab hBfix
  have hos := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G p
  have horb : Nat.card (MulAction.orbit G p) ≤ n ^ m := by
    calc Nat.card (MulAction.orbit G p) ≤ Nat.card (Fin m → Fin n) :=
          Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      _ = n ^ m := by simp
  calc Nat.card G = Nat.card (MulAction.orbit G p) * Nat.card Stab := by
          simp only [Nat.card_eq_fintype_card]
          exact hos.symm
    _ ≤ n ^ m * 2 ^ (n - m) := by
          rw [← hBc, ← hTc]
          exact Nat.mul_le_mul horb hbound
