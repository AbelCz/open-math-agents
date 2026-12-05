import OMAStatements.S_mo_291281

open IsLocalRing in
theorem OMA.solution : type_of% @OMA.S_mo_291281.main := by
  intro R _ _ _ p hp
  have hpne : p ≠ ⊤ := hp.ne_top
  have hple : p ≤ maximalIdeal R := le_maximalIdeal hpne
  haveI : Nontrivial (R ⧸ p) := Ideal.Quotient.nontrivial_iff.mpr hpne
  haveI : IsLocalRing (R ⧸ p) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective
  haveI : IsLocalHom (Ideal.Quotient.mk p) :=
    IsLocalHom.of_surjective (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective
  have hmax : (maximalIdeal R).map (Ideal.Quotient.mk p) = maximalIdeal (R ⧸ p) := by
    ext x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp [sup_eq_left.mpr hple]
  have hker : ∀ J : Ideal R, p ≤ J →
      J = Ideal.comap (Ideal.Quotient.mk p) (J.map (Ideal.Quotient.mk p)) := by
    intro J hJ
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker]
    exact (sup_eq_left.mpr hJ).symm
  have tfae0 := tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (R ⧸ p)
  have h43 : (maximalIdeal (R ⧸ p)).IsPrincipal ↔ (IsIntegrallyClosed (R ⧸ p) ∧
      ∀ P : Ideal (R ⧸ p), P ≠ ⊥ → P.IsPrime → P = maximalIdeal (R ⧸ p)) := tfae0.out 4 3
  constructor
  · rintro ⟨x, hx⟩
    have hpr : (maximalIdeal (R ⧸ p)).IsPrincipal := by
      refine ⟨⟨Ideal.Quotient.mk p x, ?_⟩⟩
      rw [← hmax, hx, Ideal.map_sup, Ideal.map_span, Set.image_singleton]
      have : p.map (Ideal.Quotient.mk p) = ⊥ := by
        rw [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
      rw [this, bot_sup_eq]
    exact (h43.mp hpr).1
  · intro hdim hic
    have hP : ∀ P : Ideal (R ⧸ p), P ≠ ⊥ → P.IsPrime → P = maximalIdeal (R ⧸ p) := fun P hP hPp =>
      IsLocalRing.eq_maximalIdeal ((Ring.krullDimLE_one_iff_of_isPrime_bot.mp hdim) P hP hPp)
    have hpr := h43.mpr ⟨hic, hP⟩
    obtain ⟨⟨a, ha⟩⟩ := hpr
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨x, ?_⟩
    have h1 := hker (maximalIdeal R) hple
    have h2 := hker (p ⊔ Ideal.span {x}) le_sup_left
    rw [h1, h2, hmax, Ideal.map_sup, Ideal.map_span, Set.image_singleton, ha]
    have : p.map (Ideal.Quotient.mk p) = ⊥ := by
      rw [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
    rw [this, bot_sup_eq]
