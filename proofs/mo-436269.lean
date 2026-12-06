import OMAStatements.S_mo_436269
import Mathlib
open Module


theorem son18_fix_card {P V : Type} [Field P] [Fintype P] [AddCommGroup V] [Module P V] [Finite V]
    (T : V →ₗ[P] V) :
    Nat.card (LinearMap.ker T) = Nat.card P ^ (finrank P V - finrank P (LinearMap.range T)) ∧
    Nat.card (LinearMap.ker T.dualMap) = Nat.card P ^ (finrank P V - finrank P (LinearMap.range T)) := by
  haveI : Module.Finite P V := Module.Finite.of_finite
  have h1 := LinearMap.finrank_range_add_finrank_ker T
  constructor
  · rw [Module.natCard_eq_pow_finrank (K := P)]
    congr 1
    omega
  · rw [Module.natCard_eq_pow_finrank (K := P), LinearMap.ker_dualMap_eq_dualAnnihilator_range]
    have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range T)
    congr 1
    omega

theorem son18_orbits {P V G : Type} [Field P] [Fintype P] [AddCommGroup V] [Module P V] [Finite V]
    [Group G] [Fintype G] (ρ : G →* (V ≃ₗ[P] V))
    (htr : ∀ u v : V, u ≠ 0 → v ≠ 0 → ∃ g, ρ g u = v)
    (f h : Module.Dual P V) (hf : f ≠ 0) (hh : h ≠ 0) :
    ∃ g : G, f.comp (ρ g⁻¹).toLinearMap = h := by
  classical
  haveI : Module.Finite P V := Module.Finite.of_finite
  letI : Fintype V := Fintype.ofFinite V
  haveI : Finite (Module.Dual P V) :=
    Finite.of_injective (fun f : Module.Dual P V => (f : V → P)) DFunLike.coe_injective
  letI : Fintype (Module.Dual P V) := Fintype.ofFinite _
  letI actV : MulAction G V := MulAction.compHom V ρ
  letI actD : MulAction G (Module.Dual P V) :=
    { smul := fun g f => f.comp (ρ g⁻¹).toLinearMap
      one_smul := by intro f; apply LinearMap.ext; intro v; show f ((ρ (1:G)⁻¹) v) = f v; simp
      mul_smul := by
        intro a b f; apply LinearMap.ext; intro v
        show f ((ρ (a * b)⁻¹) v) = f ((ρ b⁻¹) ((ρ a⁻¹) v))
        simp [mul_inv_rev] }
  have hsmulV : ∀ (g : G) (v : V), g • v = ρ g v := fun g v => rfl
  have hsmulD : ∀ (g : G) (f : Module.Dual P V), g • f = f.comp (ρ g⁻¹).toLinearMap :=
    fun g f => rfl
  -- fixed point counts agree
  have hfix : ∀ g : G, Fintype.card (MulAction.fixedBy V g) =
      Fintype.card (MulAction.fixedBy (Module.Dual P V) g) := by
    intro g
    set T : V →ₗ[P] V := (ρ g).toLinearMap - LinearMap.id with hT
    obtain ⟨c1, c2⟩ := son18_fix_card T
    have e1 : Fintype.card (MulAction.fixedBy V g) = Nat.card (LinearMap.ker T) := by
      rw [← Nat.card_eq_fintype_card]
      apply Nat.card_congr
      refine Equiv.subtypeEquivRight ?_
      intro v
      simp [MulAction.mem_fixedBy, hsmulV, hT, sub_eq_zero]
    have e2 : Fintype.card (MulAction.fixedBy (Module.Dual P V) g) = Nat.card (LinearMap.ker T.dualMap) := by
      rw [← Nat.card_eq_fintype_card]
      apply Nat.card_congr
      refine Equiv.subtypeEquivRight ?_
      intro f
      simp only [MulAction.mem_fixedBy, hsmulD, LinearMap.mem_ker]
      constructor
      · intro hf'
        ext v
        have := congrArg (fun φ : Module.Dual P V => φ (ρ g v)) hf'
        simp [hT] at this ⊢
        rw [sub_eq_zero]; exact this.symm
      · intro hf'
        ext v
        have := LinearMap.congr_fun hf' (ρ g⁻¹ v)
        simp [hT] at this ⊢
        exact (sub_eq_zero.mp this).symm
    rw [e1, e2, c1, c2]
  have hbur : Fintype.card (Quotient (MulAction.orbitRel G V)) =
      Fintype.card (Quotient (MulAction.orbitRel G (Module.Dual P V))) := by
    have h1 := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G V
    have h2 := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G (Module.Dual P V)
    have hG : 0 < Fintype.card G := Fintype.card_pos
    have : Fintype.card (Quotient (MulAction.orbitRel G V)) * Fintype.card G =
        Fintype.card (Quotient (MulAction.orbitRel G (Module.Dual P V))) * Fintype.card G := by
      rw [← h1, ← h2]
      exact Finset.sum_congr rfl (fun g _ => hfix g)
    exact Nat.eq_of_mul_eq_mul_right hG this
  have hne : ∃ v0 : V, v0 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hf
    ext v
    simp [hcon v]
  obtain ⟨v0, hv0⟩ := hne
  have hV2 : Fintype.card (Quotient (MulAction.orbitRel G V)) = 2 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_eq_two_iff]
    refine ⟨⟦0⟧, ⟦v0⟧, ?_, ?_⟩
    · intro h
      have : MulAction.orbitRel G V 0 v0 := Quotient.exact h
      rw [MulAction.orbitRel_apply] at this
      obtain ⟨g, hg⟩ := this
      apply hv0
      have : ρ g v0 = 0 := hg
      simpa using this
    · refine Set.eq_univ_of_forall fun z => ?_
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      induction z using Quotient.inductionOn with
      | h z =>
        by_cases hz : z = 0
        · left; rw [hz]
        · right
          obtain ⟨g, hg⟩ := htr v0 z hv0 hz
          apply Quotient.sound
          show MulAction.orbitRel G V z v0
          rw [MulAction.orbitRel_apply]
          exact ⟨g, hg⟩
  have hD2 : Fintype.card (Quotient (MulAction.orbitRel G (Module.Dual P V))) = 2 := by
    rw [← hbur]; exact hV2
  have hzero : ∀ φ : Module.Dual P V, φ ≠ 0 →
      (⟦(0 : Module.Dual P V)⟧ : Quotient (MulAction.orbitRel G (Module.Dual P V))) ≠ ⟦φ⟧ := by
    intro φ hφ h
    have : MulAction.orbitRel G (Module.Dual P V) 0 φ := Quotient.exact h
    rw [MulAction.orbitRel_apply] at this
    obtain ⟨g, hg⟩ := this
    apply hφ
    have h' : φ.comp (ρ g⁻¹).toLinearMap = 0 := hg
    ext v
    have := LinearMap.congr_fun h' (ρ g v)
    simpa using this
  by_contra hcon
  have hfh : (⟦f⟧ : Quotient (MulAction.orbitRel G (Module.Dual P V))) ≠ ⟦h⟧ := by
    intro heq
    have : MulAction.orbitRel G (Module.Dual P V) f h := Quotient.exact heq
    rw [MulAction.orbitRel_apply] at this
    obtain ⟨g, hg⟩ := this
    exact hcon ⟨g⁻¹, by
      have h' : h.comp (ρ g⁻¹).toLinearMap = f := hg
      apply LinearMap.ext; intro v
      have := LinearMap.congr_fun h' (ρ g v)
      simp at this ⊢
      exact this.symm⟩
  have : 2 < Fintype.card (Quotient (MulAction.orbitRel G (Module.Dual P V))) :=
    Fintype.two_lt_card_iff.mpr ⟨⟦0⟧, ⟦f⟧, ⟦h⟧, hzero f hf, hzero h hh, hfh⟩
  omega

theorem OMA.solution : type_of% @OMA.S_mo_436269.main := by
  intro P K V G _ _ _ _ _ _ _ _ _ _ _ _ _ _ ρ σ hsemi htr f h hf hh
  classical
  -- trace functionals
  let tf : Module.Dual K V → Module.Dual P V := fun φ =>
    (Algebra.trace P K) ∘ₗ (φ.restrictScalars P)
  have htf : ∀ (φ : Module.Dual K V) (v : V), tf φ v = Algebra.trace P K (φ v) := fun φ v => rfl
  have hnd : ∀ x : K, (∀ a : K, Algebra.trace P K (a * x) = 0) → x = 0 := by
    intro x hx
    exact (traceForm_nondegenerate P K).1 x (fun y => by
      rw [Algebra.traceForm_apply, mul_comm]; exact hx y)
  have hnz : ∀ φ : Module.Dual K V, φ ≠ 0 → tf φ ≠ 0 := by
    intro φ hφ hz
    apply hφ
    ext v
    apply hnd
    intro a
    have := LinearMap.congr_fun hz (a • v)
    rw [htf] at this
    simpa using this
  obtain ⟨g, hg⟩ := son18_orbits (P := P) (V := V) (G := G) ρ htr (tf f) (tf h) (hnz f hf) (hnz h hh)
  refine ⟨g, fun v => ?_⟩
  have hφmul : ∀ (a : K) (w : V), a * σ g (f (ρ g⁻¹ w)) = σ g (f (ρ g⁻¹ (a • w))) := by
    intro a w
    rw [hsemi g⁻¹ a w, map_smul, smul_eq_mul, map_mul]
    congr 1
    rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  have hφtr : ∀ w : V, Algebra.trace P K (σ g (f (ρ g⁻¹ w))) = Algebra.trace P K (h w) := by
    intro w
    rw [Algebra.trace_eq_of_algEquiv]
    have := LinearMap.congr_fun hg w
    simpa [htf] using this
  apply sub_eq_zero.mp
  apply hnd
  intro a
  rw [mul_sub, map_sub, hφmul, hφtr]
  have : a * h v = h (a • v) := by simp
  rw [this]
  exact sub_self _
