import OMAStatements.S_mo_392521
import Mathlib

open MeasureTheory

universe u

theorem OMA.mapeq392 {G : Type u} [Group G] (N H : Subgroup G) [N.Normal] :
    (H ⊔ N).map (QuotientGroup.mk' N) = H.map (QuotientGroup.mk' N) := by
  rw [Subgroup.map_sup, QuotientGroup.map_mk'_self, sup_bot_eq]

theorem OMA.mem392 {G : Type u} [Group G] (N H : Subgroup G) [N.Normal] (a b : G) :
    ((a : G ⧸ N)⁻¹ * (b : G ⧸ N)) ∈ H.map (QuotientGroup.mk' N) ↔ a⁻¹ * b ∈ H ⊔ N := by
  rw [← OMA.mapeq392 N H]
  constructor
  · rintro ⟨c, hc, hce⟩
    have : c⁻¹ * (a⁻¹ * b) ∈ N := by
      rw [← QuotientGroup.eq]
      exact hce
    have h2 : a⁻¹ * b = c * (c⁻¹ * (a⁻¹ * b)) := by group
    rw [h2]
    exact mul_mem hc (Subgroup.mem_sup_right this)
  · intro h
    exact ⟨a⁻¹ * b, h, rfl⟩

noncomputable def OMA.eqv392 {G : Type u} [Group G] (N H : Subgroup G) [N.Normal] :
    ((G ⧸ N) ⧸ H.map (QuotientGroup.mk' N)) ≃ (G ⧸ (H ⊔ N : Subgroup G)) where
  toFun := Quotient.lift (fun a : G ⧸ N =>
      Quotient.lift (fun g : G => (g : G ⧸ (H ⊔ N : Subgroup G))) (by
        intro a b hab
        exact QuotientGroup.eq.2 (Subgroup.mem_sup_right (QuotientGroup.leftRel_apply.1 hab))) a) (by
    intro a b
    induction a using QuotientGroup.induction_on
    induction b using QuotientGroup.induction_on
    intro hab
    exact QuotientGroup.eq.2 ((OMA.mem392 N H _ _).1 (QuotientGroup.leftRel_apply.1 hab)))
  invFun := Quotient.lift (fun g : G => (((g : G ⧸ N)) : (G ⧸ N) ⧸ H.map (QuotientGroup.mk' N))) (by
    intro a b hab
    exact QuotientGroup.eq.2 ((OMA.mem392 N H a b).2 (QuotientGroup.leftRel_apply.1 hab)))
  left_inv := by
    intro x
    induction x using QuotientGroup.induction_on with | _ x => ?_
    induction x using QuotientGroup.induction_on
    rfl
  right_inv := by
    intro x
    induction x using QuotientGroup.induction_on
    rfl

theorem OMA.solution : type_of% @OMA.S_mo_392521.main := by
  intro G _ _ _ N H _
  intro Q
  have hc1 : Continuous (OMA.eqv392 N H) := by
    rw [isQuotientMap_quotient_mk'.continuous_iff, isQuotientMap_quotient_mk'.continuous_iff]
    exact QuotientGroup.continuous_mk
  have hc2 : Continuous (OMA.eqv392 N H).symm := by
    rw [isQuotientMap_quotient_mk'.continuous_iff]
    exact QuotientGroup.continuous_mk.comp QuotientGroup.continuous_mk
  let e : ((G ⧸ N) ⧸ Q) ≃ₜ (G ⧸ (H ⊔ N : Subgroup G)) := ⟨OMA.eqv392 N H, hc1, hc2⟩
  have heq : ∀ (g : G) (x : (G ⧸ N) ⧸ Q), e (QuotientGroup.mk' N g • x) = g • e x := by
    intro g x
    induction x using QuotientGroup.induction_on with | _ x => ?_
    induction x using QuotientGroup.induction_on
    rfl
  refine ⟨e, fun g => rfl, heq, ?_⟩
  letI m1 := borel ((G ⧸ N) ⧸ Q)
  letI m2 := borel (G ⧸ (H ⊔ N : Subgroup G))
  haveI : BorelSpace ((G ⧸ N) ⧸ Q) := ⟨rfl⟩
  haveI : BorelSpace (G ⧸ (H ⊔ N : Subgroup G)) := ⟨rfl⟩
  intro μ hμ
  refine ⟨μ.map e.toMeasurableEquiv, ⟨?_⟩, ⟨e.toMeasurableEquiv.measurable, rfl⟩, ?_⟩
  · intro g s hs
    rw [MeasurableEquiv.map_apply, MeasurableEquiv.map_apply]
    have : e.toMeasurableEquiv ⁻¹' ((fun x => g • x) ⁻¹' s)
        = (fun x => (QuotientGroup.mk' N g) • x) ⁻¹' (e.toMeasurableEquiv ⁻¹' s) := by
      ext x
      simp only [Set.mem_preimage]
      rw [show e.toMeasurableEquiv (QuotientGroup.mk' N g • x) = g • e.toMeasurableEquiv x from heq g x]
    rw [this]
    exact hμ.measure_preimage_smul _ (e.toMeasurableEquiv.measurable hs)
  · rw [MeasurableEquiv.map_apply]; rfl
