import OMAStatements.S_mo_256078

-- Problem: Looking for a finite group satisfying certain properties
-- Upstream: formal-conjectures statements/mo-256078.lean:0 (declaration OMA.S_mo_256078.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_256078


theorem son67_abs {Z W : Type} (R S : Z → Z) (κ : Z → W)
    (RR : ∀ z, R (R z) = z) (SS : ∀ z, S (S z) = z)
    (T3 : ∀ z, R (S (R (S (R (S z))))) = z)
    (k1 : ∀ z, κ (R z) ≠ κ z) (k2 : ∀ z, κ (S z) ≠ κ z)
    (k3 : ∀ z, κ (R (S z)) ≠ κ z) (k4 : ∀ z, κ (S (R z)) ≠ κ z)
    (k5 : ∀ z, κ (R (S (R z))) ≠ κ z)
    (z₀ y : Z) (h : Relation.EqvGen (fun a b => b = a ∨ b = R a ∨ b = S a) z₀ y)
    (hk : κ y = κ z₀) : y = z₀ := by
  have braid : ∀ z, S (R (S z)) = R (S (R z)) := by
    intro z
    have e : R (S (R (S (R (S z))))) = z := T3 z
    calc S (R (S z)) = R (S (R (R (S (R (S (R (S z)))))))) := by simp [RR, SS]
      _ = R (S (R z)) := by rw [e]
  have braid2 : ∀ z, S (R (S (R z))) = R (S z) := by
    intro z
    calc S (R (S (R z))) = S (S (R (S z))) := by rw [braid z]
      _ = R (S z) := SS _
  let W' : Z → Prop := fun y => y = z₀ ∨ y = R z₀ ∨ y = S z₀ ∨ y = R (S z₀) ∨ y = S (R z₀) ∨
    y = R (S (R z₀))
  have hR : ∀ y, W' y → W' (R y) := by
    rintro y (h | h | h | h | h | h) <;> rw [h] <;> simp [W', RR]
  have hS : ∀ y, W' y → W' (S y) := by
    rintro y (h | h | h | h | h | h) <;> rw [h] <;> simp [W', SS, braid z₀, braid2 z₀]
  have hRr : ∀ y, W' (R y) → W' y := fun y hy => by simpa [RR] using hR _ hy
  have hSr : ∀ y, W' (S y) → W' y := fun y hy => by simpa [SS] using hS _ hy
  have key : ∀ a b, Relation.EqvGen (fun a b => b = a ∨ b = R a ∨ b = S a) a b → (W' a ↔ W' b) := by
    intro a b hab
    induction hab with
    | rel a b hab =>
      rcases hab with rfl | rfl | rfl
      · exact Iff.rfl
      · exact ⟨hR a, hRr a⟩
      · exact ⟨hS a, hSr a⟩
    | refl => exact Iff.rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  have hy : W' y := (key _ _ h).1 (Or.inl rfl)
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact absurd hk (k1 _)
  · exact absurd hk (k2 _)
  · exact absurd hk (k3 _)
  · exact absurd hk (k4 _)
  · exact absurd hk (k5 _)

theorem son67_abs2 {X W : Type} (E : X → X → Prop) (hE : Equivalence E) (R S : X → X) (κ : X → W)
    (hR : ∀ x y, E x y → E (R x) (R y)) (hS : ∀ x y, E x y → E (S x) (S y))
    (hκ : ∀ x y, E x y → κ x = κ y)
    (RR : ∀ z, E (R (R z)) z) (SS : ∀ z, E (S (S z)) z)
    (T3 : ∀ z, E (R (S (R (S (R (S z)))))) z)
    (k1 : ∀ z, κ (R z) ≠ κ z) (k2 : ∀ z, κ (S z) ≠ κ z)
    (k3 : ∀ z, κ (R (S z)) ≠ κ z) (k4 : ∀ z, κ (S (R z)) ≠ κ z)
    (k5 : ∀ z, κ (R (S (R z))) ≠ κ z)
    (x₀ y : X) (h : Relation.EqvGen (fun a b => b = a ∨ b = R a ∨ b = S a) x₀ y)
    (hk : κ y = κ x₀) : E y x₀ := by
  let st : Setoid X := ⟨E, hE⟩
  let RZ : Quotient st → Quotient st := Quotient.map R hR
  let SZ : Quotient st → Quotient st := Quotient.map S hS
  let κZ : Quotient st → W := Quotient.lift κ hκ
  have hh : Relation.EqvGen (fun a b => b = a ∨ b = RZ a ∨ b = SZ a) (Quotient.mk st x₀) (Quotient.mk st y) := by
    clear hk
    induction h with
    | rel a b hab =>
      rcases hab with rfl | rfl | rfl
      · exact Relation.EqvGen.refl _
      · exact Relation.EqvGen.rel _ _ (Or.inr (Or.inl rfl))
      · exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr rfl))
    | refl => exact Relation.EqvGen.refl _
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  have := son67_abs RZ SZ κZ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (Quotient.mk st x₀) (Quotient.mk st y) hh hk
  · exact Quotient.exact this
  all_goals
    intro z
    induction z using Quotient.inductionOn with | _ z => ?_
  · exact Quotient.sound (RR z)
  · exact Quotient.sound (SS z)
  · exact Quotient.sound (T3 z)
  · exact k1 z
  · exact k2 z
  · exact k3 z
  · exact k4 z
  · exact k5 z

namespace Son67

abbrev x0 : F₂ := FreeGroup.of 0
abbrev y0 : F₂ := FreeGroup.of 1

noncomputable def ρR : F₂ →* F₂ := FreeGroup.lift ![y0⁻¹, x0]
noncomputable def ρS : F₂ →* F₂ := FreeGroup.lift ![x0, x0 * y0]
noncomputable def ρ1 : F₂ →* F₂ := FreeGroup.lift ![x0⁻¹, y0]
noncomputable def ρ2 : F₂ →* F₂ := FreeGroup.lift ![x0, y0⁻¹]

lemma surj_of {α : F₂ →* F₂} (hx : x0 ∈ α.range) (hy : y0 ∈ α.range) :
    Function.Surjective α := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← FreeGroup.closure_range_of, Subgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact hx
  · exact hy

lemma ρR_surj : Function.Surjective ρR := surj_of ⟨y0, by simp [ρR]⟩ ⟨x0⁻¹, by simp [ρR]⟩
lemma ρS_surj : Function.Surjective ρS := surj_of ⟨x0, by simp [ρS]⟩ ⟨x0⁻¹ * y0, by simp [ρS]⟩
lemma ρ1_surj : Function.Surjective ρ1 := surj_of ⟨x0⁻¹, by simp [ρ1]⟩ ⟨y0, by simp [ρ1]⟩
lemma ρ2_surj : Function.Surjective ρ2 := surj_of ⟨x0, by simp [ρ2]⟩ ⟨y0⁻¹, by simp [ρ2]⟩

end Son67


namespace Son67

variable {G : Type} [Group G]

def preS (α : F₂ →* F₂) (hα : Function.Surjective α) (a : SurjHom G) : SurjHom G :=
  ⟨a.val.comp α, a.property.comp hα⟩

def preX (α : F₂ →* F₂) (hα : Function.Surjective α) : GenClasses G → GenClasses G :=
  Quotient.map (preS α hα) (by
    rintro a b ⟨g, hg⟩
    exact ⟨g, fun w => hg (α w)⟩)

lemma preX_comp (α β : F₂ →* F₂) (hα : Function.Surjective α) (hβ : Function.Surjective β)
    (c : GenClasses G) :
    preX α hα (preX β hβ c) = preX (β.comp α) (hβ.comp hα) c := by
  induction c using Quotient.inductionOn with | _ a => rfl

lemma preX_congr {α β : F₂ →* F₂} (hα : Function.Surjective α) (hβ : Function.Surjective β)
    (h : α = β) (c : GenClasses G) : preX α hα c = preX β hβ c := by
  subst h; rfl

lemma preX_id (c : GenClasses G) :
    preX (MonoidHom.id F₂) Function.surjective_id c = c := by
  induction c using Quotient.inductionOn with | _ a => rfl

lemma aut_preX (φ : MulAut G) (α : F₂ →* F₂) (hα : Function.Surjective α) (c : GenClasses G) :
    autOnClasses φ (preX α hα c) = preX α hα (autOnClasses φ c) := by
  induction c using Quotient.inductionOn with | _ a => rfl

lemma aut_mul (φ ψ : MulAut G) (c : GenClasses G) :
    autOnClasses (φ * ψ) c = autOnClasses φ (autOnClasses ψ c) := by
  induction c using Quotient.inductionOn with | _ a => rfl

lemma aut_one (c : GenClasses G) : autOnClasses (1 : MulAut G) c = c := by
  induction c using Quotient.inductionOn with | _ a => rfl

noncomputable def mR : GenClasses G → GenClasses G := preX ρR ρR_surj
noncomputable def mS : GenClasses G → GenClasses G := preX ρS ρS_surj
noncomputable def m1 : GenClasses G → GenClasses G := preX ρ1 ρ1_surj
noncomputable def m2 : GenClasses G → GenClasses G := preX ρ2 ρ2_surj

lemma ext_end {α β : F₂ →* F₂} (h0 : α x0 = β x0) (h1 : α y0 = β y0) : α = β := by
  apply FreeGroup.ext_hom
  intro i
  fin_cases i
  · exact h0
  · exact h1

lemma e_RR : (ρR.comp ρR) = ρ2.comp ρ1 := by
  apply ext_end <;> simp [ρR, ρ1, ρ2]

lemma e_11 : ρ1.comp ρ1 = MonoidHom.id F₂ := by
  apply ext_end <;> simp [ρ1]

lemma e_22 : ρ2.comp ρ2 = MonoidHom.id F₂ := by
  apply ext_end <;> simp [ρ2]

lemma e_SS : ρS.comp (ρ1.comp ρS) = ρ1 := by
  apply ext_end <;> simp [ρS, ρ1]

lemma e_T3 : ρS.comp (ρR.comp (ρS.comp (ρR.comp (ρS.comp ρR)))) = MonoidHom.id F₂ := by
  apply ext_end <;> simp [ρS, ρR]


section E
variable (P : Subgroup (Outer G))

def Erel (c d : GenClasses G) : Prop :=
  ∃ φ : MulAut G, (QuotientGroup.mk φ : Outer G) ∈ P ∧
    (QuotientGroup.mk φ : Outer G) * (QuotientGroup.mk φ : Outer G) = 1 ∧ autOnClasses φ c = d

lemma Erel_equiv (hc : ∀ p ∈ P, ∀ q ∈ P, p * q = q * p) : Equivalence (Erel P (G := G)) := by
  refine ⟨fun c => ⟨1, ?_, ?_, aut_one c⟩, ?_, ?_⟩
  · simpa using P.one_mem
  · simp
  · rintro c d ⟨φ, h1, h2, h3⟩
    refine ⟨φ⁻¹, ?_, ?_, ?_⟩
    · simpa using P.inv_mem h1
    · rw [QuotientGroup.mk_inv, ← mul_inv_rev, h2]; simp
    · rw [← h3, ← aut_mul]; simp [aut_one]
  · rintro c d e ⟨φ, h1, h2, h3⟩ ⟨ψ, k1, k2, k3⟩
    refine ⟨ψ * φ, ?_, ?_, ?_⟩
    · simpa using P.mul_mem k1 h1
    · rw [QuotientGroup.mk_mul]
      have hcomm := hc _ h1 _ k1
      generalize (QuotientGroup.mk φ : Outer G) = a at *
      generalize (QuotientGroup.mk ψ : Outer G) = b at *
      calc (b * a) * (b * a) = b * (a * b) * a := by group
        _ = b * (b * a) * a := by rw [hcomm]
        _ = (b * b) * (a * a) := by group
        _ = 1 := by rw [h2, k2]; simp
    · rw [aut_mul, h3, k3]

lemma Erel_cong (α : F₂ →* F₂) (hα : Function.Surjective α) {c d : GenClasses G}
    (h : Erel P c d) : Erel P (preX α hα c) (preX α hα d) := by
  obtain ⟨φ, h1, h2, h3⟩ := h
  exact ⟨φ, h1, h2, by rw [aut_preX, h3]⟩

lemma Erel_kappa (f : G →* Klein) (hf : Function.Surjective f)
    (hreg : regularOnFibers f hf P) {c d : GenClasses G} (h : Erel P c d) :
    induced f hf c = induced f hf d := by
  obtain ⟨φ, h1, h2, h3⟩ := h
  rw [← h3]; exact (hreg.1 φ h1 c).symm

lemma Erel_invol (f : G →* Klein) (hf : Function.Surjective f)
    (hreg : regularOnFibers f hf P) (α : F₂ →* F₂) (hα : Function.Surjective α)
    (hinv : α.comp α = MonoidHom.id F₂)
    (hk : ∀ c : GenClasses G, induced f hf (preX α hα c) = induced f hf c)
    (c : GenClasses G) : Erel P c (preX α hα c) := by
  have hsq : ∀ c : GenClasses G, preX α hα (preX α hα c) = c := by
    intro c
    rw [preX_comp, preX_congr _ Function.surjective_id hinv, preX_id]
  obtain ⟨p, ⟨φ, hφ, hφc⟩, -⟩ := hreg.2 c (preX α hα c) (hk c).symm
  have hp : (QuotientGroup.mk φ : Outer G) ∈ P := by rw [hφ]; exact p.2
  refine ⟨φ, hp, ?_, hφc⟩
  have h2 : autOnClasses (φ * φ) c = c := by
    rw [aut_mul, hφc, aut_preX, hφc, hsq]
  obtain ⟨p0, -, hu⟩ := hreg.2 c c rfl
  have e1 := hu 1 ⟨1, by simp, aut_one c⟩
  have e2 := hu ⟨(QuotientGroup.mk φ : Outer G) * QuotientGroup.mk φ, P.mul_mem hp hp⟩
    ⟨φ * φ, by simp, h2⟩
  have := congrArg Subtype.val (e2.trans e1.symm)
  simpa using this

end E

lemma klein_inv (g : Klein) : g⁻¹ = g := by revert g; decide

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 200000 in
lemma klein_closed : ∀ u v s t : Klein, (s = 1 ∨ s = u ∨ s = v ∨ s = u * v) →
    (t = 1 ∨ t = u ∨ t = v ∨ t = u * v) → (s * t = 1 ∨ s * t = u ∨ s * t = v ∨ s * t = u * v) := by
  decide +kernel

lemma klein_nb : ∀ u v : Klein, (∀ g : Klein, g = 1 ∨ g = u ∨ g = v ∨ g = u * v) →
    u ≠ v ∧ u ≠ 1 ∧ v ≠ 1 := by
  decide

lemma klein_basis (q : F₂ →* Klein) (hq : Function.Surjective q) :
    q x0 ≠ q y0 ∧ q x0 ≠ 1 ∧ q y0 ≠ 1 := by
  apply klein_nb
  have h4 : ∀ w : F₂, q w = 1 ∨ q w = q x0 ∨ q w = q y0 ∨ q w = q x0 * q y0 := by
    intro w
    induction w using FreeGroup.induction_on with
    | C1 => simp
    | of i => fin_cases i <;> simp
    | inv_of i ih => rw [map_inv, klein_inv]; exact ih
    | mul a b iha ihb => rw [map_mul]; exact klein_closed _ _ _ _ iha ihb
  intro g
  obtain ⟨w, rfl⟩ := hq g
  exact h4 w

section K
variable (f : G →* Klein) (hf : Function.Surjective f)

lemma kappa_mk (α : F₂ →* F₂) (hα : Function.Surjective α) (a : SurjHom G) (w : F₂) :
    (induced f hf (preX α hα (Quotient.mk (conjugationSetoid G) a))).val w = f (a.val (α w)) := rfl

lemma kappa_mk0 (a : SurjHom G) (w : F₂) :
    (induced f hf (Quotient.mk (conjugationSetoid G) a)).val w = f (a.val w) := rfl

lemma k_m1 (c : GenClasses G) : induced f hf (m1 c) = induced f hf c := by
  induction c using Quotient.inductionOn with | _ a => ?_
  apply Subtype.ext
  apply FreeGroup.ext_hom
  intro i
  fin_cases i
  · simp [m1, kappa_mk, kappa_mk0, ρ1, klein_inv]
  · simp [m1, kappa_mk, kappa_mk0, ρ1]


lemma k_m2 (c : GenClasses G) : induced f hf (m2 c) = induced f hf c := by
  induction c using Quotient.inductionOn with | _ a => ?_
  apply Subtype.ext
  apply FreeGroup.ext_hom
  intro i
  fin_cases i
  · simp [m2, kappa_mk, kappa_mk0, ρ2]
  · simp [m2, kappa_mk, kappa_mk0, ρ2, klein_inv]

lemma kappa_eq {α : F₂ →* F₂} {hα : Function.Surjective α} {a : SurjHom G}
    (h : induced f hf (preX α hα (Quotient.mk (conjugationSetoid G) a)) =
      induced f hf (Quotient.mk (conjugationSetoid G) a)) :
    f (a.val (α x0)) = f (a.val x0) ∧ f (a.val (α y0)) = f (a.val y0) :=
  ⟨congrArg (fun q : SurjHom Klein => q.val x0) h, congrArg (fun q : SurjHom Klein => q.val y0) h⟩

include hf in
lemma basis_of (a : SurjHom G) :
    f (a.val x0) ≠ f (a.val y0) ∧ f (a.val x0) ≠ 1 ∧ f (a.val y0) ≠ 1 :=
  klein_basis (f.comp a.val) (hf.comp a.property)

lemma k_R (c : GenClasses G) : induced f hf (mR c) ≠ induced f hf c := by
  induction c using Quotient.inductionOn with | _ a => ?_
  intro h
  have := kappa_eq f hf h
  have hb := basis_of f hf a
  simp [ρR, klein_inv] at this
  exact hb.1 this.1.symm

lemma k_S (c : GenClasses G) : induced f hf (mS c) ≠ induced f hf c := by
  induction c using Quotient.inductionOn with | _ a => ?_
  intro h
  have := kappa_eq f hf h
  have hb := basis_of f hf a
  simp [ρS] at this
  exact hb.2.1 this


lemma k_RS (c : GenClasses G) : induced f hf (mR (mS c)) ≠ induced f hf c := by
  induction c using Quotient.inductionOn with | _ a => ?_
  intro h
  simp only [mR, mS] at h
  erw [preX_comp] at h
  have := kappa_eq f hf h
  have hb := basis_of f hf a
  simp [ρR, ρS, klein_inv] at this
  exact hb.2.2 this.1

lemma k_SR (c : GenClasses G) : induced f hf (mS (mR c)) ≠ induced f hf c := by
  induction c using Quotient.inductionOn with | _ a => ?_
  intro h
  simp only [mR, mS] at h
  erw [preX_comp] at h
  have := kappa_eq f hf h
  have hb := basis_of f hf a
  simp [ρR, ρS, klein_inv] at this
  exact hb.2.1 this.2

lemma k_RSR (c : GenClasses G) : induced f hf (mR (mS (mR c))) ≠ induced f hf c := by
  induction c using Quotient.inductionOn with | _ a => ?_
  intro h
  simp only [mR, mS] at h
  erw [preX_comp, preX_comp] at h
  have := kappa_eq f hf h
  have hb := basis_of f hf a
  simp [ρR, ρS, klein_inv] at this
  exact hb.2.2 this

end K

section Rel
variable (P : Subgroup (Outer G)) (f : G →* Klein) (hf : Function.Surjective f)
  (hc : ∀ p ∈ P, ∀ q ∈ P, p * q = q * p) (hreg : regularOnFibers f hf P)

include hc hreg

lemma E1 (c : GenClasses G) : Erel P c (m1 c) :=
  Erel_invol P f hf hreg ρ1 ρ1_surj e_11 (k_m1 f hf) c

lemma E2 (c : GenClasses G) : Erel P c (m2 c) :=
  Erel_invol P f hf hreg ρ2 ρ2_surj e_22 (k_m2 f hf) c

lemma E_RR (c : GenClasses G) : Erel P (mR (mR c)) c := by
  have h : mR (mR c) = m1 (m2 c) := by
    simp only [mR, m1, m2]
    rw [preX_comp, preX_comp, preX_congr _ _ e_RR]
  rw [h]
  have := Erel_equiv P hc
  exact this.trans (this.symm (E1 P f hf hc hreg (m2 c))) (this.symm (E2 P f hf hc hreg c))

lemma E_SS (c : GenClasses G) : Erel P (mS (mS c)) c := by
  have h : mS (m1 (mS c)) = m1 c := by
    simp only [mS, m1]
    rw [preX_comp, preX_comp, preX_congr _ _ e_SS]
  have := Erel_equiv P hc
  have h1 : Erel P (mS (m1 (mS c))) (mS (mS c)) :=
    Erel_cong P ρS ρS_surj (this.symm (E1 P f hf hc hreg (mS c)))
  rw [h] at h1
  exact this.trans (this.symm h1) (this.symm (E1 P f hf hc hreg c))

lemma E_T3 (c : GenClasses G) : Erel P (mR (mS (mR (mS (mR (mS c)))))) c := by
  have h : mR (mS (mR (mS (mR (mS c))))) = c := by
    simp only [mR, mS]
    rw [preX_comp, preX_comp, preX_comp, preX_comp, preX_comp, preX_congr _ Function.surjective_id e_T3, preX_id]
  rw [h]
  exact (Erel_equiv P hc).refl c

end Rel

section Fin
variable {G : Type} [Group G]

lemma step_map (a b : SurjHom G)
    (h : generatorStep a b) :
    (Quotient.mk (conjugationSetoid G) b : GenClasses G) = Quotient.mk _ a ∨
    (Quotient.mk (conjugationSetoid G) b : GenClasses G) = mR (Quotient.mk _ a) ∨
    (Quotient.mk (conjugationSetoid G) b : GenClasses G) = mS (Quotient.mk _ a) := by
  rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    exact (Quotient.sound (s := conjugationSetoid G) h).symm
  · right; left
    have : b = preS ρR ρR_surj a := by
      apply Subtype.ext
      apply FreeGroup.ext_hom
      intro i
      fin_cases i
      · simp [preS, ρR, h1]
      · simp [preS, ρR, h2]
    rw [this]; rfl
  · right; right
    have : b = preS ρS ρS_surj a := by
      apply Subtype.ext
      apply FreeGroup.ext_hom
      intro i
      fin_cases i
      · simp [preS, ρS, h1]
      · simp [preS, ρS, h1, h2]
    rw [this]; rfl

end Fin

section Final
variable {G : Type} [Group G]

lemma eqvgen_map (hgen : ∀ a b : SurjHom G, Relation.EqvGen generatorStep a b)
    (a b : SurjHom G) :
    Relation.EqvGen (fun u v : GenClasses G => v = u ∨ v = mR u ∨ v = mS u)
      (Quotient.mk (conjugationSetoid G) a) (Quotient.mk (conjugationSetoid G) b) := by
  have := hgen a b
  induction this with
  | rel u v huv =>
    exact Relation.EqvGen.rel _ _ (step_map u v huv)
  | refl => exact Relation.EqvGen.refl _
  | symm u v _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans u v w _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

lemma exp_two (P : Subgroup (Outer G)) (f : G →* Klein) (hf : Function.Surjective f)
    (hc : ∀ p ∈ P, ∀ q ∈ P, p * q = q * p) (hreg : regularOnFibers f hf P)
    (hgen : ∀ a b : SurjHom G, Relation.EqvGen generatorStep a b)
    (c : GenClasses G) (p : Outer G) (hp : p ∈ P) : p * p = 1 := by
  obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective p
  set d := autOnClasses φ c with hd
  have hfib : induced f hf d = induced f hf c := hreg.1 φ hp c
  obtain ⟨a, rfl⟩ := Quotient.exists_rep c
  obtain ⟨b, hb⟩ := Quotient.exists_rep d
  have hEG := eqvgen_map hgen a b
  have hE : Erel P d (Quotient.mk (conjugationSetoid G) a) := by
    rw [← hb] at hfib ⊢
    refine son67_abs2 (Erel P) (Erel_equiv P hc) mR mS (induced f hf)
      (fun x y h => Erel_cong P ρR ρR_surj h) (fun x y h => Erel_cong P ρS ρS_surj h)
      (fun x y h => Erel_kappa P f hf hreg h)
      (E_RR P f hf hc hreg) (E_SS P f hf hc hreg) (E_T3 P f hf hc hreg)
      (k_R f hf) (k_S f hf) (k_RS f hf) (k_SR f hf) (k_RSR f hf) _ _ ?_ hfib
    exact hEG
  have hE' := (Erel_equiv P hc).symm hE
  obtain ⟨ψ, h1, h2, h3⟩ := hE'
  obtain ⟨p0, -, hu⟩ := hreg.2 (Quotient.mk (conjugationSetoid G) a) d hfib.symm
  have e1 := hu ⟨(QuotientGroup.mk φ : Outer G), hp⟩ ⟨φ, rfl, rfl⟩
  have e2 := hu ⟨(QuotientGroup.mk ψ : Outer G), h1⟩ ⟨ψ, rfl, h3⟩
  have := congrArg Subtype.val (e1.trans e2.symm)
  simp only at this
  rw [this]; exact h2

end Final

lemma klein_surj_hom : ∃ q : SurjHom Klein, True := by
  let u : Klein := Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2))
  let v : Klein := Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 2))
  have h4 : ∀ g : Klein, g = 1 ∨ g = u ∨ g = v ∨ g = u * v := by decide
  refine ⟨⟨FreeGroup.lift ![u, v], ?_⟩, trivial⟩
  intro g
  rcases h4 g with rfl | rfl | rfl | rfl
  · exact ⟨1, by simp⟩
  · exact ⟨x0, by simp [x0]⟩
  · exact ⟨y0, by simp [y0]⟩
  · exact ⟨x0 * y0, by simp [x0, y0]⟩

end Son67

open Son67 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_256078.main) := by
  rintro ⟨G, _, _, n, hn0, hn1, hn2, hn4, hn8, f, hf, hsurj, hcard, ⟨P, ⟨e⟩, hreg⟩, hgen⟩
  have hc : ∀ p ∈ P, ∀ q ∈ P, p * q = q * p := by
    intro p hp q hq
    apply congrArg Subtype.val (e.injective ?_ : (⟨p, hp⟩ : P) * ⟨q, hq⟩ = ⟨q, hq⟩ * ⟨p, hp⟩)
    rw [map_mul, map_mul, mul_comm]
  obtain ⟨q0, -⟩ := klein_surj_hom
  obtain ⟨c, -⟩ := hsurj q0
  have key := exp_two P f hf hc hreg hgen c
  have h1 := key (e.symm (Multiplicative.ofAdd ((1 : ZMod n), (0 : ZMod n)))).1
    (e.symm (Multiplicative.ofAdd ((1 : ZMod n), (0 : ZMod n)))).2
  have h2 : e.symm (Multiplicative.ofAdd ((1 : ZMod n), (0 : ZMod n))) *
      e.symm (Multiplicative.ofAdd ((1 : ZMod n), (0 : ZMod n))) = 1 := Subtype.ext h1
  have h3 := congrArg e h2
  rw [map_mul, map_one, MulEquiv.apply_symm_apply] at h3
  have h4 := congrArg Multiplicative.toAdd h3
  simp at h4
  have h5 : ((2 : ℕ) : ZMod n) = 0 := by
    have : (1 : ZMod n) + 1 = 0 := h4
    simpa [one_add_one_eq_two] using this
  rw [ZMod.natCast_eq_zero_iff] at h5
  have := Nat.le_of_dvd (by norm_num) h5
  omega
