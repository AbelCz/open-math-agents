import OMAStatements.S_mo_264320

-- Problem: Number of Gauss chords (except not :-)
-- Upstream: formal-conjectures statements/mo-264320.lean:0 (declaration OMA.S_mo_264320.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)

open OMA.S_mo_264320
open scoped Classical
noncomputable section

namespace SON2
open scoped Pointwise

lemma ends_apply {n : ℕ} (e : Chord n) (v : V n) : (ends e) v = if v ∈ e.val then 1 else 0 := by
  simp [ends, Finsupp.finsetSum_apply, Finsupp.single_apply]

lemma sum_ends_apply {n : ℕ} (D : Finset (Chord n)) (v : V n) :
    (∑ e ∈ D, ends e) v = (D.filter (fun e => v ∈ e.val)).card := by
  rw [Finsupp.finsetSum_apply]
  simp only [ends_apply]
  rw [Finset.sum_boole]; simp

lemma allOnce_apply (n : ℕ) (v : V n) : allOnce n v = 1 := by
  simp [allOnce, Finsupp.finsetSum_apply, Finsupp.single_apply]

lemma mem_edgeOrbit {n : ℕ} (g : G n) (e e' : Chord n) :
    e' ∈ edgeOrbit g e ↔ e' ∈ MulAction.orbit (Subgroup.zpowers g) e := by
  simp [edgeOrbit]

variable {n : ℕ} (g : G n)

lemma self_mem_orb (e : Chord n) : e ∈ edgeOrbit g e := by
  rw [mem_edgeOrbit]; exact MulAction.mem_orbit_self e

lemma smul_mem_orb (e e' : Chord n) (h : e' ∈ edgeOrbit g e) : g • e' ∈ edgeOrbit g e := by
  rw [mem_edgeOrbit, MulAction.mem_orbit_iff] at *
  obtain ⟨h, rfl⟩ := h
  exact ⟨⟨g, Subgroup.mem_zpowers g⟩ * h, by
    show ((g * (h : G n) : G n)) • e = g • ((h : G n) • e)
    rw [mul_smul]⟩

lemma orb_eq_or_disj (e e' : Chord n) :
    edgeOrbit g e = edgeOrbit g e' ∨ Disjoint (edgeOrbit g e) (edgeOrbit g e') := by
  by_cases h : Disjoint (edgeOrbit g e) (edgeOrbit g e')
  · exact Or.inr h
  · left
    rw [Finset.not_disjoint_iff] at h
    obtain ⟨x, hx, hx'⟩ := h
    rw [mem_edgeOrbit] at hx hx'
    have h1 : MulAction.orbit (Subgroup.zpowers g) e = MulAction.orbit (Subgroup.zpowers g) e' := by
      have a1 : MulAction.orbit (Subgroup.zpowers g) x = MulAction.orbit (Subgroup.zpowers g) e :=
        MulAction.orbit_eq_iff.2 (by simpa using hx)
      have a2 : MulAction.orbit (Subgroup.zpowers g) x = MulAction.orbit (Subgroup.zpowers g) e' :=
        MulAction.orbit_eq_iff.2 (by simpa using hx')
      rw [← a1, ← a2]
    ext y; rw [mem_edgeOrbit, mem_edgeOrbit, h1]

lemma orb_subset_of_inv (D : Finset (Chord n)) (hD : g • D = D) (e : Chord n) (he : e ∈ D) :
    edgeOrbit g e ⊆ D := by
  intro y hy
  rw [mem_edgeOrbit, MulAction.mem_orbit_iff] at hy
  obtain ⟨h, rfl⟩ := hy
  have hst : (h : G n) ∈ MulAction.stabilizer (G n) D := by
    have : Subgroup.zpowers g ≤ MulAction.stabilizer (G n) D := by
      rw [Subgroup.zpowers_le]; exact (MulAction.mem_stabilizer_iff).2 hD
    exact this h.2
  have h2 : (h : G n) • D = D := MulAction.mem_stabilizer_iff.1 hst
  have : (h : G n) • e ∈ (h : G n) • D := Finset.smul_mem_smul_finset he
  rw [h2] at this
  exact this

lemma disj_orbits (O O' : Finset (Chord n)) (h : O ∈ edgeOrbits g) (h' : O' ∈ edgeOrbits g) (hne : O ≠ O') :
    Disjoint O O' := by
  obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 h
  obtain ⟨e', -, rfl⟩ := Finset.mem_image.1 h'
  exact (orb_eq_or_disj g e e').resolve_left hne

lemma orb_mem_edgeOrbits (e : Chord n) : edgeOrbit g e ∈ edgeOrbits g :=
  Finset.mem_image.2 ⟨e, Finset.mem_univ _, rfl⟩

lemma U_inv (t : Finset (Finset (Chord n))) (ht : t ⊆ edgeOrbits g) :
    g • t.biUnion id = t.biUnion id := by
  have hsub : g • t.biUnion id ⊆ t.biUnion id := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_smul_finset.1 hx
    obtain ⟨O, hO, hyO⟩ := Finset.mem_biUnion.1 hy
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 (ht hO)
    exact Finset.mem_biUnion.2 ⟨_, hO, smul_mem_orb g e y hyO⟩
  exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_smul_finset])

lemma sum_U (t : Finset (Finset (Chord n))) (ht : t ⊆ edgeOrbits g) :
    ∑ O ∈ t, ∑ e ∈ O, ends e = ∑ e ∈ t.biUnion id, ends e := by
  rw [Finset.sum_biUnion]
  · rfl
  · intro O hO O' hO' hne
    exact disj_orbits g O O' (ht hO) (ht hO') hne

lemma U_inj (t t' : Finset (Finset (Chord n))) (ht : t ⊆ edgeOrbits g) (ht' : t' ⊆ edgeOrbits g)
    (h : t.biUnion id = t'.biUnion id) : t = t' := by
  have key : ∀ t t' : Finset (Finset (Chord n)), t ⊆ edgeOrbits g → t' ⊆ edgeOrbits g →
      t.biUnion id = t'.biUnion id → t ⊆ t' := by
    intro t t' ht ht' h O hO
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 (ht hO)
    have he : e ∈ t.biUnion id := Finset.mem_biUnion.2 ⟨_, hO, self_mem_orb g e⟩
    rw [h] at he
    obtain ⟨O', hO', heO'⟩ := Finset.mem_biUnion.1 he
    obtain ⟨e', -, rfl⟩ := Finset.mem_image.1 (ht' hO')
    have : edgeOrbit g e = edgeOrbit g e' := by
      rcases orb_eq_or_disj g e e' with h | h
      · exact h
      · exact (Finset.disjoint_left.1 h (self_mem_orb g e) heO').elim
    rw [this]; exact hO'
  exact Finset.Subset.antisymm (key t t' ht ht' h) (key t' t ht' ht h.symm)

lemma cover_iff (D : Finset (Chord n)) :
    ∑ e ∈ D, ends e = allOnce n ↔ ∀ v : V n, ∃! e : Chord n, e ∈ D ∧ v ∈ e.val := by
  rw [Finsupp.ext_iff]
  apply forall_congr'
  intro v
  rw [sum_ends_apply, allOnce_apply, Finset.card_eq_one]
  constructor
  · rintro ⟨a, ha⟩
    have : a ∈ D.filter (fun e => v ∈ e.val) := by rw [ha]; simp
    rw [Finset.mem_filter] at this
    refine ⟨a, this, fun y hy => ?_⟩
    have : y ∈ D.filter (fun e => v ∈ e.val) := Finset.mem_filter.2 hy
    rw [ha] at this; simpa using this
  · rintro ⟨a, ha, hu⟩
    refine ⟨a, ?_⟩
    ext y
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · intro hy; exact hu y hy
    · rintro rfl; exact ha

def Fset : Finset (Finset (Finset (Chord n))) :=
  (edgeOrbits g).powerset.filter (fun t => ∑ O ∈ t, ∑ e ∈ O, ends e = allOnce n)

lemma card_fixed :
    Nat.card (MulAction.fixedBy (Diagram n) g) = (Fset g).card := by
  let P : Finset (Chord n) → Prop := fun D => (∀ v : V n, ∃! e : Chord n, e ∈ D ∧ v ∈ e.val) ∧ g • D = D
  have e1 : MulAction.fixedBy (Diagram n) g ≃ {D : Finset (Chord n) // P D} :=
    { toFun := fun x => ⟨x.1.1, x.1.2, congrArg Subtype.val (MulAction.mem_fixedBy.1 x.2)⟩
      invFun := fun D => ⟨⟨D.1, D.2.1⟩, MulAction.mem_fixedBy.2 (Subtype.ext D.2.2)⟩
      left_inv := fun x => rfl
      right_inv := fun D => rfl }
  have hF : ∀ t ∈ Fset g, t ⊆ edgeOrbits g ∧ ∑ O ∈ t, ∑ e ∈ O, ends e = allOnce n := by
    intro t ht
    simp only [Fset, Finset.mem_filter, Finset.mem_powerset] at ht
    exact ht
  let Φ : {t // t ∈ Fset g} → {D : Finset (Chord n) // P D} := fun t =>
    ⟨t.1.biUnion id, by
      obtain ⟨h1, h2⟩ := hF t.1 t.2
      refine ⟨(cover_iff _).1 ?_, U_inv g _ h1⟩
      rw [← sum_U g _ h1]; exact h2⟩
  have hΦ : Function.Bijective Φ := by
    constructor
    · intro t t' h
      apply Subtype.ext
      exact U_inj g _ _ (hF t.1 t.2).1 (hF t'.1 t'.2).1 (congrArg Subtype.val h)
    · intro D
      have hsub : (edgeOrbits g).filter (· ⊆ D.1) ⊆ edgeOrbits g := Finset.filter_subset _ _
      have hU : ((edgeOrbits g).filter (· ⊆ D.1)).biUnion id = D.1 := by
        ext e
        constructor
        · intro he
          obtain ⟨O, hO, heO⟩ := Finset.mem_biUnion.1 he
          exact (Finset.mem_filter.1 hO).2 heO
        · intro he
          exact Finset.mem_biUnion.2 ⟨edgeOrbit g e, Finset.mem_filter.2
            ⟨orb_mem_edgeOrbits g e, orb_subset_of_inv g D.1 D.2.2 e he⟩, self_mem_orb g e⟩
      have hmem : (edgeOrbits g).filter (· ⊆ D.1) ∈ Fset g := by
        simp only [Fset, Finset.mem_filter, Finset.mem_powerset]
        refine ⟨hsub, ?_⟩
        rw [sum_U g _ hsub, hU]
        exact (cover_iff _).2 D.2.1
      exact ⟨⟨_, hmem⟩, Subtype.ext hU⟩
  rw [Nat.card_congr (e1.trans (Equiv.ofBijective Φ hΦ).symm), Nat.card_eq_fintype_card, Fintype.card_coe]

lemma coeff_eq : fixedCoefficient g = (Fset g).card := by
  unfold fixedCoefficient
  rw [Finset.prod_one_add]
  simp_rw [← MvPolynomial.monomial_sum_one]
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_boole, Fset]
  simp

end SON2

open scoped Pointwise in
theorem main_aux (n : ℕ) :
    Nat.card (Quotient (MulAction.orbitRel (G n) (Diagram n))) =
    (∑ g : G n, fixedCoefficient g) / (2 * size n) := by
  haveI : NeZero (size n) := ⟨by unfold size; omega⟩
  haveI : Finite (Diagram n) := by
    unfold Diagram diagrams
    infer_instance
  haveI : Fintype (Diagram n) := Fintype.ofFinite _
  haveI : ∀ g : G n, Fintype (MulAction.fixedBy (Diagram n) g) := fun g => Fintype.ofFinite _
  haveI : Fintype (Quotient (MulAction.orbitRel (G n) (Diagram n))) := Fintype.ofFinite _
  have hB := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (G n) (Diagram n)
  have hcard : Fintype.card (G n) = 2 * size n := DihedralGroup.card
  have hsum : ∑ g : G n, fixedCoefficient g = ∑ g : G n, Fintype.card (MulAction.fixedBy (Diagram n) g) := by
    apply Finset.sum_congr rfl
    intro g _
    rw [SON2.coeff_eq, ← SON2.card_fixed, Nat.card_eq_fintype_card]
  rw [hsum, hB, hcard, Nat.card_eq_fintype_card]
  exact (Nat.mul_div_cancel _ (by unfold size; omega)).symm

theorem OMA.solution : type_of% @OMA.S_mo_264320.main := by
  intro n
  exact main_aux n

end
