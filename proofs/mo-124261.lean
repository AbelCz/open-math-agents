import OMAStatements.S_mo_124261

open OMA.S_mo_124261

lemma flip_factor {n r : ℕ} (R : Fin r → Word n) (p : Factor n r) :
    factor R (p.1, p.2.1, !p.2.2) = (factor R p)⁻¹ := by
  obtain ⟨w, j, b⟩ := p
  cases b <;> simp [factor, mul_assoc]

lemma conj_factor {n r : ℕ} (R : Fin r → Word n) (g : FreeGroup (Fin n)) (p : Factor n r) :
    factor R (g.toWord ++ p.1, p.2) = g * factor R p * g⁻¹ := by
  obtain ⟨w, j, b⟩ := p
  have hg : FreeGroup.mk g.toWord = g := FreeGroup.mk_toWord
  simp only [factor]
  rw [← FreeGroup.mul_mk, hg, mul_inv_rev]
  generalize (if b then FreeGroup.mk (R j) else (FreeGroup.mk (R j))⁻¹) = X
  generalize FreeGroup.mk w = A
  group

def facSub {n r : ℕ} (R : Fin r → Word n) : Subgroup (FreeGroup (Fin n)) where
  carrier := {x | ∃ cert : List (Factor n r), (cert.map (factor R)).prod = x}
  one_mem' := ⟨[], by simp⟩
  mul_mem' := by
    rintro a b ⟨c1, rfl⟩ ⟨c2, rfl⟩
    exact ⟨c1 ++ c2, by simp⟩
  inv_mem' := by
    rintro a ⟨c, rfl⟩
    refine ⟨(c.map (fun p => (p.1, p.2.1, !p.2.2))).reverse, ?_⟩
    simp only [List.map_reverse, List.map_map, Function.comp_def, flip_factor]
    rw [List.prod_inv_reverse]
    simp [List.map_map, Function.comp_def]

instance facSub_normal {n r : ℕ} (R : Fin r → Word n) : (facSub R).Normal where
  conj_mem := by
    rintro x ⟨c, rfl⟩ g
    refine ⟨c.map (fun p => (g.toWord ++ p.1, p.2)), ?_⟩
    induction c with
    | nil => simp
    | cons p c ih =>
      simp only [List.map_cons, List.prod_cons, List.map_map, Function.comp_def] at ih ⊢
      rw [conj_factor, ih]
      group

lemma rels_sub {n r : ℕ} (R : Fin r → Word n) : Subgroup.normalClosure (rels R) ≤ facSub R := by
  apply Subgroup.normalClosure_le_normal
  rintro x ⟨j, rfl⟩
  refine ⟨[([], j, true)], ?_⟩
  simp [factor]

lemma fac_mem {n r : ℕ} (R : Fin r → Word n) (cert : List (Factor n r)) :
    (cert.map (factor R)).prod ∈ Subgroup.normalClosure (rels R) := by
  apply Subgroup.list_prod_mem
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨p, -, rfl⟩ := hx
  obtain ⟨w, j, b⟩ := p
  have hr : FreeGroup.mk (R j) ∈ Subgroup.normalClosure (rels R) :=
    Subgroup.subset_normalClosure ⟨j, rfl⟩
  have : (if b then FreeGroup.mk (R j) else (FreeGroup.mk (R j))⁻¹) ∈
      Subgroup.normalClosure (rels R) := by
    cases b
    · simpa using (Subgroup.inv_mem _ hr)
    · simpa using hr
  have h2 := (Subgroup.normalClosure_normal (s := rels R)).conj_mem _ this (FreeGroup.mk w)
  simpa [factor] using h2

theorem OMA.solution : type_of% @OMA.S_mo_124261.main := by
  intro n r R forward φ hφ i
  have hmk : ∀ g : FreeGroup (Fin n), φ (PresentedGroup.mk (rels R) g) =
      PresentedGroup.mk (rels R) (FreeGroup.lift (fun j => FreeGroup.mk (forward j)) g) := by
    intro g
    induction g using FreeGroup.induction_on with
    | C1 => simp
    | of j =>
      rw [FreeGroup.lift_apply_of]
      exact hφ j
    | inv_of j ih => simp only [map_inv, ih]
    | mul a b ha hb => simp [map_mul, ha, hb]
  constructor
  · obtain ⟨y, hy⟩ := φ.surjective (PresentedGroup.of i)
    obtain ⟨g, rfl⟩ := PresentedGroup.mk_surjective (rels R) y
    rw [hmk] at hy
    have hN : FreeGroup.lift (fun j => FreeGroup.mk (forward j)) g * (FreeGroup.of i)⁻¹ ∈
        Subgroup.normalClosure (rels R) := by
      rw [← PresentedGroup.mk_eq_one_iff, map_mul, map_inv]
      have : PresentedGroup.mk (rels R) (FreeGroup.of i) = PresentedGroup.of i := rfl
      rw [hy, this, mul_inv_cancel]
    obtain ⟨cert, hc⟩ := rels_sub R hN
    refine ⟨Encodable.encode (g.toWord, cert), ?_⟩
    simp only [candidate, Encodable.encodek]
    rw [FreeGroup.mk_toWord, if_pos hc.symm]
    rfl
  · intro k w hw
    simp only [candidate] at hw
    cases hd : (Encodable.decode k : Option (Word n × List (Factor n r))) with
    | none => rw [hd] at hw; simp at hw
    | some wc =>
      obtain ⟨w', cert⟩ := wc
      rw [hd] at hw
      simp only at hw
      split_ifs at hw with hc
      · have hw' : w' = w := Option.some.inj hw
        subst hw'
        have hN := fac_mem R cert
        rw [← hc] at hN
        rw [PresentedGroup.mk_eq_one_iff.symm, map_mul, map_inv] at hN
        have h1 : PresentedGroup.mk (rels R) (FreeGroup.lift (fun j => FreeGroup.mk (forward j))
            (FreeGroup.mk w')) = PresentedGroup.of i := by
          have : PresentedGroup.mk (rels R) (FreeGroup.of i) = PresentedGroup.of i := rfl
          rw [← this]
          exact eq_of_mul_inv_eq_one hN
        rw [← hmk] at h1
        exact (φ.symm_apply_eq.mpr h1.symm).symm
