import OMAStatements.S_mo_455832
import Mathlib

open OMA.S_mo_455832

lemma coeff_formula {R : Type*} [CommRing R] (n : ℕ) (c : R) (a : Fin n → R) (i : Fin (n + 1)) :
    (Polynomial.C c * ∏ j, (Polynomial.X - Polynomial.C (a j))).coeff i
      = c * ((-1) ^ (n - (i : ℕ)) * (Finset.univ.val.map a).esymm (n - (i : ℕ))) := by
  rw [Polynomial.coeff_C_mul]
  congr 1
  have hcard : Multiset.card (Finset.univ.val.map a) = n := by simp
  have := Multiset.prod_X_sub_C_coeff (Finset.univ.val.map a) (k := (i : ℕ))
    (by rw [hcard]; omega)
  rw [hcard] at this
  rw [← this, Finset.prod_eq_multiset_prod, Multiset.map_map]
  rfl

noncomputable def Phi (K : Type*) [Field K] (n : ℕ) (i : Fin (n + 1)) :
    MvPolynomial (Option (Fin n)) K :=
  MvPolynomial.X none * (MvPolynomial.C ((-1) ^ (n - (i : ℕ))) *
    MvPolynomial.rename some (MvPolynomial.esymm (Fin n) K (n - (i : ℕ))))

lemma aeval_Phi {K : Type*} [Field K] {R : Type*} [CommRing R] [Algebra K R] (n : ℕ)
    (x : Option (Fin n) → R) (i : Fin (n + 1)) :
    MvPolynomial.aeval x (Phi K n i) = x none * ((-1) ^ (n - (i : ℕ)) *
      (Finset.univ.val.map (fun j => x (some j))).esymm (n - (i : ℕ))) := by
  unfold Phi
  rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C, MvPolynomial.aeval_rename,
    MvPolynomial.aeval_esymm_eq_multiset_esymm]
  simp

lemma split_mem (K : Type*) [Field K] (n : ℕ) (G : Subgroup (Equiv.Perm (Fin n))) (c : K)
    (hc : c ≠ 0) (a : Fin n → K) (ha : Function.Injective a) :
    (Polynomial.C c * ∏ j, (Polynomial.X - Polynomial.C (a j))) ∈ E K n G := by
  set q : Polynomial K := ∏ j, (Polynomial.X - Polynomial.C (a j)) with hq
  have hmonic : q.Monic := Polynomial.monic_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C _)
  have hqdeg : q.natDegree = n := by
    rw [hq, Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C _)]
    simp
  have hqsep : q.Separable := Polynomial.separable_prod_X_sub_C_iff.2 ha
  set p : Polynomial K := Polynomial.C c * q with hp
  have hp0 : p ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.2 hc) hmonic.ne_zero
  refine ⟨?_, ?_, ?_⟩
  · rw [hp, Polynomial.natDegree_C_mul hc, hqdeg]
  · rw [hp]
    exact Polynomial.Separable.unit_mul (Polynomial.isUnit_C.2 hc.isUnit) hqsep
  · have hroot : ∀ y : p.SplittingField,
        y ∈ p.rootSet p.SplittingField ↔ ∃ i, y = algebraMap K p.SplittingField (a i) := by
      intro y
      rw [Polynomial.mem_rootSet]
      have hev : Polynomial.aeval y p = algebraMap K p.SplittingField c *
          ∏ j, (y - algebraMap K p.SplittingField (a j)) := by
        show Polynomial.aeval y (Polynomial.C c * ∏ j, (Polynomial.X - Polynomial.C (a j))) = _
        simp [map_prod]
      have hc' : algebraMap K p.SplittingField c ≠ 0 := by
        simpa using hc
      constructor
      · rintro ⟨_, h0⟩
        rw [hev] at h0
        rcases mul_eq_zero.1 h0 with h | h
        · exact absurd h hc'
        · obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.1 h
          exact ⟨j, sub_eq_zero.1 hj⟩
      · rintro ⟨i, rfl⟩
        refine ⟨hp0, ?_⟩
        rw [hev]
        apply mul_eq_zero_of_right
        exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
    let r0 : Fin n → p.rootSet p.SplittingField :=
      fun i => ⟨algebraMap K p.SplittingField (a i), (hroot _).2 ⟨i, rfl⟩⟩
    have hbij : Function.Bijective r0 := by
      constructor
      · intro i j hij
        have := congrArg Subtype.val hij
        exact ha ((algebraMap K p.SplittingField).injective this)
      · rintro ⟨y, hy⟩
        obtain ⟨i, hi⟩ := (hroot y).1 hy
        exact ⟨i, Subtype.ext hi.symm⟩
    refine ⟨Equiv.ofBijective r0 hbij, fun σ => ⟨1, G.one_mem, fun i => ?_⟩⟩
    show σ (algebraMap K p.SplittingField (a i)) = _
    exact (σ.commutes (a i)).trans rfl

lemma aeval_H {K : Type*} [Field K] {R : Type*} [CommRing R] [Algebra K R] (n : ℕ)
    (F : MvPolynomial (Fin (n + 1)) K) (x : Option (Fin n) → R) :
    MvPolynomial.aeval x (MvPolynomial.bind₁ (Phi K n) F)
      = MvPolynomial.aeval (fun i => MvPolynomial.aeval x (Phi K n i)) F :=
  MvPolynomial.aeval_bind₁ _ _ _

lemma split_cond {K : Type*} [Field K] {R : Type*} [Field R] [Algebra K R] [IsAlgClosed R] (n : ℕ)
    (v : Fin (n + 1) → R) (hv : v (Fin.last n) ≠ 0) :
    ∃ x : Option (Fin n) → R, ∀ i, MvPolynomial.aeval x (Phi K n i) = v i := by
  set q : Polynomial R := ∑ i : Fin (n + 1), Polynomial.C (v i) * Polynomial.X ^ (i : ℕ) with hq
  have hcoeff : ∀ i : Fin (n + 1), q.coeff (i : ℕ) = v i := by
    intro i
    rw [hq, Polynomial.finset_sum_coeff]
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Fin.val_inj]
  have hdeg : q.natDegree = n := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · have := Polynomial.degree_sum_fin_lt v
      exact Nat.lt_succ_iff.1 (Polynomial.natDegree_lt_iff_degree_lt (by
        intro h0
        have h1 := hcoeff (Fin.last n)
        rw [h0] at h1
        simp at h1
        exact hv h1.symm) |>.2 this)
    · have := hcoeff (Fin.last n)
      simp only [Fin.val_last] at this
      rw [this]; exact hv
  have hcard' : Multiset.card q.roots = q.natDegree :=
    Polynomial.splits_iff_card_roots.1 (IsAlgClosed.splits q)
  have hsplit := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard'
  have hcard : Multiset.card q.roots = n := by rw [hcard', hdeg]
  have hlead : q.leadingCoeff = v (Fin.last n) := by
    rw [Polynomial.leadingCoeff, hdeg]
    have := hcoeff (Fin.last n)
    simpa using this
  obtain ⟨l, hl⟩ := Quotient.exists_rep q.roots
  have hlen : l.length = n := by
    have := hcard
    rw [← hl] at this
    simpa using this
  let a : Fin n → R := fun j => l[j.1]'(by rw [hlen]; exact j.2)
  have ha : Finset.univ.val.map a = q.roots := by
    rw [Fin.univ_val_map, ← hl]
    congr 1
    apply List.ext_getElem
    · simp [hlen]
    · intro i h1 h2
      simp [a]
  have hq2 : q = Polynomial.C (v (Fin.last n)) * ∏ j, (Polynomial.X - Polynomial.C (a j)) := by
    rw [← hlead]
    conv_lhs => rw [← hsplit]
    rw [Finset.prod_eq_multiset_prod, ← ha, Multiset.map_map]
    rfl
  refine ⟨fun o => o.elim (v (Fin.last n)) a, fun i => ?_⟩
  rw [aeval_Phi]
  have hc := coeff_formula n (v (Fin.last n)) a i
  rw [← hq2, hcoeff i] at hc
  rw [hc]
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_455832.main := by
  intro K _ _ n G F hF
  classical
  set H : MvPolynomial (Option (Fin n)) K := MvPolynomial.bind₁ (Phi K n) F with hH
  -- H = 0
  have hH0 : H = 0 := by
    set P : MvPolynomial (Option (Fin n)) K :=
      MvPolynomial.X none * ∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≠ p.2),
        (MvPolynomial.X (some p.1) - MvPolynomial.X (some p.2)) with hP
    have hPeval : ∀ x : Option (Fin n) → K, MvPolynomial.eval x P =
        x none * ∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≠ p.2),
          (x (some p.1) - x (some p.2)) := by
      intro x
      simp [hP, map_prod]
    have hP0 : P ≠ 0 := by
      intro h0
      let emb := Infinite.natEmbedding K
      let x0 : Option (Fin n) → K := fun o => o.elim 1 (fun j => emb j.1)
      have := hPeval x0
      rw [h0, map_zero] at this
      have hne : x0 none * ∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≠ p.2),
          (x0 (some p.1) - x0 (some p.2)) ≠ 0 := by
        apply mul_ne_zero one_ne_zero
        rw [Finset.prod_ne_zero_iff]
        intro p hp
        have hp' := (Finset.mem_filter.1 hp).2
        simp only [x0, Option.elim]
        intro h
        apply hp'
        exact Fin.ext (emb.injective (sub_eq_zero.1 h))
      exact hne this.symm
    have hmul : H * P = 0 := by
      refine MvPolynomial.funext (fun x => ?_)
      rw [map_mul, map_zero, hPeval]
      by_cases h1 : x none = 0
      · rw [h1]; simp
      by_cases h2 : Function.Injective (fun j => x (some j))
      · have hev : MvPolynomial.eval x H = 0 := by
          have hmem := split_mem K n G (x none) h1 (fun j => x (some j)) h2
          have := hF _ hmem
          have e1 : MvPolynomial.eval x H
              = MvPolynomial.eval (fun i : Fin (n + 1) =>
                  (Polynomial.C (x none) * ∏ j, (Polynomial.X - Polynomial.C (x (some j)))).coeff (i : ℕ)) F := by
            have := aeval_H n F x
            rw [hH]
            show MvPolynomial.aeval x (MvPolynomial.bind₁ (Phi K n) F) = _
            rw [this]
            show MvPolynomial.eval (fun i => MvPolynomial.aeval x (Phi K n i)) F = _
            have hfun : (fun i => MvPolynomial.aeval x (Phi K n i)) =
                (fun i : Fin (n + 1) => (Polynomial.C (x none) *
                  ∏ j, (Polynomial.X - Polynomial.C (x (some j)))).coeff (i : ℕ)) := by
              funext i
              rw [aeval_Phi, coeff_formula]
            rw [hfun]
          rw [e1]; exact this
        rw [hev, zero_mul]
      · have : ∃ i j : Fin n, i ≠ j ∧ x (some i) = x (some j) := by
          by_contra hcon
          push Not at hcon
          exact h2 (fun i j hij => by_contra fun hne => hcon i j hne hij)
        obtain ⟨i, j, hij, hx⟩ := this
        have : ∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≠ p.2),
            (x (some p.1) - x (some p.2)) = 0 := by
          apply Finset.prod_eq_zero (i := (i, j))
          · simp [hij]
          · simp [hx]
        rw [this]; simp
    exact (mul_eq_zero.1 hmul).resolve_right hP0
  -- over the algebraic closure
  let L := AlgebraicClosure K
  have hLinf : Infinite L := Infinite.of_injective (algebraMap K L) (algebraMap K L).injective
  have hvan : ∀ v : Fin (n + 1) → L, v (Fin.last n) ≠ 0 → MvPolynomial.aeval v F = 0 := by
    intro v hv
    obtain ⟨x, hx⟩ := split_cond (K := K) n v hv
    have h1 := aeval_H n F x
    rw [← hH, hH0, map_zero] at h1
    have : (fun i => MvPolynomial.aeval x (Phi K n i)) = v := funext hx
    rw [this] at h1
    exact h1.symm
  set FL : MvPolynomial (Fin (n + 1)) L := MvPolynomial.map (algebraMap K L) F with hFL
  have hFL0 : FL = 0 := by
    have hmul : FL * MvPolynomial.X (Fin.last n) = 0 := by
      refine MvPolynomial.funext (fun v => ?_)
      rw [map_mul, map_zero, MvPolynomial.eval_X]
      by_cases h : v (Fin.last n) = 0
      · rw [h, mul_zero]
      · have := hvan v h
        have e : MvPolynomial.eval v FL = MvPolynomial.aeval v F := by
          rw [hFL, MvPolynomial.eval_map]
          rfl
        rw [e, this, zero_mul]
    exact (mul_eq_zero.1 hmul).resolve_right (MvPolynomial.X_ne_zero _)
  have : MvPolynomial.map (algebraMap K L) F = MvPolynomial.map (algebraMap K L) 0 := by
    rw [map_zero]; exact hFL0
  exact MvPolynomial.map_injective _ (algebraMap K L).injective this
