import OMAStatements.S_mo_397393

open OMA.S_mo_397393

lemma son52_cube {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (A : Matrix.SpecialLinearGroup (Fin 2) K) :
    A ^ 3 = 1 ↔ (A = 1 ∨ A.1 0 0 + A.1 1 1 = -1) := by
  have hdet : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by
    have := A.2
    rw [Matrix.det_fin_two] at this; exact this
  set a := A.1 0 0 with ha
  set b := A.1 0 1 with hb
  set c := A.1 1 0 with hc
  set d := A.1 1 1 with hd
  have hcube : (A ^ 3).1 = A.1 * A.1 * A.1 := by simp [pow_succ]
  have hent : ∀ i j, (A ^ 3).1 i j = (A.1 * A.1 * A.1) i j := fun i j => by rw [hcube]
  have e00 : (A ^ 3).1 0 0 = a * (a * a + b * c) + b * (c * a + d * c) := by
    rw [hent]; simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb, hc, hd]; ring
  have e01 : (A ^ 3).1 0 1 = a * (a * b + b * d) + b * (c * b + d * d) := by
    rw [hent]; simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb, hc, hd]; ring
  have e10 : (A ^ 3).1 1 0 = c * (a * a + b * c) + d * (c * a + d * c) := by
    rw [hent]; simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb, hc, hd]; ring
  have e11 : (A ^ 3).1 1 1 = c * (a * b + b * d) + d * (c * b + d * d) := by
    rw [hent]; simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb, hc, hd]; ring
  have hone : ∀ i j, (1 : Matrix.SpecialLinearGroup (Fin 2) K).1 i j = (1 : Matrix (Fin 2) (Fin 2) K) i j :=
    fun i j => rfl
  constructor
  · intro h
    have H00 : a * (a * a + b * c) + b * (c * a + d * c) = 1 := by
      rw [← e00, h]; simp
    have H01 : a * (a * b + b * d) + b * (c * b + d * d) = 0 := by
      rw [← e01, h]; simp
    have H10 : c * (a * a + b * c) + d * (c * a + d * c) = 0 := by
      rw [← e10, h]; simp
    have H11 : c * (a * b + b * d) + d * (c * b + d * d) = 1 := by
      rw [← e11, h]; simp
    by_cases ht : a + d = -1
    · exact Or.inr ht
    left
    have ht1 : a + d + 1 ≠ 0 := fun h' => ht (by linear_combination h')
    have k0 : (a + d + 1) * ((a + d - 1) * a - 1) = 0 := by linear_combination H00 + (2 * a + d) * hdet
    have k1 : (a + d + 1) * ((a + d - 1) * b) = 0 := by linear_combination H01 + b * hdet
    have k2 : (a + d + 1) * ((a + d - 1) * c) = 0 := by linear_combination H10 + c * hdet
    have k3 : (a + d + 1) * ((a + d - 1) * d - 1) = 0 := by linear_combination H11 + (a + 2 * d) * hdet
    have ka := (mul_eq_zero.1 k0).resolve_left ht1
    have kb := (mul_eq_zero.1 k1).resolve_left ht1
    have kc := (mul_eq_zero.1 k2).resolve_left ht1
    have kd := (mul_eq_zero.1 k3).resolve_left ht1
    have ht2 : a + d - 1 ≠ 0 := fun h' => by rw [h'] at ka; simp at ka
    have hb0 : b = 0 := (mul_eq_zero.1 kb).resolve_left ht2
    have hc0 : c = 0 := (mul_eq_zero.1 kc).resolve_left ht2
    have had : a = d := by
      have : (a + d - 1) * (a - d) = 0 := by linear_combination ka - kd
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left ht2)
    rw [hb0, hc0] at hdet
    have haa : a * a = 1 := by rw [← had] at hdet; linear_combination hdet
    have ha1 : a = 1 := by
      rw [← had] at ka
      have : (2 * a - 1) * a = 1 := by linear_combination ka
      have h4 : a = 1 := by
        have : a * (2 * a - 1) - 1 = 0 := by linear_combination this
        have h5 : (a - 1) * (2 * a + 1) = 0 := by linear_combination this
        rcases mul_eq_zero.1 h5 with h6 | h6
        · linear_combination h6
        · exfalso
          have : a = -1 / 2 := by field_simp; linear_combination h6
          rw [this] at haa
          apply h3
          field_simp at haa
          linear_combination (-1 : K) * haa
      exact h4
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hone, ← ha, ← hb, ← hc, ← hd, ha1, had ▸ ha1, hb0, hc0]
  · rintro (h | ht)
    · rw [h]; simp
    · apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j
      · show (A ^ 3).1 0 0 = (1 : Matrix (Fin 2) (Fin 2) K) 0 0
        rw [e00, Matrix.one_apply_eq]
        linear_combination ((a + d - 1) * a - 1) * ht - (2 * a + d) * hdet
      · show (A ^ 3).1 0 1 = (1 : Matrix (Fin 2) (Fin 2) K) 0 1
        rw [e01, Matrix.one_apply_ne (by decide)]
        linear_combination b * (a + d - 1) * ht - b * hdet
      · show (A ^ 3).1 1 0 = (1 : Matrix (Fin 2) (Fin 2) K) 1 0
        rw [e10, Matrix.one_apply_ne (by decide)]
        linear_combination c * (a + d - 1) * ht - c * hdet
      · show (A ^ 3).1 1 1 = (1 : Matrix (Fin 2) (Fin 2) K) 1 1
        rw [e11, Matrix.one_apply_eq]
        linear_combination ((a + d - 1) * d - 1) * ht - (a + 2 * d) * hdet

lemma son52_bc {K : Type} [Field K] [Fintype K] [DecidableEq K] (m : K) :
    ((Finset.univ.filter (fun p : K × K => p.1 * p.2 = m)).card : ℤ) =
      (Fintype.card K : ℤ) - 1 + (if m = 0 then (Fintype.card K : ℤ) else 0) := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  push_cast
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))]
  have h1 : ∀ b ∈ Finset.univ.erase (0 : K), (∑ c : K, (if b * c = m then (1:ℤ) else 0)) = 1 := by
    intro b hb
    have hb0 : b ≠ 0 := Finset.ne_of_mem_erase hb
    have : ∀ c : K, (if b * c = m then (1:ℤ) else 0) = if c = m / b then 1 else 0 := by
      intro c
      have : b * c = m ↔ c = m / b := by
        rw [eq_div_iff hb0, mul_comm]
      by_cases hc : c = m / b
      · rw [if_pos (this.2 hc), if_pos hc]
      · rw [if_neg (fun h => hc (this.1 h)), if_neg hc]
    simp [this]
  rw [Finset.sum_congr rfl h1]
  have h0 : (∑ c : K, (if (0 : K) * c = m then (1:ℤ) else 0)) = if m = 0 then (Fintype.card K : ℤ) else 0 := by
    by_cases hm : m = 0
    · simp [hm]
    · simp [Ne.symm hm, hm]
  rw [h0]
  simp [Finset.card_erase_of_mem]
  rw [Nat.cast_pred Fintype.card_pos]
  ring

def son52_mk {K : Type} [Field K] (a b c d : K) (h : a * d - b * c = 1) :
    Matrix.SpecialLinearGroup (Fin 2) K :=
  ⟨!![a, b; c, d], by rw [Matrix.det_fin_two_of]; exact h⟩

lemma son52_S {K : Type} [Field K] [Fintype K] [DecidableEq K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    Nat.card {A : Matrix.SpecialLinearGroup (Fin 2) K // A ^ 3 = 1} =
      (insert ((1 : K), (0 : K), (0 : K), (1 : K))
        (Finset.univ.filter (fun x : K × K × K × K =>
          x.1 * x.2.2.2 - x.2.1 * x.2.2.1 = 1 ∧ x.1 + x.2.2.2 = -1))).card := by
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_congr (Equiv.ofBijective
    (fun A => ⟨(A.1.1 0 0, A.1.1 0 1, A.1.1 1 0, A.1.1 1 1), ?_⟩) ⟨?_, ?_⟩)
  · rcases (son52_cube h2 h3 A.1).1 A.2 with h | h
    · rw [Finset.mem_insert]; left
      rw [h]; simp
    · rw [Finset.mem_insert]; right
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, h⟩
      have := A.1.2
      rw [Matrix.det_fin_two] at this; exact this
  · intro A B hAB
    have h := congrArg Subtype.val hAB
    simp only [Prod.mk.injEq] at h
    apply Subtype.ext; apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h]
  · rintro ⟨x, hx⟩
    rw [Finset.mem_insert, Finset.mem_filter] at hx
    obtain ⟨a, b, c, d⟩ := x
    rcases hx with hx | ⟨_, hdet, htr⟩
    · simp only [Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hx
      refine ⟨⟨1, by simp⟩, ?_⟩
      simp
    · have hdet' : a * d - b * c = 1 := hdet
      refine ⟨⟨son52_mk a b c d hdet', ?_⟩, ?_⟩
      · rw [son52_cube h2 h3]; right
        simp [son52_mk]; exact htr
      · simp [son52_mk]

lemma son52_count {K : Type} [Field K] [Fintype K] [DecidableEq K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    (Nat.card {A : Matrix.SpecialLinearGroup (Fin 2) K // A ^ 3 = 1} : ℤ) =
      (Fintype.card K : ℤ) * ((Fintype.card K : ℤ) - 1) + 1 +
        (Fintype.card K : ℤ) * (Finset.univ.filter (fun a : K => a * a + a + 1 = 0)).card := by
  rw [son52_S h2 h3, Finset.card_insert_of_notMem]
  · have hbij : (Finset.univ.filter (fun x : K × K × K × K =>
          x.1 * x.2.2.2 - x.2.1 * x.2.2.1 = 1 ∧ x.1 + x.2.2.2 = -1)).card =
        (Finset.univ.filter (fun p : K × K × K => p.2.1 * p.2.2 = -(p.1 * p.1 + p.1 + 1))).card := by
      apply Finset.card_nbij' (fun x => (x.1, x.2.1, x.2.2.1)) (fun p => (p.1, p.2.1, p.2.2, -1 - p.1))
      · rintro ⟨a, b, c, d⟩ hx
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx ⊢
        obtain ⟨h1, h2⟩ := hx
        have : d = -1 - a := by linear_combination h2
        subst this
        linear_combination (-1 : K) * h1
      · rintro ⟨a, b, c⟩ hx
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx ⊢
        constructor
        · linear_combination (-1 : K) * hx
        · ring
      · rintro ⟨a, b, c, d⟩ hx
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx
        have : d = -1 - a := by linear_combination hx.2
        simp [this]
      · rintro ⟨a, b, c⟩ _
        simp
    rw [Nat.cast_succ, hbij, Finset.card_filter, Fintype.sum_prod_type]
    push_cast
    have key : ∀ a : K, (∑ p : K × K, (if p.1 * p.2 = -(a * a + a + 1) then (1:ℤ) else 0)) =
        (Fintype.card K : ℤ) - 1 + if a * a + a + 1 = 0 then (Fintype.card K : ℤ) else 0 := by
      intro a
      have h := son52_bc (-(a * a + a + 1))
      simp only [neg_eq_zero] at h
      rw [Finset.card_filter] at h
      push_cast at h
      exact h
    simp only [key]
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const]
    simp only [Finset.card_univ, nsmul_eq_mul]
    ring
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
    intro _ h
    apply h3
    linear_combination h

lemma son52_ne (p : ℕ) [hp : Fact p.Prime] (h5 : 5 ≤ p) : (2 : ZMod p) ≠ 0 ∧ (3 : ZMod p) ≠ 0 := by
  constructor
  · intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  · intro h
    have : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega

lemma son52_roots0 (p : ℕ) [hp : Fact p.Prime] (h5 : 5 ≤ p) (h : p % 3 = 2) (a : ZMod p) :
    a * a + a + 1 ≠ 0 := by
  intro h0
  have h3 := (son52_ne p h5).2
  have hc : a ^ 3 = 1 := by linear_combination (a - 1) * h0
  have ha0 : a ≠ 0 := by
    rintro rfl; simp at h0
  have hf := ZMod.pow_card_sub_one_eq_one ha0
  obtain ⟨k, hk⟩ : ∃ k, p - 1 = 3 * k + 1 := ⟨(p - 2) / 3, by omega⟩
  rw [hk, pow_succ, pow_mul, hc, one_pow, one_mul] at hf
  rw [hf] at h0
  apply h3
  linear_combination h0

lemma son52_roots1 (p : ℕ) [hp : Fact p.Prime] (h5 : 5 ≤ p) (h : p % 3 = 1) :
    (Finset.univ.filter (fun a : ZMod p => a * a + a + 1 = 0)).card = 2 := by
  have h3 := (son52_ne p h5).2
  have hd : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units p]; exact Nat.dvd_of_mod_eq_zero (by omega)
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card 3 hd
  have hx3 : x ^ 3 = 1 := by rw [← hx]; exact pow_orderOf_eq_one x
  have hx1 : x ≠ 1 := by
    rintro rfl; simp at hx
  set w : ZMod p := (x : ZMod p) with hw
  have hw3 : w ^ 3 = 1 := by rw [hw, ← Units.val_pow_eq_pow_val, hx3]; simp
  have hw1 : w ≠ 1 := fun h' => hx1 (Units.ext h')
  have hroot : w * w + w + 1 = 0 := by
    have : (w - 1) * (w * w + w + 1) = 0 := by linear_combination hw3
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hw1)
  rw [Finset.card_eq_two]
  refine ⟨w, -1 - w, ?_, ?_⟩
  · intro h'
    apply h3
    linear_combination (4 : ZMod p) * hroot - (2 * w + 1) * h'
  · ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro ha
      have : (a - w) * (a - (-1 - w)) = 0 := by linear_combination ha - hroot
      rcases mul_eq_zero.1 this with h1 | h1
      · left; exact sub_eq_zero.1 h1
      · right; exact sub_eq_zero.1 h1
    · rintro (rfl | rfl)
      · exact hroot
      · linear_combination hroot

theorem OMA.solution : type_of% @OMA.S_mo_397393.main := by
  rintro ⟨P, N, h⟩
  have hv1 : ∀ p : ℕ, p.Prime → max N 4 < p → p % 3 = 1 →
      P.eval (p : ℝ) = (p : ℝ) * ((p : ℝ) - 1) + 1 + (p : ℝ) * 2 := by
    intro p hp hN h3
    haveI := Fact.mk hp
    have h5 : 5 ≤ p := by omega
    have hchar : N < ringChar (ZMod p) := by rw [ZMod.ringChar_zmod_n]; omega
    have e := son52_count (K := ZMod p) (son52_ne p h5).1 (son52_ne p h5).2
    rw [son52_roots1 p h5 h3, ZMod.card] at e
    have e' : (Nat.card {A : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) // A ^ 3 = 1} : ℝ) =
        (p : ℝ) * ((p : ℝ) - 1) + 1 + (p : ℝ) * 2 := by exact_mod_cast e
    have hh := h (ZMod p) hchar
    rw [ZMod.card] at hh
    rw [← hh]; exact e'
  have hv2 : ∀ p : ℕ, p.Prime → max N 4 < p → p % 3 = 2 →
      P.eval (p : ℝ) = (p : ℝ) * ((p : ℝ) - 1) + 1 := by
    intro p hp hN h3
    haveI := Fact.mk hp
    have h5 : 5 ≤ p := by omega
    have hchar : N < ringChar (ZMod p) := by rw [ZMod.ringChar_zmod_n]; omega
    have e := son52_count (K := ZMod p) (son52_ne p h5).1 (son52_ne p h5).2
    have hz : (Finset.univ.filter (fun a : ZMod p => a * a + a + 1 = 0)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro a _; exact son52_roots0 p h5 h3 a
    rw [hz, ZMod.card, Nat.cast_zero, mul_zero, add_zero] at e
    have e' : (Nat.card {A : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) // A ^ 3 = 1} : ℝ) =
        (p : ℝ) * ((p : ℝ) - 1) + 1 := by exact_mod_cast e
    have hh := h (ZMod p) hchar
    rw [ZMod.card] at hh
    rw [← hh]; exact e'
  have hdir : ∀ (r : ℕ) (B : ℝ), (IsUnit (r : ZMod 3)) → ∃ p : ℕ, p.Prime ∧ max N 4 < p ∧ B < p ∧ (p : ZMod 3) = r := by
    intro r B hr
    obtain ⟨p, hp, hpp, hpr⟩ := Nat.forall_exists_prime_gt_and_eq_mod hr (max (max N 4) ⌈B⌉₊)
    refine ⟨p, hpp, ?_, ?_, hpr⟩
    · exact lt_of_le_of_lt (le_max_left _ _) hp
    · have := lt_of_le_of_lt (le_max_right _ _) hp
      calc B ≤ ⌈B⌉₊ := Nat.le_ceil B
        _ < p := by exact_mod_cast this
  have hP : P = Polynomial.X * (Polynomial.X - 1) + 1 + Polynomial.X * 2 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.infinite_of_not_bddAbove
    rintro ⟨B, hB⟩
    obtain ⟨p, hp, hN, hBp, hpr⟩ := hdir 1 B (by simp)
    have h3 : p % 3 = 1 := by
      have := (ZMod.natCast_eq_natCast_iff' p 1 3).1 (by simpa using hpr)
      simpa using this
    have hm := hv1 p hp hN h3
    have : (p : ℝ) ∈ {x : ℝ | Polynomial.eval x P = Polynomial.eval x (Polynomial.X * (Polynomial.X - 1) + 1 + Polynomial.X * 2)} := by
      simp only [Set.mem_setOf_eq]
      rw [hm]; simp
    have := hB this
    linarith
  obtain ⟨p, hp, hN, hBp, hpr⟩ := hdir 2 0 (by
    have : IsUnit (2 : ZMod 3) := by decide
    simpa using this)
  have h3 : p % 3 = 2 := by
    have := (ZMod.natCast_eq_natCast_iff' p 2 3).1 (by simpa using hpr)
    simpa using this
  have hm := hv2 p hp hN h3
  rw [hP] at hm
  simp at hm
  exact hp.ne_zero hm
