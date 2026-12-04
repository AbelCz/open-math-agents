import OMAStatements.S_arxiv_2603_24256
import Mathlib
-- Credit: @AbelCz
open Complex in
theorem gam_refl (z : ℂ) (hz : z ≠ 0) (hs : Complex.sin (Real.pi * z) ≠ 0) :
    Gamma z * Gamma (-z) = -(Real.pi : ℂ) / (z * Complex.sin (Real.pi * z)) ∧
    Gamma (z + 1) * Gamma (-z + 1) = (Real.pi : ℂ) * z / Complex.sin (Real.pi * z) := by
  have h1 := Complex.Gamma_mul_Gamma_one_sub z
  have h2 : Gamma (1 - z) = (-z) * Gamma (-z) := by
    have := Complex.Gamma_add_one (-z) (neg_ne_zero.2 hz)
    rw [← this]; congr 1; ring
  have h3 : Gamma (z + 1) = z * Gamma z := Complex.Gamma_add_one z hz
  have h4 : Gamma (-z + 1) = Gamma (1 - z) := by congr 1; ring
  constructor
  · rw [h2, eq_div_iff hs] at h1
    rw [eq_div_iff (mul_ne_zero hz hs)]
    linear_combination (-1 : ℂ) * h1
  · rw [h3, h4, mul_assoc, h1]; ring

open Complex in
theorem edge_term (t a b c d : ℂ) (ht : t ≠ 0)
    (ha : Complex.sin (Real.pi * (t * a)) ≠ 0) (hb : Complex.sin (Real.pi * (t * b)) ≠ 0)
    (hc : Complex.sin (Real.pi * (t * c)) ≠ 0) (hd : Complex.sin (Real.pi * (t * d)) ≠ 0) :
    t ^ 4 * ((Gamma (t * c) * Gamma (-(t * c))) * (Gamma (t * d) * Gamma (-(t * d)))) /
        ((Gamma (t * a + 1) * Gamma (-(t * a) + 1)) *
         (Gamma (t * b + 1) * Gamma (-(t * b) + 1))) =
      Complex.sin (Real.pi * (t * a)) * Complex.sin (Real.pi * (t * b)) /
        (a * b * c * d * (Complex.sin (Real.pi * (t * c)) * Complex.sin (Real.pi * (t * d)))) := by
  have nz : ∀ x : ℂ, Complex.sin (Real.pi * (t * x)) ≠ 0 → x ≠ 0 := by
    intro x hx h; apply hx; rw [h]; simp
  have ha0 := nz a ha
  have hb0 := nz b hb
  have hc0 := nz c hc
  have hd0 := nz d hd
  obtain ⟨c1, -⟩ := gam_refl (t * c) (mul_ne_zero ht hc0) hc
  obtain ⟨d1, -⟩ := gam_refl (t * d) (mul_ne_zero ht hd0) hd
  obtain ⟨-, a1⟩ := gam_refl (t * a) (mul_ne_zero ht ha0) ha
  obtain ⟨-, b1⟩ := gam_refl (t * b) (mul_ne_zero ht hb0) hb
  rw [c1, d1, a1, b1]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp

open Complex in
theorem sin_shift (x : ℂ) (n : ℤ) : Complex.sin (x + n * Real.pi) = (-1) ^ n * Complex.sin x := by
  have hc : Complex.cos ((n : ℂ) * Real.pi) = (-1) ^ n := by
    have := Complex.ofReal_cos ((n : ℝ) * Real.pi)
    rw [Real.cos_int_mul_pi] at this
    push_cast at this
    exact this.symm
  have hs : Complex.sin ((n : ℂ) * Real.pi) = 0 := by
    have := Complex.ofReal_sin ((n : ℝ) * Real.pi)
    rw [Real.sin_int_mul_pi] at this
    push_cast at this
    exact this.symm
  rw [Complex.sin_add, hc, hs]; ring

theorem sin_rel (e u a : ℂ) (k : ℕ) (p f : ℤ) (he : e ≠ 0)
    (h : a = (-1) ^ p * u + (f : ℂ) * e) :
    Complex.sin (Real.pi * ((k : ℂ) / e * a)) =
      (-1) ^ (p + (k : ℤ) * f) * Complex.sin (Real.pi * ((k : ℂ) / e * u)) := by
  have e1 : Real.pi * ((k : ℂ) / e * a) =
      Real.pi * ((-1) ^ p * ((k : ℂ) / e * u)) + (((k : ℤ) * f : ℤ) : ℂ) * Real.pi := by
    rw [h]; push_cast; field_simp
  have e2 : Complex.sin (Real.pi * ((-1) ^ p * ((k : ℂ) / e * u))) =
      (-1) ^ p * Complex.sin (Real.pi * ((k : ℂ) / e * u)) := by
    rcases Int.even_or_odd p with hp | hp
    · rw [Even.neg_one_zpow hp]; simp
    · rw [Odd.neg_one_zpow hp]
      have : Real.pi * (-1 * ((k : ℂ) / e * u)) = -(Real.pi * ((k : ℂ) / e * u)) := by ring
      rw [this, Complex.sin_neg]; ring
  rw [e1, sin_shift, e2, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
  ring

theorem zpow_prod_aux {ι : Type*} (s : Finset ι) (m : ι → ℤ) :
    ∏ i ∈ s, ((-1 : ℂ) ^ m i) = (-1) ^ (∑ i ∈ s, m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]

open Complex in
theorem edge_val (k : ℕ) (e a b c d : ℂ) (p q f g : ℤ) (hk : 0 < k) (he : e ≠ 0)
    (hcond : (a = (-1 : ℂ) ^ p * c + (f : ℂ) * e ∧ b = (-1 : ℂ) ^ q * d + (g : ℂ) * e) ∨
      (a = (-1 : ℂ) ^ p * d + (f : ℂ) * e ∧ b = (-1 : ℂ) ^ q * c + (g : ℂ) * e))
    (ha : Complex.sin (Real.pi * ((k : ℂ) / e * a)) ≠ 0)
    (hb : Complex.sin (Real.pi * ((k : ℂ) / e * b)) ≠ 0)
    (hc : Complex.sin (Real.pi * ((k : ℂ) / e * c)) ≠ 0)
    (hd : Complex.sin (Real.pi * ((k : ℂ) / e * d)) ≠ 0) :
    ((k : ℂ) / e) ^ 4 * ((Gamma ((k : ℂ) / e * c) * Gamma (-((k : ℂ) / e * c))) *
        (Gamma ((k : ℂ) / e * d) * Gamma (-((k : ℂ) / e * d)))) /
        ((Gamma ((k : ℂ) / e * a + 1) * Gamma (-((k : ℂ) / e * a) + 1)) *
         (Gamma ((k : ℂ) / e * b + 1) * Gamma (-((k : ℂ) / e * b) + 1))) =
      (-1 : ℂ) ^ ((p + q) + (k : ℤ) * (f + g)) / (a * b * c * d) := by
  have ht : (k : ℂ) / e ≠ 0 := div_ne_zero (by exact_mod_cast hk.ne') he
  rw [edge_term _ a b c d ht ha hb hc hd]
  have hz : ∀ x : ℂ, Complex.sin (Real.pi * ((k : ℂ) / e * x)) ≠ 0 → x ≠ 0 := by
    intro x hx h; apply hx; rw [h]; simp
  have hc0 := hz c hc
  have hd0 := hz d hd
  have ha0 := hz a ha
  have hb0 := hz b hb
  have hexp : (-1 : ℂ) ^ ((p + q) + (k : ℤ) * (f + g)) =
      (-1) ^ (p + (k : ℤ) * f) * (-1) ^ (q + (k : ℤ) * g) := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]; congr 1; ring
  rw [hexp]
  rcases hcond with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [sin_rel e c a k p f he h1, sin_rel e d b k q g he h2]
    generalize Complex.sin (Real.pi * ((k : ℂ) / e * c)) = sc at hc ⊢
    generalize Complex.sin (Real.pi * ((k : ℂ) / e * d)) = sd at hd ⊢
    field_simp
  · rw [sin_rel e d a k p f he h1, sin_rel e c b k q g he h2]
    generalize Complex.sin (Real.pi * ((k : ℂ) / e * c)) = sc at hc ⊢
    generalize Complex.sin (Real.pi * ((k : ℂ) / e * d)) = sd at hd ⊢
    field_simp

open OMA.S_arxiv_2603_24256 in
open Complex in
theorem OMA.solution : type_of% @OMA.S_arxiv_2603_24256.main := by
  intro n parts e a b c d p q f g hpos he hcond hsin
  unfold edgeFactor
  dsimp only
  have hfac : ∀ i ∈ (Finset.univ : Finset (Fin n)), _ = (-1 : ℂ) ^ ((p + q) + ((parts i : ℕ) : ℤ) * (f + g)) / (a * b * c * d) :=
    fun i _ => edge_val (parts i) e a b c d p q f g (hpos i) he hcond
      (hsin i a (by simp)) (hsin i b (by simp)) (hsin i c (by simp)) (hsin i d (by simp))
  rw [Finset.prod_congr rfl hfac, Finset.prod_div_distrib, Finset.prod_const, zpow_prod_aux]
  simp only [Finset.card_univ, Fintype.card_fin, Finset.sum_add_distrib, Finset.sum_const,
    ← Finset.sum_mul, nsmul_eq_mul]
  have he2 : ((n : ℤ) * p + (n : ℤ) * q + (∑ i, ((parts i : ℕ) : ℤ)) * (f + g)) =
      (p + q) * (n : ℤ) + (f + g) * ∑ i, ((parts i : ℕ) : ℤ) := by ring
  rw [he2, zpow_neg, zpow_natCast]
  ring
