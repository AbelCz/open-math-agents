import OMAStatements.S_arxiv_2408_06530

namespace OMA.Fab

open OMA.S_arxiv_2408_06530
open scoped Pointwise

lemma mono {R : Type} [CommRing R] (h : ℕ) (g : Fin h → R) :
    ∀ n : ℕ, ∀ x ∈ (Set.range g) ^ n, ∃ a : Fin h → ℕ, ∑ j, a j = n ∧ x = ∏ j, g j ^ a j := by
  intro n
  induction n with
  | zero =>
    intro x hx
    rw [pow_zero, Set.mem_one] at hx
    exact ⟨fun _ => 0, by simp, by simp [hx]⟩
  | succ n ih =>
    intro x hx
    rw [pow_succ] at hx
    obtain ⟨x', hx', y, ⟨j0, rfl⟩, rfl⟩ := Set.mem_mul.mp hx
    obtain ⟨a, ha, rfl⟩ := ih x' hx'
    refine ⟨fun j => a j + if j = j0 then 1 else 0, ?_, ?_⟩
    · rw [Finset.sum_add_distrib, ha]
      simp
    · simp only [pow_add, Finset.prod_mul_distrib]
      congr 1
      simp [pow_ite]

lemma key {R : Type} [CommRing R] (h : ℕ) (g : Fin h → R) (q ℓ : ℕ) (hq : 0 < q)
    (a : Fin h → ℕ) (ha : ℓ * q + h * (q - 1) + 1 ≤ ∑ j, a j) :
    ∏ j, g j ^ a j ∈ frobeniusPower (Ideal.span (Set.range g) ^ (ℓ + 1)) q := by
  have hprod : ∏ j, g j ^ a j = (∏ j, g j ^ (a j / q)) ^ q * ∏ j, g j ^ (a j % q) := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← pow_mul, ← pow_add, Nat.div_add_mod']
  have hb : ℓ + 1 ≤ ∑ j, a j / q := by
    have h1 : ∑ j, a j = q * ∑ j, a j / q + ∑ j, a j % q := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => (Nat.div_add_mod _ _).symm
    have h2 : ∑ j : Fin h, a j % q ≤ h * (q - 1) := by
      calc ∑ j : Fin h, a j % q ≤ ∑ _j : Fin h, (q - 1) :=
            Finset.sum_le_sum fun j _ => Nat.le_sub_one_of_lt (Nat.mod_lt _ hq)
        _ = h * (q - 1) := by simp
    by_contra hcon
    have h3 : ∑ j, a j / q ≤ ℓ := by omega
    have h4 : q * ∑ j, a j / q ≤ q * ℓ := Nat.mul_le_mul_left q h3
    linarith
  have hmem : ∏ j, g j ^ (a j / q) ∈ Ideal.span (Set.range g) ^ (ℓ + 1) := by
    refine Ideal.pow_le_pow_right hb ?_
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Ideal.prod_mem_prod fun j _ => Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self j)) _
  rw [hprod]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨_, hmem, rfl⟩)

end OMA.Fab

theorem OMA.solution : type_of% @OMA.S_arxiv_2408_06530.main := by
  intro R _ p hp _ h g e ℓ I q
  have hq : 0 < p ^ e := pow_pos hp.pos e
  constructor
  · have hsp := Submodule.span_pow (R := R) (Set.range g) (ℓ * p ^ e + h * (p ^ e - 1) + 1)
    show Submodule.span R (Set.range g) ^ (ℓ * p ^ e + h * (p ^ e - 1) + 1) ≤ _
    rw [hsp]
    refine Submodule.span_le.mpr fun x hx => ?_
    obtain ⟨a, ha, rfl⟩ := OMA.Fab.mono h g _ x hx
    exact OMA.Fab.key h g (p ^ e) ℓ hq a (le_of_eq ha.symm)
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨x, hx, rfl⟩
    show x ^ (p ^ e) ∈ Ideal.span (Set.range g) ^ ((ℓ + 1) * p ^ e)
    rw [pow_mul]
    exact Ideal.pow_mem_pow hx _
