import OMAStatements.S_mo_235777
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_235777.main := by
  intro n m z hm hz
  have hpow : ∀ j : ℕ, z ^ j = z ^ (j % m) := by
    intro j
    conv_lhs => rw [← Nat.mod_add_div j m]
    rw [pow_add, pow_mul, hz, one_pow, mul_one]
  rw [Polynomial.bernoulli_def, Polynomial.eval₂_finset_sum]
  simp only [Polynomial.eval₂_monomial]
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.range (n + 1))
    (t := Finset.range m) (g := fun j => j % m)
    (fun j _ => Finset.mem_range.mpr (Nat.mod_lt j hm))
    (fun j => ((bernoulli (n - j) : ℚ) : ℂ) * (n.choose j : ℂ) * z ^ (j % m))
  have hR : ∀ r ∈ Finset.range m,
      (∑ j ∈ (Finset.range (n + 1)).filter (fun j => j % m = r),
        ((bernoulli (n - j) : ℚ) : ℂ) * (n.choose j : ℂ)) * z ^ r =
      ∑ j ∈ (Finset.range (n + 1)).filter (fun j => j % m = r),
        ((bernoulli (n - j) : ℚ) : ℂ) * (n.choose j : ℂ) * z ^ (j % m) := by
    intro r _
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [(Finset.mem_filter.mp hj).2]
  rw [Finset.sum_congr rfl hR, hfib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hpow j]
  simp
