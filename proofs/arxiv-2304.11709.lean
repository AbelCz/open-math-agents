import OMAStatements.S_arxiv_2304_11709

namespace Fab4AA
open Polynomial Finset OMA.S_arxiv_2304_11709

theorem dfmod (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    (((n + (p - 1)).descFactorial (p - 1) : ℕ) : ZMod p) = if p ∣ n then -1 else 0 := by
  rw [Nat.add_descFactorial_eq_ascFactorial, Nat.ascFactorial_eq_prod_range]
  push_cast
  split_ifs with h
  · have hn0 : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr h
    calc ∏ i ∈ range (p - 1), ((n : ZMod p) + 1 + (i : ZMod p))
        = ∏ i ∈ range (p - 1), ((i : ZMod p) + 1) := by
          apply Finset.prod_congr rfl
          intro i _
          rw [hn0]
          ring
      _ = (((p - 1).factorial : ℕ) : ZMod p) := by
          rw [← Finset.prod_range_add_one_eq_factorial]
          push_cast
          rfl
      _ = -1 := ZMod.wilsons_lemma p
  · have hpos : 0 < p := hp.out.pos
    have hmod : 0 < n % p := Nat.pos_of_ne_zero (fun h0 => h (Nat.dvd_of_mod_eq_zero h0))
    have hlt : n % p < p := Nat.mod_lt n hpos
    apply Finset.prod_eq_zero (i := p - 1 - n % p) (Finset.mem_range.mpr (by omega))
    have hz : ((n + 1 + (p - 1 - n % p) : ℕ) : ZMod p) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      refine ⟨n / p + 1, ?_⟩
      have h1 := Nat.div_add_mod n p
      rw [Nat.mul_succ]
      omega
    push_cast at hz
    exact hz

theorem thm (p : ℕ) [hp : Fact p.Prime] (f : (ZMod p)[X]) :
    cartier p f ^ p = -(derivative^[p - 1] f) := by
  have hpos : 0 < p := hp.out.pos
  rw [← ZMod.expand_card]
  ext n
  rw [coeff_expand hpos, coeff_neg, coeff_iterate_derivative, nsmul_eq_mul, dfmod]
  split_ifs with h
  · unfold cartier
    rw [coeff_divX, coeff_contract hpos.ne']
    have e : (n / p + 1) * p = (n + (p - 1)) + 1 := by
      have := Nat.div_mul_cancel h
      rw [add_mul, this]
      omega
    rw [e, coeff_X_mul]
    ring
  · simp

end Fab4AA

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_11709.main := by
  intro p _ f
  exact Fab4AA.thm p f
