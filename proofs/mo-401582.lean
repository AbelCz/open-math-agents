import OMAStatements.S_mo_401582

open OMA.S_mo_401582 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_401582.main := by
  intro h d a b hh ha hb hmom
  classical
  set S : Finset ℝ := a.support ∪ b.support with hS
  have hSa : a.support ⊆ S := Finset.subset_union_left
  have hSb : b.support ⊆ S := Finset.subset_union_right
  have hcard : S.card ≤ 2 * d :=
    (Finset.card_union_le a.support b.support).trans (by omega)
  have hma : ∀ k, moment a k = ∑ r ∈ S, a r * r ^ k := fun k =>
    Finsupp.sum_of_support_subset a hSa _ (fun _ _ => by simp)
  have hmb : ∀ k, moment b k = ∑ r ∈ S, b r * r ^ k := fun k =>
    Finsupp.sum_of_support_subset b hSb _ (fun _ _ => by simp)
  have hqa : ∀ k, quadraticValue a h k = ∑ r ∈ S, a r * ((1 - r) / h) * r ^ (2 * k) := fun k =>
    Finsupp.sum_of_support_subset a hSa _ (fun _ _ => by simp)
  have hqb : ∀ k, quadraticValue b h k = ∑ r ∈ S, b r * ((1 - r) / h) * r ^ (2 * k) := fun k =>
    Finsupp.sum_of_support_subset b hSb _ (fun _ _ => by simp)
  -- all moments below 2d of the difference vanish
  have hc : ∀ j < 2 * d, ∑ r ∈ S, (a r - b r) * r ^ j = 0 := by
    intro j hj
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' j
    · have := (hmom k (by omega)).1
      rw [hma, hmb] at this
      simp only [sub_mul, Finset.sum_sub_distrib]
      linarith
    · have h1 := (hmom k (by omega)).1
      have h2 := (hmom k (by omega)).2
      rw [hma, hmb] at h1
      rw [hqa, hqb] at h2
      have e : ∀ m : ℝ →₀ ℝ, ∑ r ∈ S, m r * ((1 - r) / h) * r ^ (2 * k) =
          (∑ r ∈ S, m r * r ^ (2 * k) - ∑ r ∈ S, m r * r ^ (2 * k + 1)) / h := by
        intro m
        rw [← Finset.sum_sub_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun r _ => ?_
        field_simp
        ring
      rw [e a, e b, div_left_inj' hh] at h2
      simp only [sub_mul, Finset.sum_sub_distrib]
      linarith
  have hP : ∀ P : ℝ[X], P.natDegree < 2 * d → ∑ r ∈ S, (a r - b r) * P.eval r = 0 := by
    intro P hPd
    have : ∀ r : ℝ, P.eval r = ∑ j ∈ Finset.range (2 * d), P.coeff j * r ^ j := fun r =>
      Polynomial.eval_eq_sum_range' hPd r
    simp only [this, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j hj => ?_
    have := hc j (Finset.mem_range.mp hj)
    calc ∑ r ∈ S, (a r - b r) * (P.coeff j * r ^ j)
        = P.coeff j * ∑ r ∈ S, (a r - b r) * r ^ j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
      _ = 0 := by rw [this, mul_zero]
  ext r0
  by_cases hr0 : r0 ∈ S
  · set P : ℝ[X] := ∏ s ∈ S.erase r0, (X - C s) with hPdef
    have hdeg : P.natDegree < 2 * d := by
      have h1 : P.natDegree = (S.erase r0).card := by
        rw [hPdef, Polynomial.natDegree_prod_of_monic _ _ (fun s _ => monic_X_sub_C s)]
        simp
      rw [h1, Finset.card_erase_of_mem hr0]
      have : 0 < S.card := Finset.card_pos.mpr ⟨r0, hr0⟩
      omega
    have hsum := hP P hdeg
    rw [Finset.sum_eq_single r0] at hsum
    · have hne : P.eval r0 ≠ 0 := by
        rw [hPdef, Polynomial.eval_prod]
        refine Finset.prod_ne_zero_iff.mpr fun s hs => ?_
        simp only [eval_sub, eval_X, eval_C]
        exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hs).symm
      have := (mul_eq_zero.mp hsum).resolve_right hne
      linarith
    · intro s hs hsr
      have : P.eval s = 0 := by
        rw [hPdef, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hsr, hs⟩) (by simp)
      rw [this, mul_zero]
    · intro h; exact absurd hr0 h
  · have h1 : a r0 = 0 := Finsupp.notMem_support_iff.mp fun h => hr0 (hSa h)
    have h2 : b r0 = 0 := Finsupp.notMem_support_iff.mp fun h => hr0 (hSb h)
    rw [h1, h2]
