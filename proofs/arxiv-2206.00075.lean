import OMAStatements.S_arxiv_2206_00075

-- Problem: A symmetric function lift of torus link homology
-- Upstream: formal-conjectures statements/arxiv-2206.00075.lean:0 (declaration OMA.S_arxiv_2206_00075.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_arxiv_2206_00075 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2206_00075.main := by
  intro M N b hM hN
  have hgpos : (0 : ℤ) < (M.gcd N : ℤ) := by
    exact_mod_cast Int.gcd_pos_of_ne_zero_left N hM.ne'
  obtain ⟨M1, hM1⟩ : (M.gcd N : ℤ) ∣ M := Int.gcd_dvd_left M N
  obtain ⟨N1, hN1⟩ : (M.gcd N : ℤ) ∣ N := Int.gcd_dvd_right M N
  have hbez := Int.gcd_eq_gcd_ab M N
  set g : ℤ := (M.gcd N : ℤ) with hg
  set u := Int.gcdA M N
  set v := Int.gcdB M N
  have hbez1 : M1 * u + N1 * v = 1 := by
    have : g * (M1 * u + N1 * v) = g * 1 := by linear_combination -hbez - u * hM1 - v * hN1
    exact mul_left_cancel₀ hgpos.ne' this
  have hN1pos : 0 < N1 := by
    by_contra h
    rw [not_lt] at h
    nlinarith
  have hdiv : N / g = N1 := by
    rw [hN1]; exact Int.mul_ediv_cancel_left _ hgpos.ne'
  constructor
  · intro c c' h
    rcases c with ⟨r, ⟨x, hx⟩, y⟩
    rcases c' with ⟨r', ⟨x', hx'⟩, y'⟩
    simp only [content] at h
    rw [Set.mem_Ico, hdiv] at hx hx'
    have hr1 : ((r : ℕ) : ℤ) < g := by rw [hg]; exact_mod_cast r.2
    have hr2 : ((r' : ℕ) : ℤ) < g := by rw [hg]; exact_mod_cast r'.2
    have hr0 : (0 : ℤ) ≤ ((r : ℕ) : ℤ) := Int.natCast_nonneg _
    have hr0' : (0 : ℤ) ≤ ((r' : ℕ) : ℤ) := Int.natCast_nonneg _
    have hdvd : g ∣ ((r : ℕ) : ℤ) - ((r' : ℕ) : ℤ) :=
      ⟨N1 * (y - y') - M1 * (x - x'), by linear_combination h + (y - y') * hN1 - (x - x') * hM1⟩
    have hrr : ((r : ℕ) : ℤ) - ((r' : ℕ) : ℤ) = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd hdvd
      rw [abs_lt]; constructor <;> linarith
    have hreq : r = r' := by
      apply Fin.ext
      have : ((r : ℕ) : ℤ) = ((r' : ℕ) : ℤ) := by linarith
      exact_mod_cast this
    have h2 : M1 * (x - x') = N1 * (y - y') := by
      have : g * (M1 * (x - x')) = g * (N1 * (y - y')) := by
        linear_combination h - hrr + (y - y') * hN1 - (x - x') * hM1
      exact mul_left_cancel₀ hgpos.ne' this
    have hdvd2 : N1 ∣ x - x' :=
      ⟨(y - y') * u + (x - x') * v, by linear_combination -(x - x') * hbez1 + u * h2⟩
    have hxx : x - x' = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd hdvd2
      rw [abs_lt]; constructor <;> linarith [hx.1, hx.2, hx'.1, hx'.2]
    have hyy : y - y' = 0 := by
      rw [hxx, mul_zero] at h2
      rcases mul_eq_zero.mp h2.symm with h3 | h3
      · exact absurd h3 hN1pos.ne'
      · exact h3
    have hxeq : x = x' := by linarith
    have hyeq : y = y' := by linarith
    subst hreq hxeq hyeq
    rfl
  · intro n
    have e1 := Int.emod_add_mul_ediv n g
    have hr0 : 0 ≤ n % g := Int.emod_nonneg n hgpos.ne'
    have hr1 : n % g < g := Int.emod_lt_of_pos n hgpos
    set k := n / g with hk
    have e2 := Int.emod_add_mul_ediv (k * u - b) N1
    have hx0 : 0 ≤ (k * u - b) % N1 := Int.emod_nonneg _ hN1pos.ne'
    have hx1 : (k * u - b) % N1 < N1 := Int.emod_lt_of_pos _ hN1pos
    set q := (k * u - b) / N1 with hq
    have hfin : (n % g).toNat < M.gcd N := by
      have : ((n % g).toNat : ℤ) < (M.gcd N : ℤ) := by
        rw [Int.toNat_of_nonneg hr0]; exact hr1
      exact_mod_cast this
    have hmem : b + (k * u - b) % N1 ∈ Set.Ico b (b + N / (M.gcd N : ℤ)) := by
      rw [Set.mem_Ico, ← hg, hdiv]
      constructor <;> linarith
    refine ⟨(⟨(n % g).toNat, hfin⟩, ⟨b + (k * u - b) % N1, hmem⟩, -M1 * q - k * v), ?_⟩
    simp only [content]
    rw [Int.toNat_of_nonneg hr0]
    linear_combination e1 + M * e2 + (q * M1 + k * v) * hN1 + (k * u - q * N1) * hM1 +
      g * k * hbez1
