import OMAReductions.R_mo_104444_R1

-- Step mo-104444.R1.H1: hypothesis H1 of reduction mo-104444.R1
-- Credit: @AbelCz
-- H1 := ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 < N → ¬ N.Prime → 3 ≤ N.primeFactors.card →     (∃ d : ℕ, d ∣ N ∧ N ≤ d^3 ∧ d^3 ≤ N^2) →     (∀ m : ℕ, (m:ℤ) < |(m:ℤ)^3-N|) →     (∀ u v w : ℕ, N = u*v*w → u.Coprime v → u.Coprime w → v.Coprime w →       4*(N:ℝ)^((2:ℝ)/3) < (u:ℝ)*v+u*w+v*w) →     ∃ a : Fin 5 → ℤ, (∃ c r : ZMod N, ∀ i : Fin 5, (a i : ZMod N) = c*r^(i:ℕ)) ∧       (∀ i : Fin 5, (|a i| : ℝ) ≤ C*(N:ℝ)^((2:ℝ)/3)) ∧ hankelDet a ≠ 0

theorem OMA.solution : OMA.R_mo_104444_R1.H1 := by
  sorry

