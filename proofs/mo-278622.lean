import OMAStatements.S_mo_278622

open Polynomial
open scoped BigOperators

namespace OMA.S_mo_278622
noncomputable section

lemma son56_succ_pos (b₀ b₁ : ℝ) (u : ℕ) : 0 < success b₀ b₁ u := by
  unfold success; positivity

lemma son56_succ_lt (b₀ b₁ : ℝ) (u : ℕ) : success b₀ b₁ u < 1 := by
  unfold success
  rw [div_lt_one (by positivity)]
  have := Real.exp_pos (-(b₀ + b₁ * u))
  linarith

lemma son56_trans_nonneg (M : ℕ) (b₀ b₁ : ℝ) (u v : ℕ) : 0 ≤ transition M b₀ b₁ u v := by
  unfold transition
  split_ifs
  · have h1 := son56_succ_pos b₀ b₁ u
    have h2 := son56_succ_lt b₀ b₁ u
    have : 0 ≤ 1 - success b₀ b₁ u := by linarith
    positivity
  · exact le_rfl

lemma son56_mass_nonneg (M : ℕ) (b₀ b₁ : ℝ) : ∀ t v, 0 ≤ mass M b₀ b₁ t v
  | 0, v => by unfold mass; split_ifs <;> norm_num
  | t+1, v => by
    unfold mass
    exact Finset.sum_nonneg fun u _ => mul_nonneg (son56_mass_nonneg M b₀ b₁ t u) (son56_trans_nonneg M b₀ b₁ u v)

lemma son56_row_sum (M : ℕ) (b₀ b₁ : ℝ) (u : ℕ) (hu : u ≤ M) :
    ∑ v ∈ Finset.Icc u M, transition M b₀ b₁ u v = 1 := by
  have h : ∀ v ∈ Finset.Icc u M, transition M b₀ b₁ u v =
      ((M-u).choose (v-u) : ℝ) * success b₀ b₁ u ^ (v-u) * (1-success b₀ b₁ u) ^ ((M-u) - (v-u)) := by
    intro v hv
    rw [Finset.mem_Icc] at hv
    unfold transition
    rw [if_pos ⟨hv.1, hv.2⟩]
    congr 2
    omega
  rw [Finset.sum_congr rfl h]
  have : ∑ v ∈ Finset.Icc u M, ((M-u).choose (v-u) : ℝ) * success b₀ b₁ u ^ (v-u) * (1-success b₀ b₁ u) ^ ((M-u) - (v-u))
      = ∑ j ∈ Finset.range (M - u + 1), success b₀ b₁ u ^ j * (1 - success b₀ b₁ u) ^ ((M-u) - j) * ((M-u).choose j : ℝ) := by
    apply Finset.sum_bij (fun v _ => v - u)
    · intro v hv; rw [Finset.mem_Icc] at hv; rw [Finset.mem_range]; omega
    · intro a ha b hb h; rw [Finset.mem_Icc] at ha hb; omega
    · intro j hj; rw [Finset.mem_range] at hj; exact ⟨j + u, by rw [Finset.mem_Icc]; omega, by omega⟩
    · intro v hv; ring
  rw [this, ← add_pow]; simp

lemma son56_mass_sum (M : ℕ) (b₀ b₁ : ℝ) : ∀ t, ∑ v ∈ Finset.range (M+1), mass M b₀ b₁ t v = 1
  | 0 => by
    unfold mass
    simp
  | t+1 => by
    have step : ∑ v ∈ Finset.range (M+1), mass M b₀ b₁ (t+1) v =
        ∑ u ∈ Finset.range (M+1), mass M b₀ b₁ t u * ∑ v ∈ Finset.Icc u M, transition M b₀ b₁ u v := by
      simp only [mass, Finset.mul_sum]
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij' (fun x _ => ⟨x.2, x.1⟩) (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨v, u⟩ h
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at h ⊢
        omega
      · rintro ⟨u, v⟩ h
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at h ⊢
        omega
      · rintro ⟨v, u⟩ h; rfl
      · rintro ⟨u, v⟩ h; rfl
      · rintro ⟨v, u⟩ h; rfl
    rw [step]
    have : ∀ u ∈ Finset.range (M+1), mass M b₀ b₁ t u * ∑ v ∈ Finset.Icc u M, transition M b₀ b₁ u v
        = mass M b₀ b₁ t u := by
      intro u hu
      rw [son56_row_sum M b₀ b₁ u (by rw [Finset.mem_range] at hu; omega), mul_one]
    rw [Finset.sum_congr rfl this]
    exact son56_mass_sum M b₀ b₁ t

lemma son56_binpow (P : ℝ[X]) (m : ℕ) (hP : P.Monic) (hd : P.natDegree = m + 1) :
    ∀ t, (binaryPower P t).natDegree ≤ m ∧ P ∣ X ^ t - binaryPower P t := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases t with _ | t
    · refine ⟨?_, ?_⟩
      · simp [binaryPower, binaryRun]
      · simp [binaryPower, binaryRun]
    · have hlt : (t + 1) / 2 < t + 1 := by omega
      obtain ⟨h1, h2⟩ := ih ((t+1)/2) hlt
      have hP1 : P ≠ 1 := by
        intro h; rw [h] at hd; simp at hd
      have e : binaryPower P (t+1) = ((binaryPower P ((t+1)/2))^2 * X^((t+1)%2)) %ₘ P := by
        unfold binaryPower
        rw [binaryRun]
      rw [e]
      refine ⟨?_, ?_⟩
      · have := natDegree_modByMonic_lt ((binaryPower P ((t+1)/2))^2 * X^((t+1)%2)) hP hP1
        omega
      · obtain ⟨c, hc⟩ := h2
        set h := binaryPower P ((t+1)/2) with hh
        have hx : (X : ℝ[X]) ^ (t+1) = (X ^ ((t+1)/2))^2 * X ^ ((t+1)%2) := by
          rw [← pow_mul, ← pow_add]; congr 1; omega
        have hm := modByMonic_add_div (h^2 * X^((t+1)%2)) P
        have : (X : ℝ[X]) ^ (t+1) - (h^2 * X^((t+1)%2)) %ₘ P =
            P * (c * (X ^ ((t+1)/2) + h) * X ^ ((t+1)%2) + (h^2 * X^((t+1)%2)) /ₘ P) := by
          have h3 : (X : ℝ[X]) ^ ((t+1)/2) = h + P * c := by linear_combination hc
          have h4 : (h^2 * X^((t+1)%2)) %ₘ P = h^2 * X^((t+1)%2) - P * ((h^2 * X^((t+1)%2)) /ₘ P) := by
            linear_combination hm
          rw [hx, h4, h3]
          ring
        rw [this]
        exact dvd_mul_right _ _

lemma son56_count : ∀ (P : ℝ[X]) t, (binaryRun P t).2 = (if t=0 then 0 else t.log2+1) := by
  intro P t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases t with _ | t
    · simp [binaryRun]
    · rw [binaryRun]
      simp only
      have hlt : (t + 1) / 2 < t + 1 := by omega
      rw [ih _ hlt]
      by_cases h : (t+1)/2 = 0
      · have : t = 0 := by omega
        subst this
        simp [Nat.log2_eq_log_two]
      · rw [if_neg h, if_neg (by omega)]
        simp only [Nat.log2_eq_log_two]
        have := Nat.log_div_base 2 (t+1)
        have h2 : 1 ≤ Nat.log 2 (t+1) := by
          apply Nat.le_log_of_pow_le (by norm_num); omega
        omega

def son56_A (M m : ℕ) (b₀ b₁ : ℝ) : Matrix (Fin (m+1)) (Fin (m+1)) ℝ :=
  Matrix.of fun u v => transition M b₀ b₁ u.val v.val

lemma son56_A_upper (M m : ℕ) (b₀ b₁ : ℝ) : (son56_A M m b₀ b₁).IsUpperTriangular := by
  intro i j hij
  unfold son56_A transition
  rw [Matrix.of_apply, if_neg]
  intro h
  have : j.val < i.val := hij
  omega

lemma son56_charpoly (M m : ℕ) (hm : m ≤ M) (b₀ b₁ : ℝ) :
    (son56_A M m b₀ b₁).charpoly = characteristic M m b₀ b₁ := by
  rw [Matrix.charpoly_of_isUpperTriangular _ (son56_A_upper M m b₀ b₁)]
  unfold characteristic
  apply Finset.prod_congr rfl
  intro u _
  congr 2
  unfold son56_A transition
  have : u.val ≤ M := by have := u.2; omega
  rw [Matrix.of_apply, if_pos ⟨le_rfl, this⟩]
  simp

lemma son56_vec (M m : ℕ) (b₀ b₁ : ℝ) (t : ℕ) :
    (fun v : Fin (m+1) => mass M b₀ b₁ (t+1) v.val) =
      Matrix.vecMul (fun v : Fin (m+1) => mass M b₀ b₁ t v.val) (son56_A M m b₀ b₁) := by
  funext v
  rw [Matrix.vecMul, dotProduct]
  simp only [son56_A, Matrix.of_apply]
  rw [Fin.sum_univ_eq_sum_range (fun u => mass M b₀ b₁ t u * transition M b₀ b₁ u v.val) (m+1)]
  rw [show mass M b₀ b₁ (t+1) v.val = ∑ u ∈ Finset.range (v.val+1), mass M b₀ b₁ t u * transition M b₀ b₁ u v.val from rfl]
  apply Finset.sum_subset
  · intro u hu; rw [Finset.mem_range] at hu ⊢; have := v.2; omega
  · intro u hu hu2
    rw [Finset.mem_range] at hu hu2
    unfold transition
    rw [if_neg (by omega), mul_zero]

lemma son56_vec_pow (M m : ℕ) (b₀ b₁ : ℝ) (t : ℕ) :
    (fun v : Fin (m+1) => mass M b₀ b₁ t v.val) =
      Matrix.vecMul (fun v : Fin (m+1) => mass M b₀ b₁ 0 v.val) ((son56_A M m b₀ b₁) ^ t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [son56_vec, ih, Matrix.vecMul_vecMul, pow_succ]

theorem son56_main : ∀ (M m : ℕ), m≤M → ∀ (b₀ b₁ : ℝ) (t : ℕ),
    (∀ v, 0 ≤ mass M b₀ b₁ t v) ∧
    (∑ v ∈ Finset.range (M+1), mass M b₀ b₁ t v = 1) ∧
    let P := characteristic M m b₀ b₁
    let R := binaryPower P t
    R.natDegree ≤ m ∧
    mass M b₀ b₁ t m = (∑ j ∈ Finset.range (m+1), R.coeff j * mass M b₀ b₁ j m) ∧
    (binaryRun P t).2 = (if t=0 then 0 else t.log2+1) := by
  intro M m hm b₀ b₁ t
  refine ⟨son56_mass_nonneg M b₀ b₁ t, son56_mass_sum M b₀ b₁ t, ?_⟩
  intro P R
  have hP : P = (son56_A M m b₀ b₁).charpoly := (son56_charpoly M m hm b₀ b₁).symm
  have hmon : P.Monic := by rw [hP]; exact Matrix.charpoly_monic _
  have hdeg : P.natDegree = m + 1 := by
    rw [hP, Matrix.charpoly_natDegree_eq_dim]; simp
  obtain ⟨hR1, c, hc⟩ := son56_binpow P m hmon hdeg t
  refine ⟨hR1, ?_, son56_count P t⟩
  have hCH : Polynomial.aeval (son56_A M m b₀ b₁) P = 0 := by
    rw [hP]; exact Matrix.aeval_self_charpoly _
  have hpow : (son56_A M m b₀ b₁) ^ t = ∑ j ∈ Finset.range (m+1), R.coeff j • (son56_A M m b₀ b₁) ^ j := by
    have h1 : Polynomial.aeval (son56_A M m b₀ b₁) ((X : ℝ[X]) ^ t) = Polynomial.aeval (son56_A M m b₀ b₁) R := by
      have : (X : ℝ[X]) ^ t = R + P * c := by linear_combination hc
      rw [this, map_add, map_mul, hCH, zero_mul, add_zero]
    rw [map_pow, Polynomial.aeval_X] at h1
    rw [h1]
    exact Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hR1) _
  have key := congrFun (son56_vec_pow M m b₀ b₁ t) ⟨m, by omega⟩
  simp only at key
  rw [key, hpow]
  simp only [Matrix.vecMul, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have := congrFun (son56_vec_pow M m b₀ b₁ j) ⟨m, by omega⟩
  simp only [Matrix.vecMul, dotProduct] at this
  rw [this, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  simp only [smul_eq_mul]
  ring

end
end OMA.S_mo_278622

theorem OMA.solution : type_of% @OMA.S_mo_278622.main := OMA.S_mo_278622.son56_main
