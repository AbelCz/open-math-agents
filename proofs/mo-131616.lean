import OMAStatements.S_mo_131616

open OMA.S_mo_131616 Finset in
lemma energy_deriv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b y : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun t => energy A b (Function.update y i t))
      ((∑ l, A i l * Real.exp (y i + y l) + ∑ k, A k i * Real.exp (y k + y i)) / 2 - b i)
      (y i) := by
  have hu : ∀ k, HasDerivAt (fun t : ℝ => Function.update y i t k)
      (if k = i then (1:ℝ) else 0) (y i) := by
    intro k
    by_cases h : k = i
    · subst h; simp only [Function.update_self]; exact hasDerivAt_id' (y k)
    · simp only [Function.update_of_ne h, if_neg h]; exact hasDerivAt_const _ _
  have hT : ∀ k l, HasDerivAt (fun t : ℝ => A k l *
      Real.exp (Function.update y i t k + Function.update y i t l))
      (A k l * (Real.exp (Function.update y i (y i) k + Function.update y i (y i) l) *
        ((if k = i then 1 else 0) + (if l = i then 1 else 0)))) (y i) :=
    fun k l => (((hu k).add (hu l)).exp).const_mul _
  have hQ := HasDerivAt.fun_sum (u := univ) (fun k _ => HasDerivAt.fun_sum (u := univ)
    (fun l _ => hT k l))
  have hL : HasDerivAt (fun t : ℝ => ∑ k, b k * Function.update y i t k)
      (∑ k, b k * (if k = i then 1 else 0)) (y i) :=
    HasDerivAt.fun_sum (fun k _ => (hu k).const_mul _)
  have := (hQ.div_const 2).sub hL
  refine this.congr_deriv ?_
  simp only [Function.update_eq_self, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  congr 3
  rw [Finset.sum_eq_single i (fun x _ hx => by simp [hx]) (by simp)]
  simp

open OMA.S_mo_131616 Finset in
lemma energy_box {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (hA : ∀ i j, 0 < A i j) (hb : ∀ i, 0 < b i) :
    ∃ L U : ℝ, 0 ≤ L ∧ 0 ≤ U ∧ ∀ z : Fin n → ℝ, energy A b z ≤ energy A b 0 →
      ∀ i, -L ≤ z i ∧ z i ≤ U := by
  have hs : 0 ≤ ∑ i, ∑ j, (A i j)⁻¹ :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => (inv_pos.2 (hA i j)).le
  obtain ⟨c, hc, hcA⟩ : ∃ c : ℝ, 0 < c ∧ ∀ i j, c ≤ A i j := by
    refine ⟨(1 + ∑ i, ∑ j, (A i j)⁻¹)⁻¹, inv_pos.2 (by linarith), fun i j => ?_⟩
    rw [inv_le_comm₀ (by linarith) (hA i j)]
    have h1 : (A i j)⁻¹ ≤ ∑ j, (A i j)⁻¹ :=
      single_le_sum (f := fun j => (A i j)⁻¹) (fun j _ => (inv_pos.2 (hA i j)).le) (mem_univ j)
    have h2 : ∑ j, (A i j)⁻¹ ≤ ∑ i, ∑ j, (A i j)⁻¹ :=
      single_le_sum (f := fun i => ∑ j, (A i j)⁻¹)
        (fun i _ => sum_nonneg fun j _ => (inv_pos.2 (hA i j)).le) (mem_univ i)
    linarith
  set B : ℝ := ∑ i, b i with hB
  set P : ℝ := ∑ i, (b i)⁻¹ with hP
  have hbB : ∀ i, b i ≤ B := fun i =>
    single_le_sum (f := b) (fun j _ => (hb j).le) (mem_univ i)
  have hbP : ∀ i, (b i)⁻¹ ≤ P := fun i =>
    single_le_sum (f := fun j => (b j)⁻¹) (fun j _ => (inv_pos.2 (hb j)).le) (mem_univ i)
  have hB0 : 0 ≤ B := sum_nonneg fun i _ => (hb i).le
  set F0 : ℝ := energy A b 0 with hF0
  set Q : ℝ := 4 * (|F0| * c + B ^ 2) / c ^ 2 with hQ
  set U : ℝ := 1 + Q with hU
  have hQ0 : 0 ≤ Q := by positivity
  set G : ℝ := |F0| + B * U with hG
  have hG0 : 0 ≤ G := by positivity
  have hP0 : 0 ≤ P := sum_nonneg fun i _ => (inv_pos.2 (hb i)).le
  refine ⟨G * P, U, by positivity, by positivity, fun z hz => ?_⟩
  set E : Fin n → ℝ := fun i => Real.exp (z i) with hE
  set S : ℝ := ∑ i, E i with hS
  have hE0 : ∀ i, 0 < E i := fun i => Real.exp_pos _
  have hS0 : 0 ≤ S := sum_nonneg fun i _ => (hE0 i).le
  have hquad : c * S ^ 2 ≤ ∑ i, ∑ j, A i j * Real.exp (z i + z j) := by
    have : S ^ 2 = ∑ i, ∑ j, E i * E j := by rw [sq, hS, sum_mul_sum]
    rw [this, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_right (hcA i j) (mul_pos (hE0 i) (hE0 j)).le
  have hquad0 : 0 ≤ ∑ i, ∑ j, A i j * Real.exp (z i + z j) :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => (mul_pos (hA i j) (Real.exp_pos _)).le
  have hlin : ∑ i, b i * z i ≤ B * S := by
    rw [hS, mul_sum]
    refine sum_le_sum fun i _ => ?_
    have : z i ≤ E i := by
      have := Real.add_one_le_exp (z i); simp only [hE]; linarith
    calc b i * z i ≤ b i * E i := mul_le_mul_of_nonneg_left this (hb i).le
      _ ≤ B * E i := mul_le_mul_of_nonneg_right (hbB i) (hE0 i).le
  have hfz : energy A b z = (∑ i, ∑ j, A i j * Real.exp (z i + z j)) / 2 - ∑ i, b i * z i := rfl
  have hSQ : S ^ 2 ≤ Q := by
    rw [hQ, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (c * S / 2 - B), le_abs_self F0,
      mul_le_mul_of_nonneg_left (le_abs_self F0) hc.le]
  have hzU : ∀ i, z i ≤ U := by
    intro i
    have h1 : z i ≤ E i := by
      have := Real.add_one_le_exp (z i); simp only [hE]; linarith
    have h2 : E i ≤ S := single_le_sum (f := E) (fun j _ => (hE0 j).le) (mem_univ i)
    nlinarith [sq_nonneg (S - 1 / 2)]
  intro i
  refine ⟨?_, hzU i⟩
  have h3 : ∑ j, b j * z j ≤ b i * z i + B * U := by
    rw [← add_sum_erase univ _ (mem_univ i)]
    have : ∑ j ∈ univ.erase i, b j * z j ≤ ∑ j, b j * U := by
      calc ∑ j ∈ univ.erase i, b j * z j ≤ ∑ j ∈ univ.erase i, b j * U :=
            sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hzU j) (hb j).le
        _ ≤ ∑ j, b j * U :=
            sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
              (fun j _ _ => mul_nonneg (hb j).le (by positivity))
    rw [← sum_mul] at this
    linarith
  have h4 : -G ≤ b i * z i := by
    have : -(∑ j, b j * z j) ≤ F0 := by
      have := hz; rw [hfz] at this; linarith
    have := le_abs_self F0
    linarith
  by_contra hlt
  rw [not_le] at hlt
  have h5 : 1 ≤ b i * P := by
    have := mul_le_mul_of_nonneg_left (hbP i) (hb i).le
    rwa [mul_inv_cancel₀ (hb i).ne'] at this
  have h6 : b i * z i < b i * (-(G * P)) := mul_lt_mul_of_pos_left hlt (hb i)
  nlinarith [mul_nonneg hG0 (sub_nonneg.2 h5)]

open OMA.S_mo_131616 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_131616.main := by
  intro n A b hA hsymm hb
  obtain ⟨L, U, hL, hU, hbox⟩ := energy_box A b hA hb
  have hcont : Continuous (energy A b) := by
    unfold energy; fun_prop
  have hK : IsCompact (Set.pi Set.univ fun _ : Fin n => Set.Icc (-L) U) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have h0 : (0 : Fin n → ℝ) ∈ Set.pi Set.univ fun _ : Fin n => Set.Icc (-L) U :=
    fun i _ => ⟨by simpa using hL, by simpa using hU⟩
  obtain ⟨y, hyK, hy⟩ := hK.exists_isMinOn ⟨0, h0⟩ hcont.continuousOn
  have hmin : ∀ z, energy A b y ≤ energy A b z := by
    intro z
    by_cases hz : energy A b z ≤ energy A b 0
    · exact hy (fun i _ => hbox z hz i)
    · exact le_trans (hy h0) (not_le.1 hz).le
  refine ⟨y, hmin, fun i => ?_⟩
  have hd := energy_deriv A b y i
  have hloc : IsLocalMin (fun t => energy A b (Function.update y i t)) (y i) :=
    Filter.Eventually.of_forall fun t => by simpa using hmin (Function.update y i t)
  have h0' := hloc.hasDerivAt_eq_zero hd
  have hsum : ∑ k, A k i * Real.exp (y k + y i) = ∑ l, A i l * Real.exp (y i + y l) :=
    sum_congr rfl fun k _ => by rw [hsymm k i, add_comm]
  have : ∑ j, A i j * Real.exp (y i) * Real.exp (y j) = ∑ l, A i l * Real.exp (y i + y l) :=
    sum_congr rfl fun j _ => by rw [Real.exp_add, mul_assoc]
  rw [this]
  linarith
