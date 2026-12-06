import OMAStatements.S_mo_248921

open OMA.S_mo_248921

lemma son52_l1_tri {n : ℕ} (u v : Fin n → ℝ) : l1 (u + v) ≤ l1 u + l1 v := by
  unfold l1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro i _
  simpa using abs_add_le (u i) (v i)

lemma son52_l1_sub {n : ℕ} (a w : Fin n → ℝ) : l1 a - l1 w ≤ l1 (a - w) := by
  have := son52_l1_tri (a - w) w
  simp only [sub_add_cancel] at this
  linarith

lemma son52_l2_nonneg {n : ℕ} (u : Fin n → ℝ) : 0 ≤ l2 u := Real.sqrt_nonneg _

lemma son52_l1_le {n : ℕ} (v : Fin n → ℝ) : l1 v ≤ Real.sqrt n * l2 v := by
  unfold l1 l2
  rw [← Real.sqrt_mul (Nat.cast_nonneg n)]
  apply Real.le_sqrt_of_sq_le
  have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := fun i => |v i|)
  simpa [sq_abs] using this

lemma son52_l2_zero {n : ℕ} (v : Fin n → ℝ) (h : l2 v = 0) : v = 0 := by
  unfold l2 at h
  rw [Real.sqrt_eq_zero (Finset.sum_nonneg (fun i _ => sq_nonneg _))] at h
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (v i))).1 h i (Finset.mem_univ i)
  simpa using this

theorem OMA.solution : type_of% @OMA.S_mo_248921.main := by
  intro n a u v t _ hapos ht hopt x y η
  obtain ⟨huv, hmin⟩ := hopt
  have hxy : x + t * y ≤ l1 a := by
    show l1 u + t * l2 v ≤ l1 a
    have := hmin 0
    have e1 : l1 (a - 0) = l1 a := by simp
    have e2 : l2 (0 : Fin n → ℝ) = 0 := by simp [l2]
    rw [e1, e2] at this
    linarith
  have hl1a : l1 a ≤ x + Real.sqrt n * y := by
    have h1 : l1 a ≤ l1 u + l1 v := by rw [← huv]; exact son52_l1_tri u v
    have h2 := son52_l1_le v
    show l1 a ≤ l1 u + Real.sqrt n * l2 v
    linarith
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · show 0 ≤ l1 a - (x + t * y); linarith
  · show l1 a - (x + t * y) ≤ (Real.sqrt n - t) * y; nlinarith
  · intro δ hδ hδa
    have hw := hmin (fun _ => δ)
    have h1 : l1 (a - fun _ => δ) = l1 a - n * δ := by
      have e : l1 (a - fun _ => δ) = ∑ i, |a i - δ| := rfl
      rw [e]
      have : ∀ i, |a i - δ| = a i - δ := fun i => abs_of_nonneg (by linarith [hδa i])
      simp only [this, Finset.sum_sub_distrib]
      simp [l1]
      exact Finset.sum_congr rfl (fun i _ => (abs_of_pos (hapos i)).symm)
    have h2 : l2 (fun _ : Fin n => δ) = Real.sqrt n * δ := by
      unfold l2
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hδ]
    rw [h1, h2] at hw
    show (Real.sqrt n - t) * (Real.sqrt n * δ) ≤ l1 a - (x + t * y)
    have hn : (Real.sqrt n) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
    have : x + t * y ≤ l1 a - ↑n * δ + t * (Real.sqrt n * δ) := hw
    nlinarith
  · intro hlt
    have h1 : l1 a - l1 v ≤ l1 u := by
      have : l1 (a - v) = l1 u := by
        have : a - v = u := by rw [← huv]; abel
        rw [this]
      rw [← this]; exact son52_l1_sub a v
    have h2 := son52_l1_le v
    have hy : y = 0 := by
      show l2 v = 0
      have : (t - Real.sqrt n) * l2 v ≤ 0 := by
        show (t - Real.sqrt n) * y ≤ 0
        nlinarith
      have h3 := son52_l2_nonneg v
      nlinarith
    have hv0 : v = 0 := son52_l2_zero v hy
    refine ⟨?_, hy⟩
    show l1 u = l1 a
    have : u = a := by rw [← huv, hv0]; simp
    rw [this]
