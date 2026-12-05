import OMAStatements.S_mo_314403

open OMA.S_mo_314403

noncomputable def son52_w (n : ℕ) (c : ℝ) (i : Fin (n + 1)) : ℝ :=
  if i = Fin.last n then -c ^ 2 else 1

noncomputable def son52_B (n : ℕ) (c : ℝ) (u v : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i, son52_w n c i * u i * v i

lemma son52_Q_eq (n : ℕ) (c : ℝ) (v : Fin (n + 1) → ℝ) : Q n c v = son52_B n c v v := by
  unfold Q son52_B
  rw [Fin.sum_univ_castSucc]
  simp [son52_w, Fin.castSucc_ne_last]
  simp only [pow_two]
  ring

lemma son52_B_comm (n : ℕ) (c : ℝ) (u v : Fin (n + 1) → ℝ) : son52_B n c u v = son52_B n c v u := by
  unfold son52_B
  apply Finset.sum_congr rfl; intro i _; ring

lemma son52_B_add_right (n : ℕ) (c : ℝ) (u v z : Fin (n + 1) → ℝ) :
    son52_B n c u (v + z) = son52_B n c u v + son52_B n c u z := by
  unfold son52_B
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _; simp; ring

lemma son52_B_add_left (n : ℕ) (c : ℝ) (u v z : Fin (n + 1) → ℝ) :
    son52_B n c (u + v) z = son52_B n c u z + son52_B n c v z := by
  rw [son52_B_comm, son52_B_add_right, son52_B_comm n c z u, son52_B_comm n c z v]

lemma son52_B_smul_right (n : ℕ) (c r : ℝ) (u v : Fin (n + 1) → ℝ) :
    son52_B n c u (r • v) = r * son52_B n c u v := by
  unfold son52_B
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _; simp; ring

lemma son52_B_smul_left (n : ℕ) (c r : ℝ) (u v : Fin (n + 1) → ℝ) :
    son52_B n c (r • u) v = r * son52_B n c u v := by
  rw [son52_B_comm, son52_B_smul_right, son52_B_comm]

lemma son52_B_sub_right (n : ℕ) (c : ℝ) (u v z : Fin (n + 1) → ℝ) :
    son52_B n c u (v - z) = son52_B n c u v - son52_B n c u z := by
  have := son52_B_add_right n c u v (-z)
  have h2 : son52_B n c u (-z) = - son52_B n c u z := by
    have := son52_B_smul_right n c (-1) u z
    simpa using this
  rw [sub_eq_add_neg, this, h2]; ring

lemma son52_B_sub_left (n : ℕ) (c : ℝ) (u v z : Fin (n + 1) → ℝ) :
    son52_B n c (u - v) z = son52_B n c u z - son52_B n c v z := by
  rw [son52_B_comm, son52_B_sub_right, son52_B_comm n c z u, son52_B_comm n c z v]

lemma son52_Q_sub (n : ℕ) (c : ℝ) (u v : Fin (n + 1) → ℝ) :
    Q n c (u - v) = Q n c u + Q n c v - 2 * son52_B n c u v := by
  simp only [son52_Q_eq]
  rw [son52_B_sub_left, son52_B_sub_right, son52_B_sub_right, son52_B_comm n c v u]
  ring

lemma son52_B_single (n : ℕ) (c : ℝ) (i k : Fin (n + 1)) :
    son52_B n c (Pi.single i 1) (Pi.single k 1) = if i = k then son52_w n c i else 0 := by
  unfold son52_B
  by_cases h : i = k
  · subst h
    rw [if_pos rfl, Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j = i
    · subst hj; simp [Pi.single_apply, Ne.symm h]
    · simp [Pi.single_apply, hj]

lemma son52_w_ne (n : ℕ) (c : ℝ) (hc : 0 < c) (i : Fin (n + 1)) : son52_w n c i ≠ 0 := by
  unfold son52_w; split_ifs
  · have := pow_pos hc 2; linarith
  · norm_num

lemma son52_Qinj (r s : ℝ) (h : ((r : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((s : ℝ) : ℂ) ^ (1 / 2 : ℂ)) :
    r = s := by
  have e : (1 / 2 : ℂ) = ((2 : ℕ) : ℂ)⁻¹ := by norm_num
  rw [e] at h
  have := congrArg (fun z => z ^ 2) h
  simp only [Complex.cpow_nat_inv_pow _ (two_ne_zero)] at this
  exact_mod_cast this

noncomputable def son52_Bl (n : ℕ) (c : ℝ) : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (son52_B n c) (son52_B_add_left n c) (son52_B_smul_left n c)
    (son52_B_add_right n c) (son52_B_smul_right n c)

lemma son52_Bl_apply (n : ℕ) (c : ℝ) (u v : Fin (n + 1) → ℝ) :
    son52_Bl n c u v = son52_B n c u v := rfl

lemma son52_B_single_right (n : ℕ) (c : ℝ) (w : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    son52_B n c w (Pi.single k 1) = son52_w n c k * w k := by
  unfold son52_B
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj; simp [hj]
  · simp

theorem OMA.solution : type_of% @OMA.S_mo_314403.main := by
  intro n c hc φ hφ
  have hQ : ∀ x y, Q n c (φ x - φ y) = Q n c (x - y) := fun x y => son52_Qinj _ _ (hφ x y)
  set ψf : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun x => φ x - φ 0 with hψf
  have hB : ∀ x y, son52_B n c (ψf x) (ψf y) = son52_B n c x y := by
    intro x y
    have h1 := hQ x y
    have h0x := hQ x 0
    have h0y := hQ y 0
    have e : ψf x - ψf y = φ x - φ y := by simp only [hψf]; abel
    have h2 : Q n c (ψf x - ψf y) = Q n c (x - y) := by rw [e]; exact h1
    rw [son52_Q_sub n c (ψf x) (ψf y), son52_Q_sub n c x y] at h2
    have hx : Q n c (ψf x) = Q n c x := by simpa using h0x
    have hy : Q n c (ψf y) = Q n c y := by simpa using h0y
    linarith
  set f : Fin (n + 1) → (Fin (n + 1) → ℝ) := fun j => ψf (Pi.single j 1) with hf
  have hBf : ∀ i k, son52_B n c (f i) (f k) = if i = k then son52_w n c i else 0 := by
    intro i k; simp only [hf]; rw [hB, son52_B_single]
  have indep : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg k
    have h1 : son52_Bl n c (∑ i, g i • f i) (f k) = 0 := by rw [hg]; simp
    rw [map_sum, LinearMap.sum_apply] at h1
    simp only [map_smul, LinearMap.smul_apply, son52_Bl_apply, hBf, smul_eq_mul] at h1
    rw [Finset.sum_eq_single k] at h1
    · simp at h1
      rcases h1 with h1 | h1
      · exact h1
      · exact absurd h1 (son52_w_ne n c hc k)
    · intro j _ hj; simp [hj]
    · simp
  have hspan : Submodule.span ℝ (Set.range f) = ⊤ :=
    indep.span_eq_top_of_card_eq_finrank' (by simp)
  have key : ∀ w, (∀ z, son52_B n c w (ψf z) = 0) → w = 0 := by
    intro w hw
    have hle : Submodule.span ℝ (Set.range f) ≤ LinearMap.ker (son52_Bl n c w) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact hw _
    rw [hspan] at hle
    funext k
    have h1 : son52_Bl n c w (Pi.single k 1) = 0 := hle (Submodule.mem_top)
    rw [son52_Bl_apply, son52_B_single_right] at h1
    rcases mul_eq_zero.1 h1 with h | h
    · exact absurd h (son52_w_ne n c hc k)
    · simpa using h
  have hadd : ∀ x y, ψf (x + y) = ψf x + ψf y := by
    intro x y
    have := key (ψf (x + y) - ψf x - ψf y) (fun z => by
      rw [son52_B_sub_left, son52_B_sub_left, hB, hB, hB, son52_B_add_left]; ring)
    exact sub_eq_zero.1 (by simpa [sub_sub] using this)
  have hsmul : ∀ (r : ℝ) x, ψf (r • x) = r • ψf x := by
    intro r x
    have := key (ψf (r • x) - r • ψf x) (fun z => by
      rw [son52_B_sub_left, son52_B_smul_left, hB, hB, son52_B_smul_left]; ring)
    exact sub_eq_zero.1 this
  refine ⟨φ 0, ⟨⟨ψf, hadd⟩, hsmul⟩, ?_, ?_, ?_⟩
  · intro x; simp [hψf]
  · intro v
    have := hQ v 0
    simpa [hψf] using this
  · intro a' ψ' h
    have h0 := h 0
    simp at h0
    have ha : a' = φ 0 := h0.symm
    refine ⟨ha, ?_⟩
    refine LinearMap.ext fun x => ?_
    have := h x
    rw [ha] at this
    show ψ' x = φ x - φ 0
    exact eq_sub_of_add_eq this.symm
