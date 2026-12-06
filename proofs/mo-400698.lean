import OMAStatements.S_mo_400698

open OMA.S_mo_400698 Matrix

noncomputable def son52_sh (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if (j : ℕ) = ((i : ℕ) + 1) % n then 1 else 0

noncomputable def son52_Bm (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if (i : ℕ) = 1 ∧ (j : ℕ) = 0 then 1 else 0

lemma son52_sh_pow (n : ℕ) (hn : 0 < n) (k : ℕ) (i j : Fin n) :
    (son52_sh n ^ k) i j = if (j : ℕ) = ((i : ℕ) + k) % n then 1 else 0 := by
  induction k generalizing j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, add_zero, Nat.mod_eq_of_lt i.2]
    by_cases h : i = j
    · subst h; simp
    · have : (j : ℕ) ≠ i := fun e => h (Fin.ext e.symm)
      simp [h, this]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp only [ih, son52_sh]
    rw [Finset.sum_eq_single (⟨((i : ℕ) + k) % n, Nat.mod_lt _ hn⟩ : Fin n)]
    · simp only [if_true, one_mul]
      have : (((i : ℕ) + k) % n + 1) % n = ((i : ℕ) + (k + 1)) % n := by
        rw [Nat.mod_add_mod]; congr 1
      rw [this]
    · intro l _ hl
      have : (l : ℕ) ≠ ((i : ℕ) + k) % n := fun e => hl (Fin.ext e)
      simp [this]
    · simp

lemma son52_sh_nonneg (n : ℕ) (i j : Fin n) : 0 ≤ son52_sh n i j := by
  unfold son52_sh; split_ifs <;> norm_num

lemma son52_Bm_nonneg (n : ℕ) (i j : Fin n) : 0 ≤ son52_Bm n i j := by
  unfold son52_Bm; split_ifs <;> norm_num

lemma son52_sh_pow_n (n : ℕ) (hn : 0 < n) : son52_sh n ^ n = 1 := by
  ext i j
  rw [son52_sh_pow n hn, Matrix.one_apply]
  have : ((i : ℕ) + n) % n = i := by
    rw [Nat.add_mod_right]; exact Nat.mod_eq_of_lt i.2
  rw [this]
  by_cases h : i = j
  · subst h; simp
  · have : (j : ℕ) ≠ i := fun e => h (Fin.ext e.symm)
    simp [h, this]

lemma son52_pow_mono {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) (hM : ∀ i j, 0 ≤ M i j)
    (hMN : ∀ i j, M i j ≤ N i j) (k : ℕ) : ∀ i j, (M ^ k) i j ≤ (N ^ k) i j := by
  induction k with
  | zero => intro i j; simp
  | succ k ih =>
    intro i j
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    apply Finset.sum_le_sum
    intro l _
    exact mul_le_mul (ih i l) (hMN l j) (hM l j) ((Matrix.pow_apply_nonneg hM k i l).trans (ih i l))

lemma son52_sh_irr (n : ℕ) (hn : 0 < n) : (son52_sh n).IsIrreducible := by
  rw [Matrix.isIrreducible_iff_exists_pow_pos (son52_sh_nonneg n)]
  intro i j
  refine ⟨(j : ℕ) + (n - i), by have := i.2; omega, ?_⟩
  rw [son52_sh_pow n hn]
  have : ((i : ℕ) + ((j : ℕ) + (n - i))) % n = j := by
    have h1 : (i : ℕ) + ((j : ℕ) + (n - i)) = (j : ℕ) + n := by have := i.2; omega
    rw [h1, Nat.add_mod_right]; exact Nat.mod_eq_of_lt j.2
  simp [this]

lemma son52_shB_irr (n : ℕ) (hn : 0 < n) : (son52_sh n + son52_Bm n).IsIrreducible := by
  have hnn : ∀ i j, 0 ≤ (son52_sh n + son52_Bm n) i j := fun i j => by
    simp only [Matrix.add_apply]
    exact add_nonneg (son52_sh_nonneg n i j) (son52_Bm_nonneg n i j)
  rw [Matrix.isIrreducible_iff_exists_pow_pos hnn]
  have h := (Matrix.isIrreducible_iff_exists_pow_pos (son52_sh_nonneg n)).1 (son52_sh_irr n hn)
  intro i j
  obtain ⟨k, hk, hpos⟩ := h i j
  refine ⟨k, hk, lt_of_lt_of_le hpos (son52_pow_mono _ _ (son52_sh_nonneg n) (fun a b => ?_) k i j)⟩
  simp only [Matrix.add_apply]
  linarith [son52_Bm_nonneg n a b]

lemma son52_rad_le (n : ℕ) (hn : 0 < n) : radius (son52_sh n) ≤ 1 := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  unfold radius
  have hpow : ((son52_sh n).map Complex.ofReal) ^ n = 1 := by
    have : ((son52_sh n).map Complex.ofReal) = Complex.ofRealHom.mapMatrix (son52_sh n) := rfl
    rw [this, ← map_pow, son52_sh_pow_n n hn, map_one]
  have hle : spectralRadius ℂ ((son52_sh n).map Complex.ofReal) ≤ 1 := by
    unfold spectralRadius
    refine iSup₂_le fun k hk => ?_
    have h1 := spectrum.pow_mem_pow ((son52_sh n).map Complex.ofReal) n hk
    rw [hpow, spectrum.one_eq] at h1
    have h2 : k ^ n = 1 := h1
    have h3 : ‖k‖ = 1 := by
      have := congrArg norm h2
      rw [norm_pow, norm_one] at this
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').1 this
    have : ‖k‖₊ = 1 := NNReal.eq (by simpa using h3)
    simp [this]
  exact ENNReal.toReal_mono ENNReal.one_ne_top hle |>.trans (by simp)

lemma son52_rad_ge (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) (hlam : 0 ≤ lam)
    (v : Fin n → ℂ) (hv : v ≠ 0) (hMv : (M.map Complex.ofReal).mulVec v = (lam : ℂ) • v) :
    lam ≤ radius M := by
  unfold radius
  set Mc := M.map Complex.ofReal with hMc
  have hmem : (lam : ℂ) ∈ spectrum ℂ Mc := by
    rw [spectrum.mem_iff]
    intro hU
    apply hv
    obtain ⟨u, hu⟩ := hU
    have h1 : (algebraMap ℂ _ (lam : ℂ) - Mc).mulVec v = 0 := by
      rw [Matrix.sub_mulVec, hMv]
      simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec]
    have h2 : (u⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ).1.mulVec ((algebraMap ℂ _ (lam : ℂ) - Mc).mulVec v) = v := by
      rw [← hu, Matrix.mulVec_mulVec]
      simp
    rw [h1] at h2
    simpa using h2.symm
  have hfin : spectralRadius ℂ Mc ≠ ⊤ := by
    obtain ⟨B, hB⟩ := ((Matrix.finite_spectrum Mc).image (fun k : ℂ => ‖k‖₊)).bddAbove
    apply ne_top_of_le_ne_top (ENNReal.coe_ne_top (r := B))
    unfold spectralRadius
    refine iSup₂_le fun k hk => ?_
    exact ENNReal.coe_le_coe.2 (hB ⟨k, hk, rfl⟩)
  have hge : ((‖(lam : ℂ)‖₊ : NNReal) : ENNReal) ≤ spectralRadius ℂ Mc := by
    unfold spectralRadius
    exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ Mc) => ((‖k‖₊ : NNReal) : ENNReal)) (lam : ℂ) hmem
  have := ENNReal.toReal_mono hfin hge
  simpa [abs_of_nonneg hlam] using this

noncomputable def son52_w (lam : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => lam
  | (m + 2) => lam ^ m * (lam ^ 2 - 1)

lemma son52_w_eq (lam : ℂ) (n : ℕ) (hn : 3 ≤ n) (hroot : lam ^ (n - 2) * (lam ^ 2 - 1) = 1)
    (i : ℕ) (hi : i < n) :
    son52_w lam ((i + 1) % n) + (if i = 1 then son52_w lam 0 else 0) = lam * son52_w lam i := by
  by_cases hlt : i + 1 < n
  · rw [Nat.mod_eq_of_lt hlt]
    rcases i with _ | _ | m
    · simp [son52_w]
    · simp [son52_w]; ring
    · simp [son52_w]; ring
  · have hi' : i + 1 = n := by omega
    rw [hi', Nat.mod_self]
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
    have hm : n - 2 = m + 1 := by omega
    rw [hm] at hroot
    simp [son52_w]
    linear_combination (-1 : ℂ) * hroot

lemma son52_eig (n : ℕ) (hn : 3 ≤ n) (lam : ℝ)
    (hroot : lam ^ (n - 2) * (lam ^ 2 - 1) = 1) :
    ((son52_sh n + son52_Bm n).map Complex.ofReal).mulVec
      (fun j : Fin n => son52_w (lam : ℂ) j.val) = (lam : ℂ) • (fun j : Fin n => son52_w (lam : ℂ) j.val) := by
  have hn0 : 0 < n := by omega
  have hrootc : (lam : ℂ) ^ (n - 2) * ((lam : ℂ) ^ 2 - 1) = 1 := by exact_mod_cast hroot
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.add_apply, Pi.smul_apply, smul_eq_mul]
  have hA : ∑ j : Fin n, ((son52_sh n i j : ℝ) : ℂ) * son52_w (lam : ℂ) j.val
      = son52_w (lam : ℂ) ((i.val + 1) % n) := by
    rw [Finset.sum_eq_single (⟨(i.val + 1) % n, Nat.mod_lt _ hn0⟩ : Fin n)]
    · simp [son52_sh]
    · intro l _ hl
      have : (l : ℕ) ≠ ((i : ℕ) + 1) % n := fun e => hl (Fin.ext e)
      simp [son52_sh, this]
    · simp
  have hB : ∑ j : Fin n, ((son52_Bm n i j : ℝ) : ℂ) * son52_w (lam : ℂ) j.val
      = if i.val = 1 then son52_w (lam : ℂ) 0 else 0 := by
    by_cases hi : i.val = 1
    · rw [if_pos hi, Finset.sum_eq_single (⟨0, hn0⟩ : Fin n)]
      · simp [son52_Bm, hi]
      · intro l _ hl
        have : (l : ℕ) ≠ 0 := fun e => hl (Fin.ext e)
        simp [son52_Bm, this]
      · simp
    · rw [if_neg hi]
      apply Finset.sum_eq_zero
      intro l _
      simp [son52_Bm, hi]
  have := son52_w_eq (lam : ℂ) n hn hrootc i.val i.2
  simp only [Complex.ofReal_add, add_mul, Finset.sum_add_distrib]
  rw [hA, hB, this]

lemma son52_root (n : ℕ) (hn : 3 ≤ n) (c : ℝ) (hc : 1 ≤ c)
    (hbig : Real.exp c * (2 * c + c ^ 2) ≤ n) :
    ∃ lam : ℝ, 1 + c / n ≤ lam ∧ lam ^ (n - 2) * (lam ^ 2 - 1) = 1 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hexp : 1 ≤ Real.exp c := Real.one_le_exp (by linarith)
  have hcn : c ≤ n := by nlinarith [mul_le_mul hexp (le_refl (2 * c + c ^ 2)) (by positivity) (by positivity)]
  set lam0 : ℝ := 1 + c / n with hlam0
  have hlam0pos : 0 ≤ lam0 := by positivity
  have hlam02 : lam0 ≤ 2 := by
    rw [hlam0]
    have : c / n ≤ 1 := by rw [div_le_one hn0]; exact hcn
    linarith
  have hg0 : lam0 ^ (n - 2) * (lam0 ^ 2 - 1) ≤ 1 := by
    have h1 : lam0 ≤ Real.exp (c / n) := by
      rw [hlam0, add_comm]; exact Real.add_one_le_exp _
    have h2 : lam0 ^ (n - 2) ≤ Real.exp c := by
      calc lam0 ^ (n - 2) ≤ Real.exp (c / n) ^ (n - 2) := pow_le_pow_left₀ hlam0pos h1 _
        _ = Real.exp (c / n * (n - 2 : ℕ)) := by rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ Real.exp c := by
          apply Real.exp_le_exp.2
          have : ((n - 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 2
          calc c / n * ((n - 2 : ℕ) : ℝ) ≤ c / n * n := by
                apply mul_le_mul_of_nonneg_left this; positivity
            _ = c := by field_simp
    have h3 : lam0 ^ 2 - 1 ≤ (2 * c + c ^ 2) / n := by
      rw [hlam0]
      have : (1 + c / n) ^ 2 - 1 = 2 * c / n + c ^ 2 / n ^ 2 := by field_simp; ring
      rw [this, add_div]
      have : c ^ 2 / n ^ 2 ≤ c ^ 2 / n := by
        apply div_le_div_of_nonneg_left (by positivity) hn0
        nlinarith
      linarith [show 2 * c / n = 2 * c / n from rfl]
    have h4 : 0 ≤ lam0 ^ 2 - 1 := by
      rw [hlam0]; have : 0 ≤ c / n := by positivity
      nlinarith
    calc lam0 ^ (n - 2) * (lam0 ^ 2 - 1) ≤ Real.exp c * ((2 * c + c ^ 2) / n) :=
          mul_le_mul h2 h3 h4 (Real.exp_pos c).le
      _ = Real.exp c * (2 * c + c ^ 2) / n := by ring
      _ ≤ 1 := by rw [div_le_one hn0]; exact hbig
  have hg2 : 1 ≤ (2 : ℝ) ^ (n - 2) * ((2 : ℝ) ^ 2 - 1) := by
    have : (1 : ℝ) ≤ 2 ^ (n - 2) := one_le_pow₀ (by norm_num)
    nlinarith
  have hcont : ContinuousOn (fun x : ℝ => x ^ (n - 2) * (x ^ 2 - 1)) (Set.Icc lam0 2) := by
    fun_prop
  obtain ⟨x, hx, hxg⟩ := intermediate_value_Icc hlam02 hcont ⟨hg0, hg2⟩
  exact ⟨x, hx.1, hxg⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_400698.main) := by
  intro H
  obtain ⟨C, N, hC, H'⟩ := H 1
  set c : ℝ := C + 1 with hc
  have hc1 : 1 ≤ c := by linarith
  set n : ℕ := max (max N 3) ⌈Real.exp c * (2 * c + c ^ 2)⌉₊ with hn
  have hnN : N ≤ n := (le_max_left _ _).trans (le_max_left _ _)
  have hn3 : 3 ≤ n := (le_max_right _ _).trans (le_max_left _ _)
  have hbig : Real.exp c * (2 * c + c ^ 2) ≤ n :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  have hn0 : 0 < n := by omega
  obtain ⟨lam, hlam1, hroot⟩ := son52_root n hn3 c hc1 hbig
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hlam0 : 0 ≤ lam := by
    have : 0 ≤ c / n := by positivity
    linarith
  have hBA : ∀ i j, son52_Bm n i j = 1 → son52_sh n i j = 0 := by
    intro i j h
    unfold son52_Bm at h
    split_ifs at h with h1
    · unfold son52_sh
      rw [if_neg]
      rw [h1.2, h1.1]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · norm_num at h
  have hbin : ∀ (M : Matrix (Fin n) (Fin n) ℝ), (∀ i j, M i j = 0 ∨ M i j = 1) → binary M := fun M h => h
  have hnc : Set.ncard {ij : Fin n × Fin n | son52_Bm n ij.1 ij.2 = 1} ≤ 1 := by
    have hsub : {ij : Fin n × Fin n | son52_Bm n ij.1 ij.2 = 1} ⊆ {(⟨1, by omega⟩, ⟨0, hn0⟩)} := by
      rintro ⟨i, j⟩ h
      simp only [Set.mem_setOf_eq, son52_Bm] at h
      split_ifs at h with h1
      · simp only [Set.mem_singleton_iff, Prod.mk.injEq]
        exact ⟨Fin.ext h1.1, Fin.ext h1.2⟩
      · norm_num at h
    calc _ ≤ Set.ncard ({(⟨1, by omega⟩, ⟨0, hn0⟩)} : Set (Fin n × Fin n)) :=
          Set.ncard_le_ncard hsub (Set.finite_singleton _)
      _ = 1 := Set.ncard_singleton _
  have key := H' n hnN (son52_sh n) (son52_Bm n)
    (fun i j => by unfold son52_sh; split_ifs <;> simp)
    (fun i j => by unfold son52_Bm; split_ifs <;> simp)
    (son52_sh_irr n hn0) (son52_shB_irr n hn0) hBA (by exact_mod_cast hnc)
  have hge : lam ≤ radius (son52_sh n + son52_Bm n) := by
    refine son52_rad_ge n _ lam hlam0 (fun j : Fin n => son52_w (lam : ℂ) j.val) ?_ (son52_eig n hn3 lam hroot)
    intro h0
    have := congrFun h0 ⟨0, hn0⟩
    simp [son52_w] at this
  have hle := son52_rad_le n hn0
  have h1 : c / n ≤ radius (son52_sh n + son52_Bm n) - radius (son52_sh n) := by linarith
  have h2 := (le_abs_self _).trans key
  have h3 : c / n ≤ C * ((1 : ℕ) : ℝ) / n := h1.trans h2
  rw [div_le_div_iff_of_pos_right hnR] at h3
  simp at h3
  linarith
