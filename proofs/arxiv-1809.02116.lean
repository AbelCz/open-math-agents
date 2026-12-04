import OMAStatements.S_arxiv_1809_02116

namespace OMA.Aux1809

open OMA.S_arxiv_1809_02116

theorem rootlem (N : ℕ) (hN : 0 < N) (w : ℂ) (hw : w ^ N = 1) :
    ∃! r : ℕ, r < N ∧ w = root N ^ r := by
  have hp : IsPrimitiveRoot (root N) N := Complex.isPrimitiveRoot_exp N hN.ne'
  haveI : NeZero N := ⟨hN.ne'⟩
  obtain ⟨r, hr, hr'⟩ := hp.eq_pow_of_pow_eq_one hw
  refine ⟨r, ⟨hr, hr'.symm⟩, ?_⟩
  rintro s ⟨hs, hs'⟩
  exact hp.pow_inj hs hr (hs'.symm.trans hr'.symm)

theorem powlem (N : ℕ) (z : Values) (h : (N : ℤ) • z = 0) : asComplex z ^ N = 1 := by
  rw [natCast_zsmul] at h
  have h2 : (Additive.toMul z : ℂˣ) ^ N = 1 := by
    have := congrArg Additive.toMul h
    simpa using this
  have h3 := congrArg (fun u : ℂˣ => (u : ℂ)) h2
  simpa [asComplex] using h3

theorem gen_smul {n : ℕ} (m : Fin n → ℕ) (i : Fin n) :
    ((m i : ℕ) : ℤ) • generator m i = 0 := by
  ext j
  by_cases h : j = i
  · subst h
    simp [generator]
  · simp [generator, Pi.single_apply, h]

theorem decomp {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i) (x : CyclicProduct m) :
    x = ∑ i, (((x i).val : ℕ) : ℤ) • generator m i := by
  ext j
  haveI : NeZero (m j) := ⟨(hm j).ne'⟩
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp [generator]
  · intro i _ hij
    simp [generator, Pi.single_eq_of_ne (Ne.symm hij)]
  · simp

theorem bez {A : Type*} [AddCommGroup A] (z : A) (a b c d : ℤ) (h1 : c • z = 0)
    (h2 : d • z = 0) : (a * c + b * d) • z = 0 := by
  rw [add_smul, mul_smul, mul_smul, h1, h2]; simp

theorem mulsm {A : Type*} [AddCommGroup A] (z : A) (a b : ℤ) : (a * b) • z = a • b • z :=
  mul_smul a b z

theorem two' {A : Type*} [AddCommGroup A] (z : A) : (2 : ℤ) • z = (2 : ℕ) • z := by
  rw [two_smul, two_nsmul]

end OMA.Aux1809

open OMA.Aux1809 OMA.S_arxiv_1809_02116 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1809_02116.main := by
  intro n m hm Q
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have hpos : 0 < Nat.gcd 2 (m i) * m i :=
      Nat.mul_pos (Nat.gcd_pos_of_pos_left _ (by norm_num)) (hm i)
    apply rootlem _ hpos
    apply powlem
    have h1 : (((m i : ℕ) : ℤ) * ((m i : ℕ) : ℤ)) • Q (generator m i) = 0 := by
      rw [← QuadraticMap.map_smul, gen_smul, QuadraticMap.map_zero]
    have h2 : ((m i : ℕ) : ℤ) • (2 : ℤ) • Q (generator m i) = 0 := by
      have := QuadraticMap.polar_smul_left Q ((m i : ℕ) : ℤ) (generator m i) (generator m i)
      rw [gen_smul, QuadraticMap.polar_zero_left, QuadraticMap.polar_self] at this
      have e2 : (2 : ℤ) • Q (generator m i) = (2 : ℕ) • Q (generator m i) := two' _
      rw [e2]
      exact this.symm
    have hb := Nat.gcd_eq_gcd_ab 2 (m i)
    have : ((Nat.gcd 2 (m i) * m i : ℕ) : ℤ) =
        (Nat.gcdA 2 (m i)) * (((m i : ℕ) : ℤ) * 2) +
          (Nat.gcdB 2 (m i)) * (((m i : ℕ) : ℤ) * ((m i : ℕ) : ℤ)) := by
      push_cast; rw [hb]; push_cast; ring
    rw [this]
    exact bez _ _ _ _ _ (by rw [mulsm]; exact h2) h1
  · intro i j hij
    have hpos : 0 < Nat.gcd (m i) (m j) := Nat.gcd_pos_of_pos_left _ (hm i)
    apply rootlem _ hpos
    apply powlem
    have h1 : ((m i : ℕ) : ℤ) • QuadraticMap.polar Q (generator m i) (generator m j) = 0 := by
      rw [← QuadraticMap.polar_smul_left, gen_smul, QuadraticMap.polar_zero_left]
    have h2 : ((m j : ℕ) : ℤ) • QuadraticMap.polar Q (generator m i) (generator m j) = 0 := by
      rw [← QuadraticMap.polar_smul_right, gen_smul, QuadraticMap.polar_comm,
        QuadraticMap.polar_zero_left]
    have hb := Nat.gcd_eq_gcd_ab (m i) (m j)
    rw [hb, mul_comm, mul_comm (m j : ℤ)]
    exact bez _ _ _ _ _ h1 h2
  · intro Q' hgen hpol
    classical
    have hpol' : ∀ i j, i ≠ j → QuadraticMap.polar Q (generator m i) (generator m j) =
        QuadraticMap.polar Q' (generator m i) (generator m j) := by
      intro i j hij
      rcases lt_or_gt_of_ne hij with h | h
      · exact hpol i j h
      · rw [QuadraticMap.polar_comm, hpol j i h, QuadraticMap.polar_comm]
    refine QuadraticMap.ext fun x => ?_
    rw [decomp m hm x, QuadraticMap.map_sum, QuadraticMap.map_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      rw [QuadraticMap.map_smul, QuadraticMap.map_smul, hgen]
    · apply Finset.sum_congr rfl
      intro ij hij
      induction ij using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := by
          simpa using (Finset.mem_filter.mp hij).2
        simp only [Sym2.map_pair_eq, QuadraticMap.polarSym2_sym2Mk, QuadraticMap.polar_smul_left,
          QuadraticMap.polar_smul_right, hpol' a b hab]
