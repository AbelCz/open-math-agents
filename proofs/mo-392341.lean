import OMAStatements.S_mo_392341
import Mathlib

open scoped BigOperators

theorem OMA.aux392341 (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (hno : ¬ ∃ d : Fin n → ℤ, d ≠ 0 ∧ ∀ i, (∑ j, A i j * d j) ≤ 0) :
    ∃ B : ℤ, ∀ (x : Fin n → ℤ), (∀ i, (∑ j, A i j * x j) ≤ b i) → ∀ j, |x j| ≤ B := by
  by_contra hB
  push_neg at hB
  have hB' : ∀ k : ℕ, ∃ x : Fin n → ℤ, (∀ i, (∑ j, A i j * x j) ≤ b i) ∧ ∃ j, (k : ℤ) < |x j| :=
    fun k => hB k
  choose f hf hfj using hB'
  obtain ⟨s, hs⟩ : ∃ s : ℕ → (Fin m → ℕ), ∀ k i, s k i = (b i - ∑ j, A i j * f k j).toNat :=
    ⟨_, fun _ _ => rfl⟩
  have hpwo := Set.isPWO_of_wellQuasiOrderedLE (Set.univ : Set (Fin m → ℕ))
  obtain ⟨g, hg⟩ := hpwo.exists_monotone_subseq (f := s) (fun _ => Set.mem_univ _)
  -- bound for f (g 0)
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ j, |f (g 0) j| ≤ (M : ℤ) := by
    refine ⟨∑ j, (f (g 0) j).natAbs, fun j => ?_⟩
    have := Finset.single_le_sum (f := fun j => (f (g 0) j).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)
    have h2 : |f (g 0) j| = ((f (g 0) j).natAbs : ℤ) := (Int.natCast_natAbs _).symm
    rw [h2]
    exact_mod_cast this
  apply hno
  refine ⟨fun j => f (g (M + 1)) j - f (g 0) j, ?_, ?_⟩
  · intro h0
    obtain ⟨j, hj⟩ := hfj (g (M + 1))
    have h1 := congrFun h0 j
    simp only [Pi.zero_apply] at h1
    have h2 : f (g (M + 1)) j = f (g 0) j := by linarith
    have h3 := hM j
    rw [h2] at hj
    have h4 : M + 1 ≤ g (M + 1) := by
      have := g.strictMono.id_le (M + 1)
      exact this
    have h5 : ((M + 1 : ℕ) : ℤ) ≤ (g (M + 1) : ℤ) := by exact_mod_cast h4
    push_cast at h5
    linarith
  · intro i
    have hmono := hg (Nat.zero_le (M + 1)) i
    simp only [Function.comp_apply, hs] at hmono
    have h0 := hf (g 0) i
    have h1 := hf (g (M + 1)) i
    have e : ∑ j, A i j * (f (g (M + 1)) j - f (g 0) j)
        = ∑ j, A i j * f (g (M + 1)) j - ∑ j, A i j * f (g 0) j := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [e]
    omega

theorem OMA.solution : type_of% @OMA.S_mo_392341.main := by
  refine ⟨?_, ?_⟩
  · intro m n A b ⟨x0, hx0⟩
    constructor
    · rintro ⟨B, hB⟩ ⟨d, hd, hAd⟩
      obtain ⟨j0, hj0⟩ : ∃ j, d j ≠ 0 := by
        by_contra h
        push_neg at h
        exact hd (funext h)
      have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB x0 hx0 j0)
      have hfeas : ∀ i, (∑ j, A i j * (x0 j + (2 * B + 1) * d j)) ≤ b i := by
        intro i
        have e : ∑ j, A i j * (x0 j + (2 * B + 1) * d j)
            = ∑ j, A i j * x0 j + (2 * B + 1) * ∑ j, A i j * d j := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun j _ => by ring)
        rw [e]
        have := hAd i
        have := hx0 i
        nlinarith
      have h1 := hB _ hfeas j0
      have h2 := hB x0 hx0 j0
      have h3 : (1 : ℤ) ≤ |d j0| := Int.one_le_abs hj0
      have h4 : |(2 * B + 1) * d j0| ≤ 2 * B := by
        have : (2 * B + 1) * d j0 = (x0 j0 + (2 * B + 1) * d j0) - x0 j0 := by ring
        rw [this]
        calc |x0 j0 + (2 * B + 1) * d j0 - x0 j0|
            ≤ |x0 j0 + (2 * B + 1) * d j0| + |x0 j0| := abs_sub _ _
          _ ≤ 2 * B := by linarith
      rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℤ) ≤ 2 * B + 1)] at h4
      nlinarith
    · intro hno
      exact OMA.aux392341 m n A b hno
  · intro B
    refine ⟨!![1; -1], ![|B| + 1, -(|B| + 1)], fun _ => |B| + 1, ?_, ?_⟩
    · intro y
      constructor
      · intro h
        have h0 := h 0
        have h1 := h 1
        simp at h0 h1
        funext j
        fin_cases j
        simp
        linarith
      · rintro rfl i
        fin_cases i <;> simp
    · have := le_abs_self B
      have h2 := abs_nonneg B
      show B < |(|B| + 1)|
      rw [abs_of_nonneg (by linarith)]
      linarith
