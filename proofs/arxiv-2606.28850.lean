import OMAStatements.S_arxiv_2606_28850
import Mathlib

namespace OMA.S_arxiv_2606_28850

private lemma uniq (a b c p : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 4 ≤ p) (k1 k2 : ℝ)
    (hk1 : 0 < k1) (h12 : k1 < k2) (h1 : turning a b c p k1 = 0) (h2 : turning a b c p k2 = 0) :
    False := by
  have hk2 : 0 < k2 := hk1.trans h12
  have e1 : k1 ^ p = k1 ^ (p - 2) * k1 ^ 2 := by
    have : k1 ^ p = k1 ^ ((p - 2) + 2) := by congr 1; ring
    rw [this, Real.rpow_add hk1, Real.rpow_two]
  have e2 : k2 ^ p = k2 ^ (p - 2) * k2 ^ 2 := by
    have : k2 ^ p = k2 ^ ((p - 2) + 2) := by congr 1; ring
    rw [this, Real.rpow_add hk2, Real.rpow_two]
  have hu : k1 ^ (p - 2) ≤ k2 ^ (p - 2) := Real.rpow_le_rpow hk1.le h12.le (by linarith)
  unfold turning at h1 h2
  rw [e1] at h1
  rw [e2] at h2
  generalize k1 ^ (p - 2) = u1 at *
  generalize k2 ^ (p - 2) = u2 at *
  have hsq : 0 < k2 ^ 2 - k1 ^ 2 := by nlinarith
  have key : a * (k2 ^ 2 - k1 ^ 2) + k1 ^ 2 * k2 ^ 2 * (k2 ^ 2 - k1 ^ 2) / 16 +
      (2 * b / (p + 2)) * (k1 ^ 2 * k2 ^ 2 * (u2 - u1)) = 0 := by
    linear_combination (-(k2 ^ 2)) * h1 + k1 ^ 2 * h2
  have t1 : 0 ≤ a * (k2 ^ 2 - k1 ^ 2) := mul_nonneg ha hsq.le
  have t2 : 0 < k1 ^ 2 * k2 ^ 2 * (k2 ^ 2 - k1 ^ 2) / 16 := by positivity
  have t3 : 0 ≤ (2 * b / (p + 2)) * (k1 ^ 2 * k2 ^ 2 * (u2 - u1)) := by
    apply mul_nonneg
    · apply div_nonneg <;> linarith
    · apply mul_nonneg (by positivity) (by linarith)
  linarith

private lemma cont (a b c p : ℝ) (hp : 4 ≤ p) : Continuous (turning a b c p) := by
  have hc : Continuous fun t : ℝ => t ^ p := Real.continuous_rpow_const (by linarith)
  show Continuous fun t : ℝ =>
    -a - c / 4 * t ^ (2 : ℕ) + t ^ (4 : ℕ) / 16 + (2 * b / (p + 2)) * t ^ p
  exact ((continuous_const.sub (continuous_const.mul (continuous_pow 2))).add
    ((continuous_pow 4).div_const 16)).add (continuous_const.mul hc)

private lemma big (a b c p : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 4 ≤ p) :
    ∃ M : ℝ, 4 ≤ M ∧ 0 < turning a b c p M := by
  obtain ⟨s, hs⟩ : ∃ s, s = 4 * |c| + 16 * a + 16 := ⟨_, rfl⟩
  have hs16 : 16 ≤ s := by rw [hs]; nlinarith [abs_nonneg c]
  have hs0 : 0 ≤ s := by linarith
  refine ⟨Real.sqrt s, ?_, ?_⟩
  · by_contra h
    push_neg at h
    nlinarith [Real.sq_sqrt hs0, Real.sqrt_nonneg s]
  · have hM2 : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs0
    have hM4 : Real.sqrt s ^ 4 = s ^ 2 := by
      have : Real.sqrt s ^ 4 = (Real.sqrt s ^ 2) ^ 2 := by ring
      rw [this, hM2]
    have hX : 0 ≤ (2 * b / (p + 2)) * Real.sqrt s ^ p := by
      apply mul_nonneg
      · apply div_nonneg <;> linarith
      · exact Real.rpow_nonneg (Real.sqrt_nonneg s) p
    unfold turning
    rw [hM2, hM4]
    have e : s ^ 2 / 16 = s * (|c| / 4 + a + 1) := by rw [hs]; ring
    have h1 : 0 ≤ s * (|c| - c) := mul_nonneg hs0 (by linarith [le_abs_self c])
    have h2 : 0 ≤ (s - 16) * (a + 1) := mul_nonneg (by linarith) (by linarith)
    nlinarith

private lemma small (b c p : ℝ) (hb : 0 ≤ b) (hp : 4 ≤ p) (hc : 0 < c) :
    ∃ t0 : ℝ, 0 < t0 ∧ t0 ≤ 1 ∧ turning 0 b c p t0 < 0 := by
  obtain ⟨D, hD⟩ : ∃ D, D = 1 / 16 + 2 * b / (p + 2) := ⟨_, rfl⟩
  have hb' : 0 ≤ 2 * b / (p + 2) := by apply div_nonneg <;> linarith
  have hDpos : 0 < D := by rw [hD]; linarith
  have hq : 0 < c / (8 * D) := by positivity
  refine ⟨min 1 (Real.sqrt (c / (8 * D))), lt_min one_pos (Real.sqrt_pos.2 hq),
    min_le_left _ _, ?_⟩
  set t0 := min 1 (Real.sqrt (c / (8 * D))) with ht0
  have ht0pos : 0 < t0 := lt_min one_pos (Real.sqrt_pos.2 hq)
  have h1 : t0 ^ 2 ≤ c / (8 * D) := by
    have : t0 ≤ Real.sqrt (c / (8 * D)) := min_le_right _ _
    calc t0 ^ 2 ≤ Real.sqrt (c / (8 * D)) ^ 2 := pow_le_pow_left₀ ht0pos.le this 2
      _ = c / (8 * D) := Real.sq_sqrt hq.le
  have h2 : t0 ^ 2 * D ≤ c / 8 := by
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have e4 : t0 ^ (4 : ℝ) = t0 ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast]; norm_num
  have h3 : t0 ^ p ≤ t0 ^ (4 : ℕ) := by
    rw [← e4]
    exact Real.rpow_le_rpow_of_exponent_ge ht0pos (min_le_left _ _) hp
  have h5 : (2 * b / (p + 2)) * t0 ^ p ≤ (2 * b / (p + 2)) * t0 ^ (4 : ℕ) :=
    mul_le_mul_of_nonneg_left h3 hb'
  have h6 : t0 ^ 2 * (t0 ^ 2 * D) ≤ t0 ^ 2 * (c / 8) :=
    mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  have h7 : 0 < t0 ^ 2 * c := by positivity
  have h8 : t0 ^ 2 * (t0 ^ 2 * D) = t0 ^ (4 : ℕ) / 16 + (2 * b / (p + 2)) * t0 ^ (4 : ℕ) := by
    rw [hD]; ring
  unfold turning
  linarith

end OMA.S_arxiv_2606_28850

open OMA.S_arxiv_2606_28850 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2606_28850.main := by
  intro ω c b p hb hp hcase
  intro a
  have ha : 0 ≤ a := by
    rcases hcase with h | ⟨h, -, -⟩
    · exact h.le
    · exact h.ge
  have hex : ∃ k : ℝ, 0 < k ∧ turning a b c p k = 0 := by
    obtain ⟨M, hM4, hMpos⟩ := big a b c p ha hb hp
    rcases hcase with h | ⟨h, -, hc⟩
    · have h0 : turning a b c p 0 < 0 := by
        have : turning a b c p 0 = -a := by
          simp [turning, Real.zero_rpow (by linarith : p ≠ 0)]
        rw [this]
        have : 0 < a := h
        linarith
      obtain ⟨k, ⟨hk1, hk2⟩, hk⟩ := intermediate_value_Ioo (by linarith : (0 : ℝ) ≤ M)
        (cont a b c p hp).continuousOn ⟨h0, hMpos⟩
      exact ⟨k, hk1, hk⟩
    · have ha0 : a = 0 := h
      obtain ⟨t0, ht0, ht01, hneg⟩ := small b c p hb hp hc
      have hneg' : turning a b c p t0 < 0 := by rw [ha0]; exact hneg
      obtain ⟨k, ⟨hk1, hk2⟩, hk⟩ := intermediate_value_Ioo (by linarith : t0 ≤ M)
        (cont a b c p hp).continuousOn ⟨hneg', hMpos⟩
      exact ⟨k, ht0.trans hk1, hk⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨k, hk0, hk⟩ := hex
    refine ⟨k, ⟨hk0, hk⟩, ?_⟩
    rintro y ⟨hy0, hy⟩
    rcases lt_trichotomy y k with h | h | h
    · exact (uniq a b c p ha hb hp y k hy0 h hy hk).elim
    · exact h
    · exact (uniq a b c p ha hb hp k y hk0 h hk hy).elim
  · intro k hk0 hk
    unfold turning at hk
    unfold reaction
    rw [Real.rpow_add_one hk0.ne']
    have hP : 0 ≤ k ^ p := Real.rpow_nonneg hk0.le p
    generalize k ^ p = P at *
    have hq : 0 ≤ b * P * ((p - 2) / (p + 2)) := by
      apply mul_nonneg (mul_nonneg hb hP)
      apply div_nonneg <;> linarith
    have hid : -a * k - c / 2 * k ^ 3 + 3 / 16 * k ^ 5 + b * (P * k) =
        k * (a + k ^ 4 / 16 + b * P * ((p - 2) / (p + 2))) := by
      have hp2 : p + 2 ≠ 0 := by linarith
      obtain ⟨q, hqdef⟩ : ∃ q, q = b * P / (p + 2) := ⟨_, rfl⟩
      have e1 : 2 * b / (p + 2) * P = 2 * q := by rw [hqdef]; field_simp
      have e2 : b * P * ((p - 2) / (p + 2)) = q * (p - 2) := by rw [hqdef]; field_simp
      have e3 : b * (P * k) = q * (p + 2) * k := by rw [hqdef]; field_simp
      rw [e1] at hk
      rw [e2, e3]
      linear_combination (2 * k) * hk
    rw [hid]
    have : 0 < k ^ 4 / 16 := by positivity
    exact mul_pos hk0 (by linarith)
