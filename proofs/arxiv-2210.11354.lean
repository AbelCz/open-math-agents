import OMAStatements.S_arxiv_2210_11354
import Mathlib

open OMA.S_arxiv_2210_11354


namespace Son68

lemma s_succ (k : ℕ) : s (k + 1) = s k * (s k - 1) + 1 := rfl

lemma s_ge : ∀ k, 2 ≤ s k := by
  intro k
  induction k with
  | zero => simp [s]
  | succ k ih =>
    rw [s_succ]
    obtain ⟨u, hu⟩ : ∃ u, s k = u + 2 := ⟨s k - 2, by omega⟩
    rw [hu]
    have : u + 2 - 1 = u + 1 := by omega
    rw [this]
    nlinarith

lemma s_prod : ∀ n, s n - 1 = ∏ i ∈ Finset.range n, s i := by
  intro n
  induction n with
  | zero => simp [s]
  | succ n ih =>
    rw [s_succ, Nat.add_sub_cancel, Finset.prod_range_succ, ← ih, mul_comm]

lemma s_dvd {i n : ℕ} (h : i < n) : s i ∣ s n - 1 := by
  rw [s_prod]; exact Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr h)

lemma s_coprime {i n : ℕ} (h : i < n) : Nat.Coprime (s i) (s n) := by
  obtain ⟨c, hc⟩ := s_dvd h
  have h2 : s n = s i * c + 1 := by
    have := s_ge n; omega
  rw [h2]; simp

lemma s_odd {k : ℕ} (hk : 1 ≤ k) : s k % 2 = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [s_succ]
  have h := Nat.even_mul_pred_self (s m)
  rcases h with ⟨r, hr⟩
  omega

lemma s_mod8 : ∀ k, 1 ≤ k → s k % 8 = if k % 2 = 1 then 3 else 7 := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => simp [s]
  | succ k hk ih =>
    rw [s_succ]
    have h2 : (k + 1) % 2 = 1 ↔ ¬ (k % 2 = 1) := by omega
    by_cases hp : k % 2 = 1
    · rw [if_pos hp] at ih
      rw [if_neg (by omega)]
      obtain ⟨q, hq⟩ : ∃ q, s k = 8 * q + 3 := ⟨s k / 8, by omega⟩
      rw [hq]
      have : 8 * q + 3 - 1 = 8 * q + 2 := by omega
      rw [this]
      have : (8 * q + 3) * (8 * q + 2) + 1 = 8 * (8 * q * q + 5 * q) + 7 := by ring
      omega
    · rw [if_neg hp] at ih
      rw [if_pos (by omega)]
      obtain ⟨q, hq⟩ : ∃ q, s k = 8 * q + 7 := ⟨s k / 8, by omega⟩
      rw [hq]
      have : 8 * q + 7 - 1 = 8 * q + 6 := by omega
      rw [this]
      have : (8 * q + 7) * (8 * q + 6) + 1 = 8 * (8 * q * q + 13 * q + 5) + 3 := by ring
      omega

lemma s_sum : ∀ n, (∑ i ∈ Finset.range n, (s n - 1) / s i) + 2 = s n := by
  intro n
  induction n with
  | zero => simp [s]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 : ∀ i ∈ Finset.range n, (s (n + 1) - 1) / s i = s n * ((s n - 1) / s i) := by
      intro i hi
      rw [s_succ, Nat.add_sub_cancel]
      exact Nat.mul_div_assoc _ (s_dvd (Finset.mem_range.mp hi))
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
    have h2 : (s (n + 1) - 1) / s n = s n - 1 := by
      rw [s_succ, Nat.add_sub_cancel]
      exact Nat.mul_div_cancel_left _ (by have := s_ge n; omega)
    rw [h2, s_succ]
    obtain ⟨u, hu⟩ : ∃ u, s n = u + 2 := ⟨s n - 2, by have := s_ge n; omega⟩
    have hs : ∑ i ∈ Finset.range n, (s n - 1) / s i = u := by omega
    rw [hs, hu]
    have : u + 2 - 1 = u + 1 := by omega
    rw [this]
    ring

end Son68

namespace Son68

lemma s_lt (k : ℕ) : s k < s (k + 1) := by
  have := s_ge k
  rw [s_succ]
  obtain ⟨u, hu⟩ : ∃ u, s k = u + 2 := ⟨s k - 2, by omega⟩
  rw [hu]
  have : u + 2 - 1 = u + 1 := by omega
  rw [this]; nlinarith

lemma s_ge7 : ∀ n, 2 ≤ n → 7 ≤ s n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih => have := s_lt k; omega

/-- parametrisation in the even case -/
lemma even_param {t : ℕ} (h : t % 8 = 7) :
    ∃ q, t = 8 * q + 7 ∧ (t ^ 2 - t + 2) = 4 * (16 * q ^ 2 + 26 * q + 11) := by
  refine ⟨t / 8, by omega, ?_⟩
  obtain ⟨q, hq⟩ : ∃ q, t = 8 * q + 7 := ⟨t / 8, by omega⟩
  subst hq
  have e : (8 * q + 7) / 8 = q := by omega
  rw [e]
  have h1 : (8 * q + 7) ^ 2 = 64 * q ^ 2 + 112 * q + 49 := by ring
  rw [h1]
  generalize q ^ 2 = r
  omega

lemma odd_param {t : ℕ} (h : t % 8 = 3) :
    ∃ q, t = 8 * q + 3 ∧ (t ^ 2 - 3 * t + 4) = 4 * (16 * q ^ 2 + 6 * q + 1) := by
  refine ⟨t / 8, by omega, ?_⟩
  obtain ⟨q, hq⟩ : ∃ q, t = 8 * q + 3 := ⟨t / 8, by omega⟩
  subst hq
  have e : (8 * q + 3) / 8 = q := by omega
  rw [e]
  have h1 : (8 * q + 3) ^ 2 = 64 * q ^ 2 + 48 * q + 9 := by ring
  rw [h1]
  generalize q ^ 2 = r
  omega

end Son68

namespace Son68

lemma facts {n : ℕ} (hn : 2 ≤ n) :
    7 ≤ s n ∧ s n % 2 = 1 ∧ top n % 2 = 1 ∧
    (Even n → 4 * top n + s n = s n ^ 2 + 2) ∧
    (¬ Even n → 4 * top n + 3 * s n = s n ^ 2 + 4) ∧
    (Even n → 4 ∣ s n ^ 2 - s n + 2) ∧ (¬ Even n → 4 ∣ s n ^ 2 - 3 * s n + 4) := by
  have h7 := s_ge7 n hn
  have hm := s_mod8 n (by omega)
  have hle : s n ≤ s n ^ 2 := by nlinarith
  have hle3 : 3 * s n ≤ s n ^ 2 := by nlinarith
  by_cases he : Even n
  · have h0 : n % 2 = 0 := Nat.even_iff.mp he
    rw [if_neg (by omega)] at hm
    obtain ⟨q, hq, hQ⟩ := even_param hm
    have htop : top n = 16 * q ^ 2 + 26 * q + 11 := by
      unfold top
      rw [if_pos he, hQ]
      exact Nat.mul_div_cancel_left _ (by norm_num)
    rw [htop]
    refine ⟨h7, by omega, ?_, ?_, ?_, ?_, ?_⟩
    · generalize q ^ 2 = r; omega
    · intro _
      generalize s n ^ 2 = r at *
      generalize q ^ 2 = r2 at *
      omega
    · intro h; exact absurd he h
    · intro _; exact ⟨_, hQ⟩
    · intro h; exact absurd he h
  · have h0 : n % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one n with h | h
      · exact absurd (Nat.even_iff.mpr h) he
      · exact h
    rw [if_pos h0] at hm
    obtain ⟨q, hq, hQ⟩ := odd_param hm
    have htop : top n = 16 * q ^ 2 + 6 * q + 1 := by
      unfold top
      rw [if_neg he, hQ]
      exact Nat.mul_div_cancel_left _ (by norm_num)
    rw [htop]
    refine ⟨h7, by omega, ?_, ?_, ?_, ?_, ?_⟩
    · generalize q ^ 2 = r; omega
    · intro h; exact absurd h he
    · intro _
      generalize s n ^ 2 = r at *
      generalize q ^ 2 = r2 at *
      omega
    · intro h; exact absurd h he
    · intro _; exact ⟨_, hQ⟩

end Son68

namespace Son68

lemma defs {n w : ℕ} (hw : s n = w + 2) :
    an n = w * top n + (w + 1) ∧ x n = (w + 1) * top n + (w + 2) ∧
    d n = (w + 1) * ((w + 1) * top n + (w + 2)) := by
  have e1 : w + 2 - 2 = w := by omega
  have e2 : w + 2 - 1 = w + 1 := by omega
  have a1 : an n = w * top n + (w + 1) := by
    unfold an; rw [hw, e1, e2]
  have a2 : x n = (w + 1) * top n + (w + 2) := by
    unfold x; rw [a1]; ring
  refine ⟨a1, a2, ?_⟩
  unfold d; rw [hw, e2]; rw [← a2]

lemma a_lt_eq {n i : ℕ} (h : i < n) : a n i = ((s n - 1) / s i) * x n := by
  unfold a; rw [if_pos h]
  obtain ⟨c, hc⟩ := s_dvd h
  have hp : 0 < s i := by have := s_ge i; omega
  have hd : d n = (s n - 1) * x n := rfl
  rw [hd, hc, mul_assoc, Nat.mul_div_cancel_left _ hp, Nat.mul_div_cancel_left _ hp]

lemma a_n (n : ℕ) : a n n = an n := by unfold a; simp
lemma a_succ (n : ℕ) : a n (n + 1) = top n := by unfold a; simp

lemma sdvd_d {n i : ℕ} (h : i < n) : s i ∣ d n := by
  have hd : d n = (s n - 1) * x n := rfl
  rw [hd]; exact Dvd.dvd.mul_right (s_dvd h) _

lemma sum_a {n : ℕ} : ∑ i ∈ Finset.range n, a n i = (s n - 2) * x n := by
  rw [Finset.sum_congr rfl (fun i hi => a_lt_eq (Finset.mem_range.mp hi)), ← Finset.sum_mul]
  have := s_sum n
  congr 1; omega

lemma a_dvd_d {n i : ℕ} (h : i < n) : a n i ∣ d n := by
  unfold a; rw [if_pos h]; exact Nat.div_dvd_of_dvd (sdvd_d h)

lemma cop1 {n w g : ℕ} (hn : 2 ≤ n) (hw : s n = w + 2) (hg1 : g ∣ top n) (hg2 : g ∣ an n) :
    g = 1 := by
  obtain ⟨h7, hSo, hTo, hE, hO, -, -⟩ := facts hn
  obtain ⟨hA, -, -⟩ := defs hw
  have h3 : g ∣ w + 1 := by
    rw [hA] at hg2
    exact (Nat.dvd_add_right (Dvd.dvd.mul_left hg1 w)).mp hg2
  have h4 : g ∣ 2 := by
    by_cases he : Even n
    · have := hE he
      rw [hw] at this
      have e : 4 * top n = (w + 1) * (w + 2) + 2 := by nlinarith
      have : g ∣ (w + 1) * (w + 2) + 2 := e ▸ Dvd.dvd.mul_left hg1 4
      exact (Nat.dvd_add_right (Dvd.dvd.mul_right h3 _)).mp this
    · have := hO he
      rw [hw] at this
      have e : 4 * top n = w * (w + 1) + 2 := by nlinarith
      have : g ∣ w * (w + 1) + 2 := e ▸ Dvd.dvd.mul_left hg1 4
      exact (Nat.dvd_add_right (Dvd.dvd.mul_left h3 _)).mp this
  have : g ≤ 2 := Nat.le_of_dvd (by norm_num) h4
  interval_cases g
  · simp at h4
  · rfl
  · omega

lemma cop2 {n w g : ℕ} (hn : 2 ≤ n) (hw : s n = w + 2) (hg1 : g ∣ top n) (hg2 : g ∣ s n) :
    g = 1 := by
  obtain ⟨h7, hSo, hTo, hE, hO, -, -⟩ := facts hn
  by_cases he : Even n
  · have h := hE he
    have h4 : g ∣ 2 := by
      have : g ∣ s n ^ 2 + 2 := h ▸ dvd_add (Dvd.dvd.mul_left hg1 4) hg2
      exact (Nat.dvd_add_right (Dvd.dvd.pow hg2 (by norm_num))).mp this
    have : g ≤ 2 := Nat.le_of_dvd (by norm_num) h4
    interval_cases g
    · simp at h4
    · rfl
    · omega
  · have h := hO he
    have h4 : g ∣ 4 := by
      have : g ∣ s n ^ 2 + 4 := h ▸ dvd_add (Dvd.dvd.mul_left hg1 4) (Dvd.dvd.mul_left hg2 3)
      exact (Nat.dvd_add_right (Dvd.dvd.pow hg2 (by norm_num))).mp this
    have : g ≤ 4 := Nat.le_of_dvd (by norm_num) h4
    interval_cases g
    · simp at h4
    · rfl
    · omega
    · omega
    · omega

end Son68

namespace Son68

theorem mainpf : ∀ n : ℕ, 2 ≤ n →
    (Even n → 4 ∣ s n ^ 2 - s n + 2) ∧ (¬ Even n → 4 ∣ s n ^ 2 - 3 * s n + 4) ∧
    (∀ i < n, s i ∣ d n) ∧
    (∀ i ≤ n + 1, 0 < a n i) ∧
    (∀ j ≤ n + 1, ∀ g : ℕ, (∀ i ≤ n + 1, i ≠ j → g ∣ a n i) → g = 1) ∧
    d n = s n * a n n + a n (n + 1) ∧
    d n - ∑ i ∈ Finset.range n, a n i = x n ∧
    (Even n → d n = ∑ i ∈ Finset.Ico 1 n, a n i + a n n +
      (s n ^ 2 - 2 * s n + 7) / 2 * a n (n + 1)) ∧
    (¬ Even n → d n = ∑ i ∈ Finset.Ico 1 n, a n i + 2 * a n n +
      (s n ^ 2 - 4 * s n + 11) / 2 * a n (n + 1)) := by
  intro n hn
  obtain ⟨h7, hSo, hTo, hE, hO, h1, h2⟩ := facts hn
  obtain ⟨w, hw⟩ : ∃ w, s n = w + 2 := ⟨s n - 2, by omega⟩
  obtain ⟨hA, hX, hD⟩ := defs hw
  have hTpos : 0 < top n := by omega
  have hXpos : 0 < x n := by rw [hX]; positivity
  have hdpos : 0 < d n := by rw [hD, ← hX]; positivity
  have hr : ∑ i ∈ Finset.range n, a n i = a n 0 + ∑ i ∈ Finset.Ico 1 n, a n i := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n)]
  have hsum := sum_a (n := n)
  have hw5 : 5 ≤ w := by omega
  obtain ⟨u, hu⟩ : ∃ u, w = 2 * u + 1 := ⟨w / 2, by omega⟩
  have ha0 : a n 0 = (u + 1) * x n := by
    rw [a_lt_eq (by omega : 0 < n)]
    have : s 0 = 2 := rfl
    rw [this, hw]
    congr 1
    omega
  have hsum' : (u + 1) * x n + ∑ i ∈ Finset.Ico 1 n, a n i = w * x n := by
    rw [← ha0, ← hr, hsum, hw]; rfl
  have hsubw : s n - 2 = w := by omega
  refine ⟨h1, h2, fun i hi => sdvd_d hi, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rcases lt_trichotomy i n with h | h | h
    · rw [a_lt_eq h]
      have hp : 0 < s i := by have := s_ge i; omega
      have : 0 < s n - 1 := by omega
      have h0 : 0 < (s n - 1) / s i := Nat.div_pos (Nat.le_of_dvd this (s_dvd h)) hp
      positivity
    · subst h; rw [a_n, hA]; positivity
    · have : i = n + 1 := by omega
      subst this; rw [a_succ]; exact hTpos
  · intro j hj g hg
    have hgn : ∀ i ≤ n + 1, i ≠ j → g ∣ a n i := hg
    have hd0 : j ≠ 0 → g ∣ d n := fun hj0 => by
      have := hg 0 (by omega) (Ne.symm hj0)
      exact dvd_trans this (a_dvd_d (by omega : 0 < n))
    have hdd : d n = s n * an n + top n := by rw [hD, hw, hA]; ring
    rcases lt_trichotomy j n with h | h | h
    · have e1 := hg n (by omega) (by omega)
      have e2 := hg (n + 1) (by omega) (by omega)
      rw [a_n] at e1; rw [a_succ] at e2
      exact cop1 hn hw e2 e1
    · have e2 := hg (n + 1) (by omega) (by omega)
      rw [a_succ] at e2
      have e3 := hg 0 (by omega) (by omega)
      have e3' : g ∣ d n := dvd_trans e3 (a_dvd_d (by omega : 0 < n))
      rw [hdd] at e3'
      have e4 : g ∣ s n * an n := (Nat.dvd_add_left e2).mp e3'
      have hc : Nat.Coprime g (s n) :=
        cop2 hn hw (dvd_trans (Nat.gcd_dvd_left _ _) e2) (Nat.gcd_dvd_right _ _)
      have e5 : g ∣ an n := hc.dvd_of_dvd_mul_left e4
      exact cop1 hn hw e2 e5
    · have : j = n + 1 := by omega
      subst this
      have e1 := hg n (by omega) (by omega)
      rw [a_n] at e1
      have e3 := hg 0 (by omega) (by omega)
      have e3' : g ∣ d n := dvd_trans e3 (a_dvd_d (by omega : 0 < n))
      rw [hdd] at e3'
      have e2 : g ∣ top n := (Nat.dvd_add_right (Dvd.dvd.mul_left e1 _)).mp e3'
      exact cop1 hn hw e2 e1
  · rw [a_n, a_succ, hD, hw, hA]; ring
  · rw [hsum, hsubw, hD, ← hX]
    generalize x n = X
    rw [add_mul, one_mul, Nat.add_sub_cancel_left]
  · intro he
    have hT := hE he
    rw [hw] at hT
    have hT' : 2 * top n = 2 * u ^ 2 + 5 * u + 4 := by
      subst hu; nlinarith
    have hc : (s n ^ 2 - 2 * s n + 7) / 2 = 2 * u ^ 2 + 4 * u + 5 := by
      have : s n ^ 2 - 2 * s n + 7 = 4 * u ^ 2 + 8 * u + 10 := by
        have e : s n ^ 2 = 4 * u ^ 2 + 12 * u + 9 := by rw [hw, hu]; ring
        have : 2 * s n = 4 * u + 6 := by omega
        rw [this, e]
        generalize u ^ 2 = r; omega
      rw [this]; generalize u ^ 2 = r; omega
    rw [hc, a_n, a_succ, hA, hD]
    have hxx : x n = (w + 1) * top n + (w + 2) := hX
    subst hu
    have hZ : ∑ i ∈ Finset.Ico 1 n, a n i = u * x n := by
      have e : (2 * u + 1) * x n = (u + 1) * x n + u * x n := by ring
      rw [e] at hsum'
      exact Nat.add_left_cancel hsum'
    rw [hZ, hxx]
    linarith [hT']
  · intro he
    have hT := hO he
    rw [hw] at hT
    have hT' : 2 * top n = 2 * u ^ 2 + 3 * u + 2 := by
      subst hu; nlinarith
    have hc : (s n ^ 2 - 4 * s n + 11) / 2 = 2 * u ^ 2 + 2 * u + 4 := by
      have : s n ^ 2 - 4 * s n + 11 = 4 * u ^ 2 + 4 * u + 8 := by
        have e : s n ^ 2 = 4 * u ^ 2 + 12 * u + 9 := by rw [hw, hu]; ring
        have : 4 * s n = 8 * u + 12 := by omega
        have hh : 4 * s n ≤ s n ^ 2 := by nlinarith
        rw [this, e] at *
        generalize u ^ 2 = r at *; omega
      rw [this]; generalize u ^ 2 = r; omega
    rw [hc, a_n, a_succ, hA, hD]
    have hxx : x n = (w + 1) * top n + (w + 2) := hX
    subst hu
    have hZ : ∑ i ∈ Finset.Ico 1 n, a n i = u * x n := by
      have e : (2 * u + 1) * x n = (u + 1) * x n + u * x n := by ring
      rw [e] at hsum'
      exact Nat.add_left_cancel hsum'
    rw [hZ, hxx]
    linarith [hT']

end Son68

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_11354.main := @Son68.mainpf
