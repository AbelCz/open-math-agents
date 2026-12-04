import OMAStatements.S_arxiv_2306_03200
import Mathlib

-- Credit: @AbelCz

open OMA.S_arxiv_2306_03200

lemma e8_sub2 {x w : Fin 8 → ℤ} (hx : InE8 x) (hw : InE8 w) : InE8 (fun i => x i - 2 * w i) := by
  refine ⟨?_, ?_⟩
  · rcases hx.1 with h | h
    · exact Or.inl fun i => (h i).sub (even_two_mul _)
    · exact Or.inr fun i => (h i).sub_even (even_two_mul _)
  · have : ∑ i, (x i - 2 * w i) = ∑ i, x i - 2 * ∑ i, w i := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
    rw [this]
    exact dvd_sub hx.2 (dvd_mul_of_dvd_right hw.2 2)

lemma e8_neg {w : Fin 8 → ℤ} (hw : InE8 w) : InE8 (fun i => - w i) := by
  refine ⟨?_, ?_⟩
  · rcases hw.1 with h | h
    · exact Or.inl fun i => (h i).neg
    · exact Or.inr fun i => (h i).neg
  · rw [Finset.sum_neg_distrib]; exact (dvd_neg).2 hw.2

lemma e8_add {w1 w2 : Fin 8 → ℤ} (h1 : InE8 w1) (h2 : InE8 w2) :
    InE8 (fun i => w1 i + w2 i) := by
  refine ⟨?_, ?_⟩
  · rcases h1.1 with a | a <;> rcases h2.1 with b | b
    · exact Or.inl fun i => (a i).add (b i)
    · exact Or.inr fun i => (a i).add_odd (b i)
    · exact Or.inr fun i => (a i).add_even (b i)
    · exact Or.inl fun i => (a i).add_odd (b i)
  · rw [Finset.sum_add_distrib]; exact dvd_add h1.2 h2.2

lemma e8_sq8 {w : Fin 8 → ℤ} (hw : InE8 w) : 8 ∣ ∑ i, w i ^ 2 := by
  rcases hw.1 with h | h
  · have h1 : ∀ i ∈ Finset.univ, (8 : ℤ) ∣ w i ^ 2 - 2 * w i := by
      intro i _
      obtain ⟨c, hc⟩ := h i
      rw [hc]
      have : c + c = 2 * c := by ring
      rw [this]
      have : (2 * c) ^ 2 - 2 * (2 * c) = 8 * (c * (c - 1) / 2) := by
        have h2 : (2 : ℤ) ∣ c * (c - 1) := by
          have := Int.even_mul_pred_self c
          exact even_iff_two_dvd.1 this
        obtain ⟨t, ht⟩ := h2
        rw [ht]; simp; nlinarith
      rw [this]; exact dvd_mul_right _ _
    have h2 := Finset.dvd_sum h1
    have : ∑ i, w i ^ 2 = ∑ i, (w i ^ 2 - 2 * w i) + 2 * ∑ i, w i := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum]; ring
    rw [this]
    refine dvd_add h2 ?_
    obtain ⟨t, ht⟩ := hw.2
    rw [ht]; exact ⟨t, by ring⟩
  · have h1 : ∀ i ∈ Finset.univ, (8 : ℤ) ∣ w i ^ 2 - 1 := by
      intro i _
      obtain ⟨c, hc⟩ := h i
      rw [hc]
      have : (2 * c + 1) ^ 2 - 1 = 4 * (c * (c + 1)) := by ring
      rw [this]
      have h2 : (2 : ℤ) ∣ c * (c + 1) := even_iff_two_dvd.1 (Int.even_mul_succ_self c)
      obtain ⟨t, ht⟩ := h2
      rw [ht]; exact ⟨t, by ring⟩
    have h2 := Finset.dvd_sum h1
    have : ∑ i, w i ^ 2 = ∑ i, (w i ^ 2 - 1) + 8 := by
      rw [Finset.sum_sub_distrib]; simp
    rw [this]
    exact dvd_add h2 (dvd_refl _)

lemma e8_mul4 {u w : Fin 8 → ℤ} (hu : InE8 u) (hw : InE8 w) : 4 ∣ ∑ i, u i * w i := by
  rcases hu.1 with a | a <;> rcases hw.1 with b | b
  · apply Finset.dvd_sum
    intro i _
    obtain ⟨p, hp⟩ := a i
    obtain ⟨q, hq⟩ := b i
    rw [hp, hq]; exact ⟨p * q, by ring⟩
  · have h1 : ∀ i ∈ Finset.univ, (4 : ℤ) ∣ u i * w i - u i := by
      intro i _
      obtain ⟨p, hp⟩ := a i
      obtain ⟨q, hq⟩ := b i
      rw [hp, hq]; exact ⟨p * q, by ring⟩
    have : ∑ i, u i * w i = ∑ i, (u i * w i - u i) + ∑ i, u i := by
      rw [Finset.sum_sub_distrib]; ring
    rw [this]; exact dvd_add (Finset.dvd_sum h1) hu.2
  · have h1 : ∀ i ∈ Finset.univ, (4 : ℤ) ∣ u i * w i - w i := by
      intro i _
      obtain ⟨p, hp⟩ := a i
      obtain ⟨q, hq⟩ := b i
      rw [hp, hq]; exact ⟨p * q, by ring⟩
    have : ∑ i, u i * w i = ∑ i, (u i * w i - w i) + ∑ i, w i := by
      rw [Finset.sum_sub_distrib]; ring
    rw [this]; exact dvd_add (Finset.dvd_sum h1) hw.2
  · have h1 : ∀ i ∈ Finset.univ, (4 : ℤ) ∣ (u i - 1) * (w i - 1) := by
      intro i _
      obtain ⟨p, hp⟩ := a i
      obtain ⟨q, hq⟩ := b i
      rw [hp, hq]; exact ⟨p * q, by ring⟩
    have : ∑ i, u i * w i = ∑ i, (u i - 1) * (w i - 1) + ∑ i, u i + ∑ i, w i - 8 := by
      have : ∀ i, u i * w i = (u i - 1) * (w i - 1) + u i + w i - 1 := fun i => by ring
      simp only [this, Finset.sum_sub_distrib, Finset.sum_add_distrib]; simp
    rw [this]
    exact dvd_sub (dvd_add (dvd_add (Finset.dvd_sum h1) hu.2) hw.2) (by norm_num)

lemma e8_inv {u w : Fin 8 → ℤ} (hu : InE8 u) (hw : InE8 w) :
    16 ∣ ∑ i, (u i + 2 * w i) ^ 2 - ∑ i, u i ^ 2 := by
  have : ∑ i, (u i + 2 * w i) ^ 2 - ∑ i, u i ^ 2 =
      4 * ∑ i, u i * w i + 4 * ∑ i, w i ^ 2 := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [this]
  obtain ⟨a, ha⟩ := e8_mul4 hu hw
  obtain ⟨b, hb⟩ := e8_sq8 hw
  rw [ha, hb]; exact ⟨a + 2 * b, by ring⟩

lemma sumsq_ite (f : Fin 8 → ℤ) (j : Fin 8) (A : ℤ) :
    ∑ i, (f i - if i = j then A else 0) ^ 2 = ∑ i, f i ^ 2 - 2 * A * f j + A ^ 2 := by
  have h : ∀ i, (f i - if i = j then A else 0) ^ 2 =
      f i ^ 2 + (if i = j then A ^ 2 - 2 * A * f j else 0) := by
    intro i
    by_cases hi : i = j
    · subst hi; simp; ring
    · simp [hi]
  simp only [h, Finset.sum_add_distrib]
  simp
  ring

lemma sum_ite_fin (j : Fin 8) (A : ℤ) : ∑ i : Fin 8, (if i = j then A else 0) = A := by
  simp

lemma leafE (x b r : Fin 8 → ℤ) (hx : ∀ i, x i = 2 * (2 * b i + r i)) (s : ℤ) (j : Fin 8)
    (hpar : Even (∑ i, b i + s)) :
    ∃ w : Fin 8 → ℤ, InE8 w ∧
      ∑ i, (x i - 2 * w i) ^ 2 = 4 * ∑ i, r i ^ 2 - 16 * s * r j + 16 * s ^ 2 := by
  refine ⟨fun i => 2 * b i + if i = j then 2 * s else 0, ⟨Or.inl fun i => ?_, ?_⟩, ?_⟩
  · show Even (2 * b i + if i = j then 2 * s else 0)
    by_cases hi : i = j
    · rw [if_pos hi]; exact ⟨b i + s, by ring⟩
    · rw [if_neg hi]; exact ⟨b i, by ring⟩
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_ite_fin]
    obtain ⟨t, ht⟩ := hpar
    exact ⟨t, by linarith⟩
  · have h1 : ∀ i, x i - 2 * (2 * b i + if i = j then 2 * s else 0) =
        2 * r i - if i = j then 4 * s else 0 := by
      intro i
      rw [hx i]
      by_cases hi : i = j
      · rw [if_pos hi, if_pos hi]; ring
      · rw [if_neg hi, if_neg hi]; ring
    simp only [h1]
    rw [sumsq_ite (fun i => 2 * r i) j (4 * s)]
    have : ∑ i, (2 * r i) ^ 2 = 4 * ∑ i, r i ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]; ring

lemma leafO (x b r : Fin 8 → ℤ) (hx : ∀ i, x i = 2 * (2 * b i + r i)) (s : ℤ) (j : Fin 8)
    (hpar : Even (∑ i, b i + s)) :
    ∃ w : Fin 8 → ℤ, InE8 w ∧
      ∑ i, (x i - 2 * w i) ^ 2 =
        4 * ∑ i, (r i - 1) ^ 2 - 16 * s * (r j - 1) + 16 * s ^ 2 := by
  refine ⟨fun i => 2 * b i + 1 + if i = j then 2 * s else 0, ⟨Or.inr fun i => ?_, ?_⟩, ?_⟩
  · show Odd (2 * b i + 1 + if i = j then 2 * s else 0)
    by_cases hi : i = j
    · rw [if_pos hi]; exact ⟨b i + s, by ring⟩
    · rw [if_neg hi]; exact ⟨b i, by ring⟩
  · rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, sum_ite_fin]
    obtain ⟨t, ht⟩ := hpar
    exact ⟨t + 2, by simp; linarith⟩
  · have h1 : ∀ i, x i - 2 * (2 * b i + 1 + if i = j then 2 * s else 0) =
        2 * (r i - 1) - if i = j then 4 * s else 0 := by
      intro i
      rw [hx i]
      by_cases hi : i = j
      · rw [if_pos hi, if_pos hi]; ring
      · rw [if_neg hi, if_neg hi]; ring
    simp only [h1]
    rw [sumsq_ite (fun i => 2 * (r i - 1)) j (4 * s)]
    have : ∑ i, (2 * (r i - 1)) ^ 2 = 4 * ∑ i, (r i - 1) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]; ring

lemma cov_even (x : Fin 8 → ℤ) (hx : ∀ i, Even (x i)) :
    ∃ w : Fin 8 → ℤ, InE8 w ∧ ∑ i, (x i - 2 * w i) ^ 2 ≤ 16 := by
  have h1 : ∀ i, ∃ b r : ℤ, x i = 2 * (2 * b + r) ∧ (r = 0 ∨ r = 1) := by
    intro i
    obtain ⟨a, ha⟩ := hx i
    rcases Int.emod_two_eq_zero_or_one a with h | h
    · refine ⟨a / 2, 0, ?_, Or.inl rfl⟩
      omega
    · refine ⟨a / 2, 1, ?_, Or.inr rfl⟩
      omega
  choose b r hbr using h1
  have hx' : ∀ i, x i = 2 * (2 * b i + r i) := fun i => (hbr i).1
  have hr : ∀ i, r i = 0 ∨ r i = 1 := fun i => (hbr i).2
  have hsum : ∑ i, r i ^ 2 + ∑ i, (r i - 1) ^ 2 = 8 := by
    rw [← Finset.sum_add_distrib]
    have : ∀ i ∈ Finset.univ, r i ^ 2 + (r i - 1) ^ 2 = 1 := by
      intro i _
      rcases hr i with h | h <;> simp [h]
    rw [Finset.sum_congr rfl this]; simp
  rcases Int.even_or_odd (∑ i, b i) with hS | hS
  · -- S even
    rcases le_or_gt (∑ i, r i ^ 2) 4 with hE | hE
    · obtain ⟨w, hw, hws⟩ := leafE x b r hx' 0 0 (by simpa using hS)
      exact ⟨w, hw, by rw [hws]; linarith⟩
    · obtain ⟨w, hw, hws⟩ := leafO x b r hx' 0 0 (by simpa using hS)
      exact ⟨w, hw, by rw [hws]; linarith⟩
  · -- S odd
    rcases le_or_gt (∑ i, r i ^ 2) 4 with hE | hE
    · by_cases hex : ∃ j, r j = 1
      · obtain ⟨j, hj⟩ := hex
        obtain ⟨w, hw, hws⟩ := leafE x b r hx' 1 j (by
          obtain ⟨t, ht⟩ := hS; exact ⟨t + 1, by linarith⟩)
        exact ⟨w, hw, by rw [hws, hj]; linarith⟩
      · push Not at hex
        have h0 : ∀ j, r j = 0 := fun j => (hr j).resolve_right (hex j)
        obtain ⟨w, hw, hws⟩ := leafE x b r hx' 1 0 (by
          obtain ⟨t, ht⟩ := hS; exact ⟨t + 1, by linarith⟩)
        refine ⟨w, hw, ?_⟩
        rw [hws, h0 0]
        simp [h0]
    · by_cases hex : ∃ j, r j = 0
      · obtain ⟨j, hj⟩ := hex
        obtain ⟨w, hw, hws⟩ := leafO x b r hx' (-1) j (by
          obtain ⟨t, ht⟩ := hS; exact ⟨t, by linarith⟩)
        exact ⟨w, hw, by rw [hws, hj]; linarith⟩
      · push Not at hex
        have h1 : ∀ j, r j = 1 := fun j => (hr j).resolve_left (hex j)
        obtain ⟨w, hw, hws⟩ := leafO x b r hx' (-1) 0 (by
          obtain ⟨t, ht⟩ := hS; exact ⟨t, by linarith⟩)
        refine ⟨w, hw, ?_⟩
        rw [hws, h1 0]
        simp [h1]

lemma cov_odd (x : Fin 8 → ℤ) (hx : ∀ i, Odd (x i)) (h4 : 4 ∣ ∑ i, x i) :
    ∃ w : Fin 8 → ℤ, InE8 w ∧ ∑ i, (x i - 2 * w i) ^ 2 ≤ 16 := by
  have h1 : ∀ i, ∃ b c : ℤ, x i = 4 * b + c ∧ (c = 1 ∨ c = -1) := by
    intro i
    obtain ⟨a, ha⟩ := hx i
    rcases Int.emod_two_eq_zero_or_one a with h | h
    · exact ⟨a / 2, 1, by omega, Or.inl rfl⟩
    · exact ⟨a / 2 + 1, -1, by omega, Or.inr rfl⟩
  choose b c hbc using h1
  have hx' : ∀ i, x i = 4 * b i + c i := fun i => (hbc i).1
  have hc : ∀ i, c i = 1 ∨ c i = -1 := fun i => (hbc i).2
  have hc2 : ∀ i, c i ^ 2 = 1 := fun i => by rcases hc i with h | h <;> simp [h]
  have hsumx : ∑ i, x i = 4 * ∑ i, b i + ∑ i, c i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hx' i
  rcases Int.even_or_odd (∑ i, b i) with hS | hS
  · refine ⟨fun i => 2 * b i, ⟨Or.inl fun i => ⟨b i, by ring⟩, ?_⟩, ?_⟩
    · rw [← Finset.mul_sum]
      obtain ⟨t, ht⟩ := hS
      exact ⟨t, by linarith⟩
    · have : ∀ i ∈ Finset.univ, (x i - 2 * (2 * b i)) ^ 2 = 1 := by
        intro i _
        rw [hx' i]; have := hc2 i; nlinarith
      rw [Finset.sum_congr rfl this]; simp
  · refine ⟨fun i => 2 * b i + if i = 0 then 2 * c 0 else 0, ⟨Or.inl fun i => ?_, ?_⟩, ?_⟩
    · show Even (2 * b i + if i = 0 then 2 * c 0 else 0)
      by_cases hi : i = 0
      · rw [if_pos hi]; exact ⟨b i + c 0, by ring⟩
      · rw [if_neg hi]; exact ⟨b i, by ring⟩
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_ite_fin]
      obtain ⟨t, ht⟩ := hS
      rcases hc 0 with h | h
      · rw [h]; exact ⟨t + 1, by linarith⟩
      · rw [h]; exact ⟨t, by linarith⟩
    · have h1 : ∀ i, x i - 2 * (2 * b i + if i = 0 then 2 * c 0 else 0) =
          c i - if i = 0 then 4 * c 0 else 0 := by
        intro i
        rw [hx' i]
        by_cases hi : i = 0
        · rw [if_pos hi, if_pos hi]; subst hi; ring
        · rw [if_neg hi, if_neg hi]; ring
      simp only [h1]
      rw [sumsq_ite c 0 (4 * c 0)]
      have : ∑ i, c i ^ 2 = 8 := by simp [hc2]
      rw [this]
      have := hc2 0
      nlinarith

lemma covering (x : Fin 8 → ℤ) (hx : InE8 x) :
    ∃ w : Fin 8 → ℤ, InE8 w ∧ ∑ i, (x i - 2 * w i) ^ 2 ≤ 16 := by
  rcases hx.1 with h | h
  · exact cov_even x h
  · exact cov_odd x h hx.2

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_03200.main := by
  intro v hv hnv
  obtain ⟨w, hw, hle⟩ := covering v hv
  set u : Fin 8 → ℤ := fun i => v i - 2 * w i with hudef
  have hu : InE8 u := e8_sub2 hv hw
  have hdiff : In2E8 (u - v) := ⟨fun i => - w i, e8_neg hw, fun i => by simp [hudef]⟩
  have hN8 : 8 ∣ ∑ i, u i ^ 2 := e8_sq8 hu
  have hN0 : 0 ≤ ∑ i, u i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hNne : ∑ i, u i ^ 2 ≠ 0 := by
    intro h0
    apply hnv
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (u i))).1 h0
    refine ⟨w, hw, fun i => ?_⟩
    have := this i (Finset.mem_univ _)
    have h3 : u i = 0 := by simpa using this
    simp only [hudef] at h3; linarith
  have hinv : ∀ u', InE8 u' → In2E8 (u' - v) → e8norm u' % 4 = e8norm u % 4 := by
    intro u' hu' ⟨w', hw', hw'e⟩
    have hww := e8_add hw' hw
    have h16 := e8_inv hu hww
    have heq : ∀ i, u' i = u i + 2 * (w' i + w i) := by
      intro i
      have := hw'e i
      simp only [Pi.sub_apply, hudef] at this
      linarith
    have hs : ∑ i, u' i ^ 2 = ∑ i, (u i + 2 * (w' i + w i)) ^ 2 := by
      simp only [heq]
    obtain ⟨t, ht⟩ := h16
    obtain ⟨s, hs8⟩ := hN8
    unfold e8norm
    omega
  have hle' : ∑ i, u i ^ 2 ≤ 16 := hle
  have hcases : ∑ i, u i ^ 2 = 8 ∨ ∑ i, u i ^ 2 = 16 := by
    obtain ⟨s, hs8⟩ := hN8
    omega
  rcases hcases with h8 | h16
  · left
    refine ⟨⟨u, hu, hdiff, ?_⟩, fun u' h1 h2 => ?_⟩
    · unfold e8norm; rw [h8]; norm_num
    · have := hinv u' h1 h2
      rw [this]; unfold e8norm; rw [h8]; norm_num
  · right
    refine ⟨⟨u, hu, hdiff, ?_⟩, fun u' h1 h2 => ?_⟩
    · unfold e8norm; rw [h16]; norm_num
    · have := hinv u' h1 h2
      rw [this]; unfold e8norm; rw [h16]; norm_num
