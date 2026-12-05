import OMAStatements.S_mo_410630

open OMA.S_mo_410630

def son52_p1 : (ℤ × ℤ) →+ (ℤ × ℤ) := (AddMonoidHom.inl ℤ ℤ).comp (AddMonoidHom.fst ℤ ℤ)
def son52_p2 : (ℤ × ℤ) →+ (ℤ × ℤ) := (AddMonoidHom.inr ℤ ℤ).comp (AddMonoidHom.snd ℤ ℤ)

def son52_g : ℕ → (ℤ × ℤ) →+ (ℤ × ℤ) := fun r =>
  if r = 0 then son52_p1 else if r = 1 then son52_p2 else 0

lemma son52_g0 (A : ℤ × ℤ) : son52_g 0 A = (A.1, 0) := by simp [son52_g, son52_p1]
lemma son52_g1 (A : ℤ × ℤ) : son52_g 1 A = (0, A.2) := by simp [son52_g, son52_p2]
lemma son52_g2 (r : ℕ) (h : 2 ≤ r) (A : ℤ × ℤ) : son52_g r A = 0 := by
  have h0 : r ≠ 0 := by omega
  have h1 : r ≠ 1 := by omega
  simp [son52_g, h0, h1]

lemma son52_sum (N : ℕ) (B : ℕ → ℤ × ℤ) (h : ∀ r, 2 ≤ r → B r = 0) :
    ∑ r ∈ Finset.range N, B r = if N = 0 then 0 else if N = 1 then B 0 else B 0 + B 1 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.lt_or_ge n 2 with hn | hn
    · interval_cases n <;> simp
    · have : n ≠ 0 := by omega
      have : n ≠ 1 := by omega
      simp [*, h n hn]

lemma son52_A6 : A6 (ℤ × ℤ) son52_g := by
  refine ⟨fun A => ⟨2, fun r hr => son52_g2 r hr A⟩, ?_, ?_⟩
  · intro A N hN
    have hs := son52_sum N (fun r => son52_g r A) (fun r hr => son52_g2 r hr A)
    rw [hs]
    rcases Nat.lt_or_ge N 2 with hn | hn
    · interval_cases N
      · have h0 := hN 0 le_rfl
        have h1 := hN 1 (by omega)
        rw [son52_g0] at h0
        rw [son52_g1] at h1
        simp at h0 h1
        ext <;> simp [h0, h1]
      · have h1 := hN 1 le_rfl
        rw [son52_g1] at h1
        simp at h1
        simp [son52_g0]
        ext <;> simp [h1]
    · have : N ≠ 0 := by omega
      have : N ≠ 1 := by omega
      simp [*, son52_g0, son52_g1]
  · intro lam hl A r
    rw [son52_g0] at hl
    have hl2 : lam.2 = 0 := by simpa using (congrArg Prod.snd hl).symm
    rcases Nat.lt_or_ge r 2 with hr | hr
    · interval_cases r
      · simp only [son52_g0]
        refine ⟨?_, ?_⟩ <;> ext <;> simp [hl2] <;> ring
      · simp only [son52_g1]
        refine ⟨?_, ?_⟩ <;> ext <;> simp [hl2] <;> ring
    · simp [son52_g2 r hr]

lemma son52_Unique : Unique (ℤ × ℤ) son52_g := by
  intro A N B hB hsum r hr
  have hB2 : ∀ r, 2 ≤ r → B r = 0 := by
    intro r hr
    obtain ⟨x, hx⟩ := hB r
    rw [← hx, son52_g2 r hr]
  obtain ⟨x, hx⟩ := hB 0
  obtain ⟨y, hy⟩ := hB 1
  rw [son52_g0] at hx
  rw [son52_g1] at hy
  rw [son52_sum N B hB2] at hsum
  rcases Nat.lt_or_ge r 2 with hr2 | hr2
  · interval_cases r
    · by_cases h1 : N = 1
      · simp [h1] at hsum
        subst hsum
        rw [son52_g0, ← hx]
      · have : N ≠ 0 := by omega
        simp [this, h1] at hsum
        subst hsum
        rw [son52_g0, ← hx, ← hy]; ext <;> simp
    · have : N ≠ 0 := by omega
      have h1 : N ≠ 1 := by omega
      simp [this, h1] at hsum
      subst hsum
      rw [son52_g1, ← hx, ← hy]; ext <;> simp
  · rw [hB2 r hr2, son52_g2 r hr2]

def son52_q0 : (ℤ × ℤ) →+ (ℤ × ℤ) := (AddMonoidHom.inl ℤ ℤ).comp (AddMonoidHom.snd ℤ ℤ)
def son52_h : ℕ → (ℤ × ℤ) →+ (ℤ × ℤ) := fun r =>
  if r = 0 then son52_q0 else if r = 1 then AddMonoidHom.id _ - son52_q0 else 0

lemma son52_h0 (A : ℤ × ℤ) : son52_h 0 A = (A.2, 0) := by simp [son52_h, son52_q0]
lemma son52_h1 (A : ℤ × ℤ) : son52_h 1 A = (A.1 - A.2, A.2) := by
  simp [son52_h, son52_q0]; ext <;> simp
lemma son52_h2 (r : ℕ) (h : 2 ≤ r) (A : ℤ × ℤ) : son52_h r A = 0 := by
  have h0 : r ≠ 0 := by omega
  have h1 : r ≠ 1 := by omega
  simp [son52_h, h0, h1]

lemma son52_A6h : A6 (ℤ × ℤ) son52_h := by
  refine ⟨fun A => ⟨2, fun r hr => son52_h2 r hr A⟩, ?_, ?_⟩
  · intro A N hN
    rw [son52_sum N (fun r => son52_h r A) (fun r hr => son52_h2 r hr A)]
    rcases Nat.lt_or_ge N 2 with hn | hn
    · interval_cases N
      · have h0 := hN 0 le_rfl
        have h1 := hN 1 (by omega)
        rw [son52_h0] at h0
        rw [son52_h1] at h1
        simp at h0 h1
        ext <;> simp <;> omega
      · have h1 := hN 1 le_rfl
        rw [son52_h1] at h1
        simp at h1
        simp [son52_h0]
        ext <;> simp <;> omega
    · have : N ≠ 0 := by omega
      have : N ≠ 1 := by omega
      simp [*, son52_h0, son52_h1]
  · intro lam hl A r
    rw [son52_h0] at hl
    have h1 : lam.1 = lam.2 := by simpa using (congrArg Prod.fst hl).symm
    have h2 : lam.2 = 0 := by simpa using (congrArg Prod.snd hl).symm
    have : lam = 0 := by ext <;> simp [h1, h2]
    subst this
    simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_410630.main) := by
  rintro (h1 | h2 | h3)
  · -- uniqueness fails for son52_h
    have := h1 (ℤ × ℤ) son52_h son52_A6h (1, 0) 2 (fun r => if r = 0 then (1, 0) else 0)
      (fun r => by
        by_cases hr : r = 0
        · subst hr
          exact ⟨(0, 1), by rw [son52_h0]; simp⟩
        · exact ⟨0, by simp [hr]⟩)
      (by simp [Finset.sum_range_succ]) 0 (by norm_num)
    rw [son52_h0] at this
    simp at this
  · have := h2 (ℤ × ℤ) son52_g son52_A6 son52_Unique
    obtain ⟨x, hx⟩ := this
    rw [son52_g0] at hx
    have := congrArg Prod.snd hx
    simp at this
  · have := h3 (ℤ × ℤ) son52_g son52_A6 son52_Unique 1 one_ne_zero (0, 1) ⟨(0, 1), by rw [son52_g1]⟩
      (by
        intro A s
        rcases Nat.lt_or_ge s 2 with hs | hs
        · interval_cases s
          · simp only [son52_g0]
            refine ⟨?_, ?_⟩ <;> ext <;> simp
          · simp only [son52_g1]
            refine ⟨?_, ?_⟩ <;> ext <;> simp
        · simp [son52_g2 s hs])
    have := congrArg Prod.snd this
    simp at this
