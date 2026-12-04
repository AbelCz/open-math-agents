import OMAStatements.S_arxiv_2312_12779
import Mathlib

-- Credit: @AbelCz

open OMA.S_arxiv_2312_12779 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2312_12779.main := by
  intro N
  constructor
  · rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · set m : ℕ := (N + 1) / 2 with hm
      have hm1 : 1 ≤ m := by omega
      have hm2 : N ≤ 2 * m := by omega
      have hm3 : 2 * m ≤ N + 1 := by omega
      have hsq : (m - 1) ^ 2 ≤ N ^ 2 := by
        apply Nat.pow_le_pow_left; omega
      set L : ℕ := N ^ 2 - (m - 1) ^ 2 with hL
      have hL1 : L + (m - 1) ^ 2 = N ^ 2 := by omega
      have hL2 : 4 * (m - 1) ^ 2 ≤ N ^ 2 := by
        have : 2 * (m - 1) ≤ N := by omega
        nlinarith
      let S : Finset (ℤ × ℤ × ℤ) :=
        Finset.Ico (0 : ℤ) m ×ˢ Finset.Ico (0 : ℤ) m ×ˢ Finset.Ico (0 : ℤ) L
      let f : ℤ × ℤ × ℤ → (ℤ × ℤ) × (ℤ × ℤ) := fun t =>
        ((t.1, t.2.2), (t.2.1, t.2.2 + (t.2.1 - t.1) ^ 2))
      have hcard : S.card = m * m * L := by
        simp [S]; ring
      have hinj : Set.InjOn f S := by
        intro s _ t _ h
        simp only [f, Prod.mk.injEq] at h
        obtain ⟨⟨h1, h2⟩, h3, _⟩ := h
        exact Prod.ext h1 (Prod.ext h3 h2)
      have hmap : ∀ t ∈ S, f t ∈ incidences N := by
        intro t ht
        simp only [S, Finset.mem_product, Finset.mem_Ico] at ht
        obtain ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩, ⟨h3a, h3b⟩⟩ := ht
        simp only [incidences, grid, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, f]
        have hmN : (m : ℤ) ≤ N := by omega
        have hd : (t.2.1 - t.1) ^ 2 ≤ ((m : ℤ) - 1) ^ 2 := by
          have : |t.2.1 - t.1| ≤ (m : ℤ) - 1 := by
            rw [abs_le]; constructor <;> omega
          calc (t.2.1 - t.1) ^ 2 = |t.2.1 - t.1| ^ 2 := (sq_abs _).symm
            _ ≤ ((m : ℤ) - 1) ^ 2 := by
              apply pow_le_pow_left₀ (abs_nonneg _) this
        have hLz : (L : ℤ) = (N : ℤ) ^ 2 - ((m : ℤ) - 1) ^ 2 := by
          have : (L : ℤ) + ((m - 1 : ℕ) : ℤ) ^ 2 = (N : ℤ) ^ 2 := by exact_mod_cast hL1
          have h' : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
          rw [h'] at this; linarith
        push_cast
        have hsq0 : (0 : ℤ) ≤ ((m : ℤ) - 1) ^ 2 := sq_nonneg _
        have hd0 : (0 : ℤ) ≤ (t.2.1 - t.1) ^ 2 := sq_nonneg _
        refine ⟨⟨⟨⟨h1a, by omega⟩, h3a, by linarith⟩, ⟨h2a, by omega⟩, by linarith, by linarith⟩, by ring⟩
      have hle := Finset.card_le_card_of_injOn f hmap hinj
      rw [hcard] at hle
      have h1 : N ^ 2 ≤ 4 * m * m := by nlinarith
      have h2 : 3 * N ^ 2 ≤ 4 * L := by nlinarith
      have h3 := Nat.mul_le_mul h1 h2
      nlinarith
  · let g : (ℤ × ℤ) × (ℤ × ℤ) → ℤ × ℤ × ℤ := fun p => (p.1.1, p.1.2, p.2.1)
    let T : Finset (ℤ × ℤ × ℤ) :=
      Finset.Ico (0 : ℤ) N ×ˢ Finset.Ico (0 : ℤ) ((N ^ 2 : ℕ) : ℤ) ×ˢ Finset.Ico (0 : ℤ) N
    have hmap : ∀ p ∈ incidences N, g p ∈ T := by
      intro p hp
      simp only [incidences, grid, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hp
      simp only [T, g, Finset.mem_product, Finset.mem_Ico]
      obtain ⟨⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩, _⟩ := hp
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> omega
    have hinj : Set.InjOn g (incidences N : Set _) := by
      intro p hp q hq h
      simp only [incidences, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_product] at hp hq
      simp only [g, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      have e1 := hp.2
      have e2 := hq.2
      have h4 : p.2.2 = q.2.2 := by
        have : p.2.2 = p.1.2 + (p.2.1 - p.1.1) ^ 2 := by linarith
        have : q.2.2 = q.1.2 + (q.2.1 - q.1.1) ^ 2 := by linarith
        rw [‹p.2.2 = _›, this, h1, h2, h3]
      exact Prod.ext (Prod.ext h1 h2) (Prod.ext h3 h4)
    have hle := Finset.card_le_card_of_injOn g hmap hinj
    have : T.card = N ^ 4 := by
      rw [Finset.card_product, Finset.card_product]
      simp only [T, Int.card_Ico, sub_zero, Int.toNat_natCast]
      ring
    omega
