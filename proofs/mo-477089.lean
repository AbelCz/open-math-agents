import OMAStatements.S_mo_477089
import Mathlib

open OMA.S_mo_477089

private def L5 : AddSubgroup (ℤ × ℤ) where
  carrier := {z | (z.1 + 2 * z.2) % 5 = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add] at *
    omega
  neg_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq, Prod.fst_neg, Prod.snd_neg] at *
    omega

private def L7 : AddSubgroup (ℤ × ℤ) where
  carrier := {z | (z.1 + 2 * z.2) % 7 = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add] at *
    omega
  neg_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq, Prod.fst_neg, Prod.snd_neg] at *
    omega

theorem OMA.solution : type_of% @OMA.S_mo_477089.main := by
  refine ⟨⟨L5, ?_⟩, ⟨L7, ?_⟩⟩
  · rintro ⟨a, b⟩
    have hex : ∃ p ∈ plus, ((a, b) - p) ∈ L5 := by
      have h : (a + 2 * b) % 5 = 0 ∨ (a + 2 * b) % 5 = 1 ∨ (a + 2 * b) % 5 = 2 ∨
          (a + 2 * b) % 5 = 3 ∨ (a + 2 * b) % 5 = 4 := by omega
      rcases h with h | h | h | h | h
      · exact ⟨(0, 0), by simp [plus], by simp [L5]; omega⟩
      · exact ⟨(1, 0), by simp [plus], by simp [L5]; omega⟩
      · exact ⟨(0, 1), by simp [plus], by simp [L5]; omega⟩
      · exact ⟨(0, -1), by simp [plus], by simp [L5]; omega⟩
      · exact ⟨(-1, 0), by simp [plus], by simp [L5]; omega⟩
    obtain ⟨p, hp, hpl⟩ := hex
    refine ⟨((a, b) - p, p), ⟨hpl, hp, by simp⟩, ?_⟩
    rintro ⟨l, p'⟩ ⟨hl, hp', hsum⟩
    simp only [] at hl hp' hsum
    have hl' : (l.1 + 2 * l.2) % 5 = 0 := hl
    have hpl' : ((a, b).1 - p.1 + 2 * ((a, b).2 - p.2)) % 5 = 0 := hpl
    obtain ⟨l1, l2⟩ := l
    obtain ⟨p1, p2⟩ := p
    obtain ⟨q1, q2⟩ := p'
    simp only [plus, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp hp'
    simp only [Prod.mk.injEq, Prod.mk_add_mk, Prod.mk_sub_mk] at hsum ⊢
    simp only at hl' hpl'
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases hp' with ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ <;>
    omega
  · rintro ⟨a, b⟩
    have hex : ∃ p ∈ rosette, ((a, b) - p) ∈ L7 := by
      have h : (a + 2 * b) % 7 = 0 ∨ (a + 2 * b) % 7 = 1 ∨ (a + 2 * b) % 7 = 2 ∨
          (a + 2 * b) % 7 = 3 ∨ (a + 2 * b) % 7 = 4 ∨ (a + 2 * b) % 7 = 5 ∨
          (a + 2 * b) % 7 = 6 := by omega
      rcases h with h | h | h | h | h | h | h
      · exact ⟨(0, 0), by simp [rosette], by simp [L7]; omega⟩
      · exact ⟨(1, 0), by simp [rosette], by simp [L7]; omega⟩
      · exact ⟨(0, 1), by simp [rosette], by simp [L7]; omega⟩
      · exact ⟨(1, 1), by simp [rosette], by simp [L7]; omega⟩
      · exact ⟨(-1, -1), by simp [rosette], by simp [L7]; omega⟩
      · exact ⟨(0, -1), by simp [rosette], by simp [L7]; omega⟩
      · exact ⟨(-1, 0), by simp [rosette], by simp [L7]; omega⟩
    obtain ⟨p, hp, hpl⟩ := hex
    refine ⟨((a, b) - p, p), ⟨hpl, hp, by simp⟩, ?_⟩
    rintro ⟨l, p'⟩ ⟨hl, hp', hsum⟩
    simp only [] at hl hp' hsum
    have hl' : (l.1 + 2 * l.2) % 7 = 0 := hl
    have hpl' : ((a, b).1 - p.1 + 2 * ((a, b).2 - p.2)) % 7 = 0 := hpl
    obtain ⟨l1, l2⟩ := l
    obtain ⟨p1, p2⟩ := p
    obtain ⟨q1, q2⟩ := p'
    simp only [rosette, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp hp'
    simp only [Prod.mk.injEq, Prod.mk_add_mk, Prod.mk_sub_mk] at hsum ⊢
    simp only at hl' hpl'
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases hp' with ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ <;>
    omega
