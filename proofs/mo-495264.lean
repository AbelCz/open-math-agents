import OMAStatements.S_mo_495264
import Mathlib.Logic.Basic
import Mathlib.Order.Basic
import Mathlib.Tactic

open OMA.S_mo_495264

lemma Son495264.cyc_mul {A : Type} {mem : A → A → Prop} {a : A} {p : ℕ} (hp : 1 ≤ p)
    (h : Cyc mem a p) (k : ℕ) : Cyc mem a (p * k) := by
  obtain ⟨x, h0, hp', hs⟩ := h
  refine ⟨fun i => x (i % p), ?_, ?_, ?_⟩
  · simpa using h0
  · simpa using h0
  · intro i _
    have hpos : 0 < p := hp
    have hlt : i % p < p := Nat.mod_lt _ hpos
    show mem (x (i % p)) (x ((i + 1) % p))
    have hi : (i + 1) % p = (i % p + 1) % p := by
      conv_lhs => rw [← Nat.div_add_mod i p]
      rw [add_assoc, Nat.mul_add_mod]
    rw [hi]
    by_cases hc : i % p + 1 < p
    · rw [Nat.mod_eq_of_lt hc]; exact hs _ hlt
    · have : i % p + 1 = p := by omega
      have h2 := hs (i % p) hlt
      rw [this, hp'] at h2
      rw [this, Nat.mod_self, h0]
      exact h2

theorem OMA.solution : type_of% @OMA.S_mo_495264.main := by
  intro A mem
  refine ⟨?_, ?_⟩
  · intro H a b
    exact H (fun y a => mem y a) (fun a _ => ⟨fun _ => a, rfl, rfl, fun i hi => by omega⟩) a b
      (fun y => Iff.rfl) (fun y => Iff.rfl)
  · intro hnu H a b ⟨p, hp, hap⟩ ⟨q, hq, hbq⟩
    have hn : 1 ≤ p * q := Nat.one_le_iff_ne_zero.2 (by positivity)
    have ha := Son495264.cyc_mul hp hap q
    have hb := Son495264.cyc_mul hq hbq p
    rw [mul_comm q p] at hb
    classical
    let φ : A → A → Prop := fun y c => mem y c ∨ ¬ Cyc mem c (p * q)
    have key : ∀ c, Cyc mem c (p * q) → ∀ y, mem y c ↔ φ y c := by
      intro c hc y
      simp [φ, hc]
    refine H (p * q) hn φ ?_ a b (key a ha) (key b hb)
    intro c hc
    by_contra hcc
    obtain ⟨y, hy⟩ := hnu c
    exact hy ((hc y).2 (Or.inr hcc))
