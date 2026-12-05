import OMAStatements.S_mo_92869
import Mathlib

open SimpleGraph in
theorem OMA.solution : type_of% @OMA.S_mo_92869.main := by
  intro V _ _ G _ htrans ⟨φ⟩
  have hiso : ∀ (A B : SimpleGraph V) [DecidableRel A.Adj] [DecidableRel B.Adj] (e : A ≃g B) (v : V),
      A.degree v = B.degree (e v) := by
    intro A B _ _ e v
    apply le_antisymm (e.toCopy.degree_le v)
    have := e.symm.toCopy.degree_le (e v)
    simpa using this
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v0⟩⟩
  · refine ⟨Or.inl (by simp), fun v => (hV.false v).elim⟩
  have hreg : ∀ w, G.degree w = G.degree v0 := by
    intro w
    obtain ⟨e, he⟩ := htrans v0 w
    rw [hiso G G e v0, he]
  set d := G.degree v0 with hd
  have hn : 2 * d + 1 = Fintype.card V := by
    have h1 := hiso G Gᶜ φ v0
    have h2 : Gᶜ.degree (φ v0) = Fintype.card V - 1 - G.degree (φ v0) := G.degree_compl _
    rw [hreg (φ v0)] at h2
    have h3 : d < Fintype.card V := G.degree_lt_card_verts v0
    omega
  refine ⟨Or.inr ?_, fun v => by rw [hreg v]; exact hn⟩
  have hsum := G.sum_degrees_eq_twice_card_edges
  simp only [hreg, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  have hev : Even (Fintype.card V * d) := ⟨G.edgeFinset.card, by rw [hsum]; ring⟩
  rcases Nat.even_mul.mp hev with h | h
  · exfalso; obtain ⟨k, hk⟩ := h; omega
  · obtain ⟨k, hk⟩ := h; omega
