import OMAStatements.S_mo_184948

open OMA.S_mo_184948

lemma adj_inv {n : ℕ} {a b : Equiv.Perm (Fin n)} (h : (coverGraph n).Adj a b) :
    inversions b = inversions a + 1 ∨ inversions a = inversions b + 1 := by
  rcases h with h | h
  · exact Or.inl h.2
  · exact Or.inr h.2

lemma walk_le {n : ℕ} {b v : Equiv.Perm (Fin n)} (p : (coverGraph n).Walk b v) :
    inversions v ≤ inversions b + p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rename_i x y z
    have := adj_inv h
    simp only [SimpleGraph.Walk.length_cons]
    omega

lemma asc_len {n : ℕ} {a v : Equiv.Perm (Fin n)} (p : (coverGraph n).Walk a v) (hp : ascends p) :
    inversions a + p.length = inversions v := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rename_i x y z
    simp only [ascends] at hp
    have := ih hp.2
    have h2 := hp.1.2
    simp only [SimpleGraph.Walk.length_cons]
    omega

lemma len_asc {n : ℕ} {a v : Equiv.Perm (Fin n)} (p : (coverGraph n).Walk a v)
    (hp : inversions a + p.length = inversions v) : ascends p := by
  induction p with
  | nil => simp [ascends]
  | cons h p ih =>
    rename_i x y z
    simp only [SimpleGraph.Walk.length_cons] at hp
    have hq := walk_le p
    have hadj := adj_inv h
    have hcov : covers x y := by
      rcases h with h | h
      · exact h
      · exfalso; have := h.2; omega
    exact ⟨hcov, ih (by have := hcov.2; omega)⟩

theorem OMA.solution : type_of% @OMA.S_mo_184948.main := by
  intro n u v huv
  letI : DecidableRel (coverGraph n).Adj := Classical.decRel _
  rw [SimpleGraph.adjMatrix_pow_apply_eq_card_walk]
  rw [← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro p
  constructor
  · intro hp
    have := asc_len p hp
    show p.length = _
    omega
  · intro hp
    have : p.length = inversions v - inversions u := hp
    apply len_asc
    omega
