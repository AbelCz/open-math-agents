import OMAStatements.S_arxiv_2203_15079

-- Problem: Rotor-Routing Induces the Only Consistent Sandpile Torsor Structure on Plane Graphs
-- Upstream: formal-conjectures statements/arxiv-2203.15079.lean:0 (declaration OMA.S_arxiv_2203_15079.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_arxiv_2203_15079 in
def OMA.fabRep {V : Type} [DecidableEq V] (G : SimpleGraph V) (D : V → ℤ) : Prop :=
  ∃ edges : List (V × V), (∀ e ∈ edges, G.Adj e.1 e.2) ∧
    (edges.map (fun e => vertexDivisor e.1 - vertexDivisor e.2)).sum = D

lemma OMA.fabRep_zero {V : Type} [DecidableEq V] (G : SimpleGraph V) : OMA.fabRep G 0 :=
  ⟨[], by simp, by simp⟩

lemma OMA.fabRep_add {V : Type} [DecidableEq V] (G : SimpleGraph V) (a b : V → ℤ)
    (ha : OMA.fabRep G a) (hb : OMA.fabRep G b) : OMA.fabRep G (a + b) := by
  obtain ⟨l1, h1, rfl⟩ := ha
  obtain ⟨l2, h2, rfl⟩ := hb
  refine ⟨l1 ++ l2, ?_, by simp [List.map_append, List.sum_append]⟩
  intro e he
  rcases List.mem_append.mp he with h | h
  · exact h1 e h
  · exact h2 e h

open OMA.S_arxiv_2203_15079 in
lemma OMA.fabRep_reach {V : Type} [DecidableEq V] (G : SimpleGraph V) (u v : V)
    (p : G.Walk u v) : OMA.fabRep G (vertexDivisor u - vertexDivisor v) := by
  induction p with
  | nil => rw [sub_self]; exact OMA.fabRep_zero G
  | cons h p ih =>
    rename_i a b c
    have h1 : OMA.fabRep G (vertexDivisor a - vertexDivisor b) :=
      ⟨[(a, b)], by simpa using h, by simp⟩
    have := OMA.fabRep_add G _ _ h1 ih
    rwa [sub_add_sub_cancel] at this

lemma OMA.fabRep_nsmul {V : Type} [DecidableEq V] (G : SimpleGraph V) (a : V → ℤ)
    (ha : OMA.fabRep G a) (n : ℕ) : OMA.fabRep G (n • a) := by
  induction n with
  | zero => rw [zero_smul]; exact OMA.fabRep_zero G
  | succ n ih => rw [succ_nsmul]; exact OMA.fabRep_add G _ _ ih ha

open OMA.S_arxiv_2203_15079 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2203_15079.main := by
  intro V _ _ G hG D hsum
  obtain ⟨v0⟩ := hG.nonempty
  have hz : ∀ (v : V) (z : ℤ), OMA.fabRep G (z • (vertexDivisor v - vertexDivisor v0)) := by
    intro v z
    obtain ⟨p⟩ := hG.preconnected v v0
    obtain ⟨q⟩ := hG.preconnected v0 v
    rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
    · rw [natCast_zsmul]
      exact OMA.fabRep_nsmul G _ (OMA.fabRep_reach G v v0 p) n
    · rw [neg_smul, ← smul_neg, neg_sub, natCast_zsmul]
      exact OMA.fabRep_nsmul G _ (OMA.fabRep_reach G v0 v q) n
  have hrep : OMA.fabRep G (∑ v, D v • (vertexDivisor v - vertexDivisor v0)) :=
    Finset.sum_induction _ (OMA.fabRep G) (OMA.fabRep_add G) (OMA.fabRep_zero G)
      (fun v _ => hz v (D v))
  have hD : (∑ v, D v • (vertexDivisor v - vertexDivisor v0)) = D := by
    funext w
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, vertexDivisor,
      Pi.single_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum]
    simp
  rw [hD] at hrep
  exact hrep
