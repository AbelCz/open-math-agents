import OMAReductions.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R4

-- Step opg-non-edges-vs-feedback-edge-sets-in-digraphs.R4.H2: hypothesis H2 of reduction opg-non-edges-vs-feedback-edge-sets-in-digraphs.R4
-- Credit: @AbelCz
-- H2 := ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],     (∀ (m : ℕ) (c : Fin m → V), m ≤ 3 → ¬ IsDirectedCycle G c) →     ∀ S : Finset V,       (∀ A : Finset V, A.Nonempty → A ⊂ S →         ((A ×ˢ (S \ A)).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)).card <           2 * min             ((A ×ˢ (S \ A)).filter (fun p => G.Adj p.1 p.2)).card             (((S \ A) ×ˢ A).filter (fun p => G.Adj p.1 p.2)).card) →       (∀ a ∈ S, ∀ b ∈ S, G.Adj a b → ∃ c ∈ S,         (G.Adj a c ∨ G.Adj c a) ∧ (G.Adj b c ∨ G.Adj c b)) →       (∀ c : Fin 4 → V, (∀ i, c i ∈ S) → ¬ IsDirectedCycle G c) →       ∃ F : Finset (V × V),         F ⊆ (S ×ˢ S).filter (fun p => G.Adj p.1 p.2) ∧         (∀ (m : ℕ) (c : Fin m → V), (∀ i, c i ∈ S) →           ¬ IsDirectedCycle (deleteArcs G F) c) ∧         4 * F.card ≤           ((S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)).card

theorem OMA.solution : OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R4.H2 := by
  sorry

