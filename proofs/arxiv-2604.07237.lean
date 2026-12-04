import OMAStatements.S_arxiv_2604_07237

namespace Fab4U
open OMA.S_arxiv_2604_07237

theorem walk_dist {X : Type*} [MetricSpace X] (r : ℝ) (U : Set X) :
    ∀ {a b : U} (p : (stepGraph r U).Walk a b), dist a.val b.val ≤ p.length * r := by
  intro a b p
  induction p with
  | nil => simp
  | @cons u v w h p ih =>
    rw [SimpleGraph.Walk.length_cons]
    push_cast
    have h1 : dist u.val v.val ≤ r := h.2
    have h2 := dist_triangle u.val v.val w.val
    linarith

theorem walk_reach {V : Type*} (G : SimpleGraph V) :
    ∀ {a b : V} (p : G.Walk a b), ∀ v ∈ p.support, G.Reachable a v := by
  intro a b p
  induction p with
  | nil =>
    intro v hv
    simp at hv
    rw [hv]
  | cons h p ih =>
    intro v hv
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
    rcases hv with hv | hv
    · rw [hv]
    · exact h.reachable.trans (ih v hv)

theorem thm (X : Type*) [MetricSpace X] (d : ℕ)
    (h2 : ∀ r : ℝ, 0 < r → ∃ (U : Fin (d + 1) → Set X) (N : ℕ),
      (∀ x : X, ∃ i, x ∈ U i) ∧
      (∀ i (C : (stepGraph r (U i)).ConnectedComponent), C.supp.encard ≤ N)) :
    AsymptoticDimLE X d := by
  classical
  intro r hr
  obtain ⟨U, N, hcov, hN⟩ := h2 (r + 1) (by linarith)
  refine ⟨fun i => {S | ∃ C : (stepGraph (r + 1) (U i)).ConnectedComponent,
    S = Subtype.val '' C.supp}, N * (r + 1), ?_, ?_, ?_⟩
  · intro x
    obtain ⟨i, hi⟩ := hcov x
    refine ⟨i, _, ⟨(stepGraph (r + 1) (U i)).connectedComponentMk ⟨x, hi⟩, rfl⟩, ⟨⟨x, hi⟩, ?_, rfl⟩⟩
    exact (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl
  · rintro i S ⟨C, rfl⟩ x ⟨a, ha, rfl⟩ y ⟨b, hb, rfl⟩
    have ha' := (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp ha
    have hb' := (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hb
    have hreach : (stepGraph (r + 1) (U i)).Reachable a b :=
      SimpleGraph.ConnectedComponent.exact (ha'.trans hb'.symm)
    obtain ⟨p, hp⟩ := hreach.exists_isPath
    have hsub : ((p.support.toFinset : Finset (U i)) : Set (U i)) ⊆ C.supp := by
      intro v hv
      have hv' : v ∈ p.support := by simpa using hv
      have := walk_reach _ p v hv'
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff, ← ha']
      exact (SimpleGraph.ConnectedComponent.sound this).symm
    have hcard : (p.support.toFinset.card : ℕ∞) ≤ N := by
      rw [← Set.encard_coe_eq_coe_finsetCard]
      exact (Set.encard_le_encard hsub).trans (hN i C)
    have hcard' : p.support.toFinset.card ≤ N := by exact_mod_cast hcard
    rw [List.toFinset_card_of_nodup hp.support_nodup, SimpleGraph.Walk.length_support] at hcard'
    have hd := walk_dist (r + 1) (U i) p
    have hlen : (p.length : ℝ) ≤ N := by exact_mod_cast (by omega : p.length ≤ N)
    calc dist a.val b.val ≤ p.length * (r + 1) := hd
      _ ≤ N * (r + 1) := mul_le_mul_of_nonneg_right hlen (by linarith)
  · rintro i S T ⟨C, rfl⟩ ⟨C', rfl⟩ hne
    refine ⟨r + 1, by linarith, ?_⟩
    rintro x ⟨a, ha, rfl⟩ y ⟨b, hb, rfl⟩
    by_contra hcon
    push_neg at hcon
    have ha' := (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp ha
    have hb' := (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hb
    apply hne
    have hCC : C = C' := by
      by_cases hab : a = b
      · rw [← ha', ← hb', hab]
      · have hadj : (stepGraph (r + 1) (U i)).Adj a b := ⟨hab, hcon.le⟩
        rw [← ha', ← hb']
        exact SimpleGraph.ConnectedComponent.sound hadj.reachable
    rw [hCC]

end Fab4U

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_07237.main := by
  intro X _ d _ h2
  exact Fab4U.thm X d h2
