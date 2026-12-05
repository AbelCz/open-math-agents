import OMAStatements.S_mo_428212
import Mathlib

open SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V]

lemma hall_half {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : 0 < d)
    (hG : G.IsRegularOfDegree d) (s : Set V) :
    s.ncard ≤ (⋃ x ∈ s, G.neighborSet x).ncard := by
  classical
  let sF : Finset V := s.toFinset
  let tF : Finset V := (⋃ x ∈ s, G.neighborSet x).toFinset
  have h := Finset.card_mul_le_card_mul (s := sF) (t := tF) (fun a b => G.Adj a b) (m := d) (n := d)
    (fun a ha => by
      have : (tF.bipartiteAbove (fun a b => G.Adj a b) a) = G.neighborFinset a := by
        ext b
        simp only [Finset.mem_bipartiteAbove, tF, Set.mem_toFinset, Set.mem_iUnion, mem_neighborSet,
          mem_neighborFinset, exists_prop]
        constructor
        · exact fun h => h.2
        · intro h
          exact ⟨⟨a, by simpa [sF] using ha, h⟩, h⟩
      rw [this, G.card_neighborFinset_eq_degree, hG.degree_eq])
    (fun b hbm => by
      have : (sF.bipartiteBelow (fun a b => G.Adj a b) b) ⊆ G.neighborFinset b := by
        intro a ha
        simp only [Finset.mem_bipartiteBelow] at ha
        simpa [mem_neighborFinset] using ha.2.symm
      calc _ ≤ (G.neighborFinset b).card := Finset.card_le_card this
        _ = d := by rw [G.card_neighborFinset_eq_degree, hG.degree_eq])
  have h2 : sF.card ≤ tF.card := Nat.le_of_mul_le_mul_right h hd
  simpa [sF, tF, Set.ncard_eq_toFinset_card'] using h2

lemma exists_pm {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : 0 < d)
    (hG : G.IsRegularOfDegree d) (hc : G.Colorable 2) : ∃ M : G.Subgraph, M.IsPerfectMatching := by
  obtain ⟨c⟩ := hc
  have hb : G.IsBipartiteWith {v | c v = 0} {v | c v = 1} := by
    refine ⟨?_, ?_⟩
    · rw [Set.disjoint_left]; intro v h1 h2; simp only [Set.mem_setOf_eq] at h1 h2; rw [h1] at h2; exact absurd h2 (by decide)
    · intro v w h
      have hne := c.valid h
      simp only [Set.mem_setOf_eq]
      generalize c v = a at *
      generalize c w = b at *
      fin_cases a <;> fin_cases b <;> simp_all
  exact exists_isPerfectMatching_of_forall_ncard_le hb (hall_half hd hG)

lemma decomp : ∀ (d : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj], G.Colorable 2 →
    G.IsRegularOfDegree d →
    ∃ M : Fin d → G.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
      ∀ u v, G.Adj u v → ∃! i, (M i).Adj u v := by
  intro d
  induction d with
  | zero =>
    intro G _ _ hG
    refine ⟨fun i => i.elim0, fun i => i.elim0, ?_⟩
    intro u v h
    exfalso
    have h0 := hG.degree_eq u
    rw [← card_neighborFinset_eq_degree, Finset.card_eq_zero] at h0
    have : v ∈ G.neighborFinset u := (mem_neighborFinset _ _ _).mpr h
    rw [h0] at this
    simp at this
  | succ d ih =>
    intro G _ hc hG
    classical
    obtain ⟨M0, hM0⟩ := exists_pm (Nat.succ_pos d) hG hc
    let G' : SimpleGraph V := G.deleteEdges M0.edgeSet
    have hadj' : ∀ u v, G'.Adj u v ↔ G.Adj u v ∧ ¬ M0.Adj u v := by
      intro u v
      simp [G', deleteEdges_adj]
    have hc' : G'.Colorable 2 := hc.mono_left (deleteEdges_le _)
    have hreg' : G'.IsRegularOfDegree d := by
      intro v
      obtain ⟨w0, hw0, hw0u⟩ := (Subgraph.isPerfectMatching_iff.mp hM0) v
      have : G'.neighborFinset v = (G.neighborFinset v).erase w0 := by
        ext w
        simp only [mem_neighborFinset, Finset.mem_erase, hadj']
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨?_, h1⟩
          rintro rfl
          exact h2 hw0
        · rintro ⟨h1, h2⟩
          refine ⟨h2, fun hm => h1 (hw0u w hm)⟩
      rw [← card_neighborFinset_eq_degree, this, Finset.card_erase_of_mem
        ((mem_neighborFinset _ _ _).mpr (M0.adj_sub hw0)), card_neighborFinset_eq_degree,
        hG.degree_eq]
      rfl
    obtain ⟨M', hM', hcov⟩ := ih G' hc' hreg'
    let lift : Fin d → G.Subgraph := fun i =>
      { verts := (M' i).verts
        Adj := (M' i).Adj
        adj_sub := fun h => ((hadj' _ _).mp ((M' i).adj_sub h)).1
        edge_vert := fun h => (M' i).edge_vert h
        symm := (M' i).symm }
    have hlift : ∀ i, (lift i).IsPerfectMatching := by
      intro i
      rw [Subgraph.isPerfectMatching_iff]
      exact Subgraph.isPerfectMatching_iff.mp (hM' i)
    refine ⟨Fin.cons M0 lift, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hM0
      · simpa using hlift j
    · intro u v huv
      by_cases hm : M0.Adj u v
      · refine ⟨0, by simpa using hm, fun j hj => ?_⟩
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · rfl
        exfalso
        have hj' := hj
        have hj'' : (M' j').Adj u v := by simpa [lift] using hj'
        exact ((hadj' u v).mp ((M' j').adj_sub hj'')).2 hm
      · have hG'uv : G'.Adj u v := (hadj' u v).mpr ⟨huv, hm⟩
        obtain ⟨j, hj, hju⟩ := hcov u v hG'uv
        refine ⟨j.succ, by simpa [lift] using hj, fun i hi => ?_⟩
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
        · exfalso; exact hm (by simpa using hi)
        · have := hju i' (by simpa [lift] using hi)
          rw [this]

lemma regular_of_decomp {G : SimpleGraph V} [DecidableRel G.Adj] (k : ℕ) (M : Fin k → G.Subgraph)
    (hM : ∀ i, (M i).IsPerfectMatching) (hcov : ∀ u v, G.Adj u v → ∃! i, (M i).Adj u v) :
    G.IsRegularOfDegree k := by
  classical
  intro v
  rw [← card_neighborFinset_eq_degree]
  have hex : ∀ i : Fin k, ∃ w, (M i).Adj v w := fun i =>
    (Subgraph.isPerfectMatching_iff.mp (hM i) v).exists
  choose p hp using hex
  have hc : (Finset.univ : Finset (Fin k)).card = (G.neighborFinset v).card := by
    refine Finset.card_bij (fun i _ => p i) (fun i _ => ?_) (fun i _ j _ hij => ?_) (fun w hw => ?_)
    · exact (mem_neighborFinset _ _ _).mpr ((M i).adj_sub (hp i))
    · obtain ⟨l, _, hl⟩ := hcov v (p i) ((M i).adj_sub (hp i))
      have h1 := hl i (hp i)
      have h2 := hl j (by rw [hij]; exact hp j)
      rw [h1, h2]
    · have hadj := (mem_neighborFinset _ _ _).mp hw
      obtain ⟨l, hl, _⟩ := hcov v w hadj
      refine ⟨l, Finset.mem_univ _, ?_⟩
      exact (Subgraph.isPerfectMatching_iff.mp (hM l) v).unique (hp l) hl
  rw [← hc]
  simp

theorem main_thm : ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Colorable 2 →
      ((∃ d : ℕ, G.IsRegularOfDegree d) ↔
        ∃ (k : ℕ) (M : Fin k → G.Subgraph), (∀ i, (M i).IsPerfectMatching) ∧
          ∀ u v, G.Adj u v → ∃! i, (M i).Adj u v) := by
  intro G _ hcol
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨d, decomp d G hcol hd⟩
  · rintro ⟨k, M, hM, hcov⟩
    exact ⟨k, regular_of_decomp k M hM hcov⟩

theorem OMA.solution : type_of% @OMA.S_mo_428212.main := by
  intro V _ _ G _ hcol
  exact main_thm G hcol
