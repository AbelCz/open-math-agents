import OMAStatements.S_mo_79198

open SimpleGraph OMA.S_mo_79198

lemma son52_nontree {V : Type} (G T : SimpleGraph V) (hTG : T ≤ G) (hT : T.IsTree)
    (u v : V) (huv : G.Adj u v) (hn : ¬ T.Adj u v) : G.girth - 1 ≤ T.dist u v := by
  obtain ⟨p, hp, hlen⟩ := (hT.connected.preconnected u v).exists_path_of_dist
  let q : G.Walk v u := (p.mapLe hTG).reverse
  have hq : q.IsPath := by
    simpa [q] using hp.mapLe hTG
  have hcyc : (Walk.cons huv q).IsCycle := by
    rw [Walk.cons_isCycle_iff]
    refine ⟨hq, ?_⟩
    intro hmem
    simp only [q, Walk.edges_reverse, Walk.edges_mapLe_eq_edges, List.mem_reverse] at hmem
    exact hn (Walk.edges_subset_edgeSet p hmem)
  have := girth_le_length hcyc
  simp only [Walk.length_cons, q, Walk.length_reverse, Walk.length_mapLe] at this
  omega

lemma son52_sum {V : Type} [Fintype V] (G T : SimpleGraph V) (hTG : T ≤ G) (hT : T.IsTree)
    [Fintype G.edgeSet] [Fintype T.edgeSet] :
    (Fintype.card V - 1) + (G.girth - 1) * (G.edgeFinset.card - (Fintype.card V - 1)) ≤
      ∑ e ∈ G.edgeFinset, edgeDistance T e := by
  classical
  have hsub : T.edgeFinset ⊆ G.edgeFinset := edgeFinset_mono hTG
  have hcard : T.edgeFinset.card = Fintype.card V - 1 := by
    have := hT.card_edgeFinset
    omega
  rw [← Finset.sum_sdiff hsub]
  have h1 : ∑ e ∈ T.edgeFinset, edgeDistance T e = Fintype.card V - 1 := by
    rw [← hcard, Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun e he => ?_
    induction e using Sym2.ind with
    | _ u v =>
      have : T.Adj u v := by simpa using he
      simpa [edgeDistance] using (SimpleGraph.dist_eq_one_iff_adj.mpr this)
  have h2 : (G.girth - 1) * (G.edgeFinset.card - (Fintype.card V - 1)) ≤
      ∑ e ∈ G.edgeFinset \ T.edgeFinset, edgeDistance T e := by
    have : (G.edgeFinset \ T.edgeFinset).card = G.edgeFinset.card - (Fintype.card V - 1) := by
      rw [Finset.card_sdiff_of_subset hsub, hcard]
    rw [← this, mul_comm, ← smul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun e he => ?_
    induction e using Sym2.ind with
    | _ u v =>
      have h' := Finset.mem_sdiff.mp he
      have hG : G.Adj u v := by simpa using h'.1
      have hn : ¬ T.Adj u v := by simpa using h'.2
      simpa [edgeDistance] using son52_nontree G T hTG hT u v hG hn
  omega

theorem OMA.solution : type_of% @OMA.S_mo_79198.main := by
  intro V _ G hG
  classical
  letI : Fintype G.edgeSet := Fintype.ofFinite _
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  letI : Fintype T.edgeSet := Fintype.ofFinite _
  have hcard : Nat.card G.edgeSet = G.edgeFinset.card := by
    rw [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset_card]
  rw [hcard]
  unfold minStretch
  refine le_csInf ⟨_, T, hTG, hT, rfl⟩ ?_
  rintro s ⟨T', hT'G, hT', rfl⟩
  letI : Fintype T'.edgeSet := Fintype.ofFinite _
  exact son52_sum G T' hT'G hT'
