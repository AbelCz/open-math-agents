import OMAStatements.S_mo_76825
theorem step_76825 {V : Type} (G : SimpleGraph V) (hG : G.Connected) (u v : V) (huv : u ≠ v) :
    (G ⊔ SimpleGraph.edge u v).Connected ∧
    (G ⊔ SimpleGraph.edge u v).dist = OMA.S_mo_76825.shortcutDistance G.dist (u, v) := by
  set G' := G ⊔ SimpleGraph.edge u v with hG'
  have hle : G ≤ G' := le_sup_left
  have hG'c : G'.Connected := hG.mono hle
  refine ⟨hG'c, ?_⟩
  have htri : ∀ a b c, G.dist a c ≤ G.dist a b + G.dist b c := fun a b c => hG.dist_triangle
  have htri' : ∀ a b c, G'.dist a c ≤ G'.dist a b + G'.dist b c := fun a b c => hG'c.dist_triangle
  have hself : ∀ a, G.dist a a = 0 := fun a => SimpleGraph.dist_self
  have hadj1 : ∀ a b, G.Adj a b → G.dist a b ≤ 1 := by
    intro a b h
    have := SimpleGraph.dist_le (G := G) (SimpleGraph.Walk.cons h SimpleGraph.Walk.nil)
    simpa using this
  have hadj1' : ∀ a b, G'.Adj a b → G'.dist a b ≤ 1 := by
    intro a b h
    have := SimpleGraph.dist_le (G := G') (SimpleGraph.Walk.cons h SimpleGraph.Walk.nil)
    simpa using this
  have hle' : ∀ a b, G'.dist a b ≤ G.dist a b := by
    intro a b
    obtain ⟨w, hw⟩ := hG.exists_walk_length_eq_dist a b
    have := SimpleGraph.dist_le (G := G') (w.mapLe hle)
    rw [SimpleGraph.Walk.length_mapLe, hw] at this
    exact this
  have hcomm : ∀ a b, G.dist a b = G.dist b a := fun a b => SimpleGraph.dist_comm
  have hcomm' : ∀ a b, G'.dist a b = G'.dist b a := fun a b => SimpleGraph.dist_comm
  have hwalk : ∀ x y (w : G'.Walk x y), OMA.S_mo_76825.shortcutDistance G.dist (u, v) x y ≤ w.length := by
    intro x y w
    induction w with
    | @nil a =>
      simp only [OMA.S_mo_76825.shortcutDistance, SimpleGraph.Walk.length_nil]
      have := hself a
      omega
    | @cons x z y h w' ih =>
      rw [SimpleGraph.Walk.length_cons]
      simp only [OMA.S_mo_76825.shortcutDistance] at ih ⊢
      rw [hG', SimpleGraph.sup_adj] at h
      rcases h with h | h
      · have a1 := hadj1 x z h
        have a2 := htri x z y
        have a3 := htri x z u
        have a4 := htri x z v
        omega
      · rw [SimpleGraph.edge_adj] at h
        obtain ⟨h | h, _⟩ := h
        · obtain ⟨hx, hz⟩ := h
          simp only [hx, hz] at ih ⊢
          have := hself u
          have := hself v
          omega
        · obtain ⟨hx, hz⟩ := h
          simp only [hx, hz] at ih ⊢
          have := hself u
          have := hself v
          omega
  funext x y
  apply le_antisymm
  · have e1 := hle' x y
    have e2 := htri' x u y
    have e3 := htri' u v y
    have e4 := hle' x u
    have e5 := hle' v y
    have e6 := hadj1' u v (by rw [hG', SimpleGraph.sup_adj, SimpleGraph.edge_adj]; right; exact ⟨Or.inl ⟨rfl, rfl⟩, huv⟩)
    have f2 := htri' x v y
    have f3 := htri' v u y
    have f4 := hle' x v
    have f5 := hle' u y
    have f6 := hadj1' v u (by rw [hG', SimpleGraph.sup_adj, SimpleGraph.edge_adj]; right; exact ⟨Or.inr ⟨rfl, rfl⟩, huv.symm⟩)
    simp only [OMA.S_mo_76825.shortcutDistance]
    omega
  · obtain ⟨w, hw⟩ := hG'c.exists_walk_length_eq_dist x y
    rw [← hw]
    exact hwalk x y w

theorem OMA.solution : type_of% @OMA.S_mo_76825.main := by
  intro V G hG sc
  induction sc generalizing G with
  | nil => intro _; rfl
  | cons uv rest ih =>
    intro hne
    obtain ⟨h1, h2⟩ := step_76825 G hG uv.1 uv.2 (hne uv (List.mem_cons_self))
    simp only [List.foldl_cons]
    have e : OMA.S_mo_76825.shortcutDistance G.dist uv = (OMA.S_mo_76825.addShortcut G uv).dist := by
      show _ = (G ⊔ SimpleGraph.edge uv.1 uv.2).dist
      rw [h2]
    rw [e]
    exact ih _ h1 (fun w hw => hne w (List.mem_cons_of_mem _ hw))
