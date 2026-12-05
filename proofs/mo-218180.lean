import OMAStatements.S_mo_218180

open OMA.S_mo_218180

lemma run_eq_aux {V : Type} [DecidableEq V] (t : QueryTree V) (v : V)
    (h : v ∉ t.misses.1) : t.run v = t.misses.2 := by
  induction t with
  | answer a => simp [QueryTree.run, QueryTree.misses]
  | query a hit miss _ ihm =>
    simp only [QueryTree.misses, List.mem_cons, not_or] at h
    simp only [QueryTree.run, QueryTree.misses]
    rw [if_neg (Ne.symm h.1)]
    exact ihm h.2

theorem OMA.solution : type_of% @OMA.S_mo_218180.main := by
  intro n
  refine ⟨fun v => ⟨⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩, fun w => ?_⟩, ?_⟩
  · simp only [objective, smul_eq_mul]
    have e : a • x + b • y - vertex v = a • (x - vertex v) + b • (y - vertex v) := by
      have : vertex v = (a + b) • vertex v := by rw [hab, one_smul]
      calc a • x + b • y - vertex v = a • x + b • y - (a + b) • vertex v := by rw [← this]
        _ = _ := by rw [smul_sub, smul_sub, add_smul]; abel
    rw [e]
    calc ‖a • (x - vertex v) + b • (y - vertex v)‖
        ≤ ‖a • (x - vertex v)‖ + ‖b • (y - vertex v)‖ := norm_add_le _ _
      _ = a * ‖x - vertex v‖ + b * ‖y - vertex v‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  · simp only [objective]
    split_ifs with hw
    · subst hw; simp
    · have hle : ‖vertex w - vertex v‖ ≤ 2 := by
        refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => ?_
        simp only [vertex, Pi.sub_apply]
        split_ifs <;> norm_num
      obtain ⟨i, hi⟩ : ∃ i, w i ≠ v i := by
        by_contra hc; push_neg at hc; exact hw (funext hc)
      have h2 : (2:ℝ) ≤ ‖vertex w - vertex v‖ := by
        refine le_trans ?_ (norm_le_pi_norm _ i)
        simp only [vertex, Pi.sub_apply]
        cases hwi : w i <;> cases hvi : v i <;> simp_all
        all_goals norm_num
      linarith
  · intro t ht
    have hsub : (Finset.univ : Finset (Fin n → Bool)) ⊆ insert t.misses.2 t.misses.1.toFinset := by
      intro v _
      by_cases hv : v ∈ t.misses.1
      · exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr hv)
      · have := run_eq_aux t v hv
        rw [ht v] at this
        exact Finset.mem_insert.mpr (Or.inl this)
    have := Finset.card_le_card hsub
    have h2 := Finset.card_insert_le t.misses.2 t.misses.1.toFinset
    have h3 := List.toFinset_card_le t.misses.1
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
    omega
