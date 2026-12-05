import OMAStatements.S_mo_491013

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_491013.main) := by
  intro h
  have h2 := (h 2 1 le_rfl).2
  have hn : ¬ (2 ≤ 1) := by decide
  apply hn
  rw [← h 2 1 le_rfl]
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [hu] at hg
  rw [Finset.sum_pair (by decide)] at hg
  have e1 := congrFun (congrFun hg (fun _ => 0)) (fun _ => 0)
  have e2 := congrFun (congrFun hg (fun _ => 1)) (fun _ => 0)
  simp [OMA.S_mo_491013.P] at e1 e2
  intro i
  have c1 : ((fun _ : Fin 1 => (0 : Fin 2)) = (Equiv.swap (0 : Fin 2) 1) ∘ fun _ : Fin 1 => (0 : Fin 2)) ↔ False := by
    simp only [iff_false]
    intro h0
    have := congrFun h0 0
    simp at this
  have c2 : ((fun _ : Fin 1 => (1 : Fin 2)) = fun _ : Fin 1 => (0 : Fin 2)) ↔ False := by
    simp only [iff_false]
    intro h0
    have := congrFun h0 0
    simp at this
  have c3 : ((fun _ : Fin 1 => (1 : Fin 2)) = (Equiv.swap (0 : Fin 2) 1) ∘ fun _ : Fin 1 => (0 : Fin 2)) := by
    funext x
    simp
  have c4 : ((Equiv.swap (0 : Fin 2) 1) ∘ (fun _ : Fin 1 => (0 : Fin 2)) = fun _ : Fin 1 => (0 : Fin 2)) ↔ False := by
    simp only [iff_false]
    intro h0
    have := congrFun h0 0
    simp at this
  simp only [c1, c2, c3, c4, if_false, if_true, add_zero, zero_add] at e1 e2
  have hi : i ∈ (Finset.univ : Finset (Equiv.Perm (Fin 2))) := Finset.mem_univ i
  rw [hu] at hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · exact e1
  · exact e2
