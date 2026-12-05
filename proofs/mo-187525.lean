import OMAStatements.S_mo_187525

-- Problem: combinatorial rectangles
-- Upstream: formal-conjectures statements/mo-187525.lean:0 (declaration OMA.S_mo_187525.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_187525.main := by
  intro h
  obtain ⟨c, d, hc, hd, H⟩ := h 1 one_pos
  have h1 := H 1 one_pos
  obtain ⟨A, k, hk, hpart, hocc⟩ := h1
  have hconst : ∀ b : Bool, OMA.S_mo_187525.HasMonochromaticPartition
      (fun (_ _ : Fin 1) => b) 1 := by
    intro b
    refine ⟨fun _ => Finset.univ, fun _ => Finset.univ, fun _ => b, ?_, ?_, ?_⟩
    · intro r; exact ⟨Finset.univ_nonempty, Finset.univ_nonempty⟩
    · intro i j
      refine ⟨0, ⟨Finset.mem_univ _, Finset.mem_univ _⟩, fun r _ => Subsingleton.elim _ _⟩
    · intro r i j _ _; rfl
  obtain ⟨r1, c1, -, -, e1⟩ := hocc (fun _ _ => true) (hconst true)
  obtain ⟨r2, c2, -, -, e2⟩ := hocc (fun _ _ => false) (hconst false)
  have hk1 : k = 1 := by
    have : (k : ℝ) = 1 := by rw [hk]; simp [Real.rpow_def_of_pos, Real.one_rpow]
    exact_mod_cast this
  subst hk1
  obtain ⟨rows, cols, color, -, hcov, hcol⟩ := hpart
  have hall : ∀ i j, A i j = color 0 := by
    intro i j
    obtain ⟨r, ⟨hi, hj⟩, -⟩ := hcov i j
    rw [hcol r i j hi hj, Subsingleton.elim r 0]
  have a1 := e1 0 0
  have a2 := e2 0 0
  rw [hall] at a1 a2
  simp only at a1 a2
  rw [a1] at a2
  exact Bool.noConfusion a2
