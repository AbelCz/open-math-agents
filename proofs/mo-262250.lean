import OMAStatements.S_mo_262250

-- Problem: On discrepancy of integer sequences related to Erdos-Turan-Koksma
-- Upstream: formal-conjectures statements/mo-262250.lean:0 (declaration OMA.S_mo_262250.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Counterexample: k = 1, n = 1, a = (1), eta = 1/2, ell = 1, p = 2.
-- Then m would need 1 < m < 2 - 1 = 1.

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_262250.main) := by
  intro h
  have h' := h 1 1 (fun _ => 1) (1 / 2) 1 2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by intro i; norm_num)
    (by
      intro d hd _ i
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      simpa using hd)
    Nat.prime_two (by simp) (by simp)
  obtain ⟨m, h1, h2, _⟩ := h'
  simp only [Nat.cast_one, Real.one_rpow, Nat.cast_ofNat] at h1 h2
  linarith
