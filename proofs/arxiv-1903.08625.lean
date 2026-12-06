import OMAStatements.S_arxiv_1903_08625

-- Problem: Solovay reduction and continuity
-- Upstream: formal-conjectures statements/arxiv-1903.08625.lean:0 (declaration OMA.S_arxiv_1903_08625.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_08625.main := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨2, 1, fun q => Part.some q, by norm_num, by norm_num, Computable.partrec Computable.id, ?_⟩
    intro q hq
    refine ⟨q, Part.mem_some _, hq, ?_⟩
    have : 0 < x - OMA.S_arxiv_1903_08625.value q := by linarith
    push_cast
    linarith
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ ⟨d1, k1, f1, hd1, hk1, pf1, h1⟩ ⟨d2, k2, f2, hd2, hk2, pf2, h2⟩
    refine ⟨d1 ^ k2 * d2, k1 * k2, fun q => (f2 q).bind f1, by positivity, Nat.mul_pos hk1 hk2,
      Partrec.bind pf2 (Partrec.comp pf1 Computable.snd), ?_⟩
    intro q hq
    obtain ⟨r, hr, hry, hr2⟩ := h2 q hq
    obtain ⟨s, hs, hsx, hs2⟩ := h1 r hry
    refine ⟨s, Part.mem_bind_iff.2 ⟨r, hr, hs⟩, hsx, ?_⟩
    have hpos : 0 ≤ x - OMA.S_arxiv_1903_08625.value s := by linarith
    have hd1' : (0:ℝ) < d1 := by exact_mod_cast hd1
    have e1 : ((x - OMA.S_arxiv_1903_08625.value s) ^ k1) ^ k2 <
        ((d1 : ℝ) * (y - OMA.S_arxiv_1903_08625.value r)) ^ k2 :=
      pow_lt_pow_left₀ hs2 (pow_nonneg hpos _) (by omega)
    have e2 : ((y - OMA.S_arxiv_1903_08625.value r) ^ k2) < d2 * (z - OMA.S_arxiv_1903_08625.value q) := hr2
    rw [← pow_mul] at e1
    rw [mul_pow] at e1
    have e3 : (d1 : ℝ) ^ k2 * (y - OMA.S_arxiv_1903_08625.value r) ^ k2 <
        (d1 : ℝ) ^ k2 * (d2 * (z - OMA.S_arxiv_1903_08625.value q)) :=
      mul_lt_mul_of_pos_left e2 (by positivity)
    push_cast
    calc _ < _ := e1
      _ < _ := e3
      _ = _ := by ring
