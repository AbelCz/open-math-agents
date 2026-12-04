import OMAStatements.S_arxiv_2609_27799

-- Problem: Relative Logarithmic AKSZ Descent on Joyce Generalized Corners
-- Upstream: formal-conjectures statements/arxiv-2609.27799.lean:0 (declaration OMA.S_arxiv_2609_27799.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_arxiv_2609_27799 in
lemma OMA.comb_eq (a b c d e : ℤ) :
    combination a b c d e = (-b - c + d + e, a + b - c - d, b + 3 * c + d) := by
  simp only [combination, q₁, q₂, q₃, q₄, q₅, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring

open OMA.S_arxiv_2609_27799 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_27799.main := by
  refine ⟨?_, by decide, by decide, ?_⟩
  · rintro ⟨x, y, z⟩
    refine ⟨y - z, z, 0, 0, x + z, ?_⟩
    rw [OMA.comb_eq]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
  · intro a b c d e
    rw [OMA.comb_eq]
    constructor
    · intro h
      have h1 : -b - c + d + e = 0 := congrArg Prod.fst h
      have h2 : a + b - c - d = 0 := congrArg (fun p => p.2.1) h
      have h3 : b + 3 * c + d = 0 := congrArg (fun p => p.2.2) h
      refine ⟨(c, d + c), ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · show a = 2 * c + 2 * (d + c); omega
      · show b = -2 * c - (d + c); omega
      · rfl
      · show d = -c + (d + c); omega
      · show e = -2 * (d + c); omega
      · rintro ⟨s, t⟩ ⟨g1, g2, g3, g4, g5⟩
        simp only at g1 g2 g3 g4 g5
        refine Prod.ext ?_ ?_
        · show s = c; omega
        · show t = d + c; omega
    · rintro ⟨⟨s, t⟩, ⟨g1, g2, g3, g4, g5⟩, -⟩
      simp only at g1 g2 g3 g4 g5
      subst g1 g2 g3 g4 g5
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring
