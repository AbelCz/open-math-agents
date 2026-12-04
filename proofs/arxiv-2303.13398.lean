import OMAStatements.S_arxiv_2303_13398

-- Problem: $SO(3)$-Berezin-Toeplitz quantization and the AJ conjecture
-- Upstream: formal-conjectures statements/arxiv-2303.13398.lean:0 (declaration OMA.S_arxiv_2303_13398.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_arxiv_2303_13398 in
lemma OMA.comp (r : ℕ) (a b c d : ℤ) (φ : ℝ → ℝ → ℂ) (p q : ℝ) :
    magneticTranslate r c d (magneticTranslate r a b φ) p q =
      phase r ^ (a * d - b * c) * magneticTranslate r (a + c) (b + d) φ p q := by
  unfold magneticTranslate phase
  rw [← Complex.exp_int_mul]
  have hm : (2 * (r : ℝ) + 1) ≠ 0 := by positivity
  have hmc : (2 * (r : ℂ) + 1) ≠ 0 := by exact_mod_cast hm
  have e1 : p + (c : ℝ) / (2 * (r : ℝ) + 1) + (a : ℝ) / (2 * (r : ℝ) + 1) =
      p + ((a + c : ℤ) : ℝ) / (2 * (r : ℝ) + 1) := by push_cast; ring
  have e2 : q + (d : ℝ) / (2 * (r : ℝ) + 1) + (b : ℝ) / (2 * (r : ℝ) + 1) =
      q + ((b + d : ℤ) : ℝ) / (2 * (r : ℝ) + 1) := by push_cast; ring
  rw [e1, e2, ← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  push_cast
  field_simp
  ring

open OMA.S_arxiv_2303_13398 in
lemma OMA.lin (r : ℕ) (a b c d : ℤ) (φ : ℝ → ℝ → ℂ) (p q : ℝ) :
    magneticTranslate r c d (curve r a b φ) p q =
      -(magneticTranslate r c d (magneticTranslate r a b φ) p q +
        magneticTranslate r c d (magneticTranslate r (-a) (-b) φ) p q) := by
  simp only [magneticTranslate, curve]
  ring

open OMA.S_arxiv_2303_13398 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2303_13398.main := by
  intro r a b c d φ p q
  have h0 : curve r c d (curve r a b φ) p q =
      -(magneticTranslate r c d (curve r a b φ) p q +
        magneticTranslate r (-c) (-d) (curve r a b φ) p q) := rfl
  have h1 := OMA.comp r a b c d φ p q
  have h2 := OMA.comp r (-a) (-b) c d φ p q
  have h3 := OMA.comp r a b (-c) (-d) φ p q
  have h4 := OMA.comp r (-a) (-b) (-c) (-d) φ p q
  rw [show -a * d - -b * c = b * c - a * d by ring, show -a + c = -(a - c) by ring,
    show -b + d = -(b - d) by ring] at h2
  rw [show a * -d - b * -c = b * c - a * d by ring, show a + -c = a - c by ring,
    show b + -d = b - d by ring] at h3
  rw [show -a * -d - -b * -c = a * d - b * c by ring, show -a + -c = -(a + c) by ring,
    show -b + -d = -(b + d) by ring] at h4
  rw [h0, OMA.lin, OMA.lin, h1, h2, h3, h4]
  unfold curve
  ring
