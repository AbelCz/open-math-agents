import OMAStatements.S_mo_286183

open OMA.S_mo_286183 in
theorem OMA.solution : type_of% @OMA.S_mo_286183.main := by
  let u : Plane → ℝ := fun z => -(z.1 ^ 2 + z.2 ^ 2)
  have hcd : ContDiff ℝ 1 u := by
    apply ContDiff.neg
    fun_prop
  have hsc : StrictConcaveOn ℝ Set.univ u := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ hxy a b ha hb hab
    have hb' : b = 1 - a := by linarith
    subst hb'
    simp only [u, smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
    have hne : (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 > 0 := by
      by_contra h
      apply hxy
      have h1 : x.1 - y.1 = 0 := by nlinarith [sq_nonneg (x.1 - y.1), sq_nonneg (x.2 - y.2)]
      have h2 : x.2 - y.2 = 0 := by nlinarith [sq_nonneg (x.1 - y.1), sq_nonneg (x.2 - y.2)]
      exact Prod.ext (by linarith) (by linarith)
    have : 0 < a * (1 - a) := mul_pos ha hb
    nlinarith [mul_pos this hne]
  refine ⟨u, u, {(0, 0)}, (0, 0), hcd, hsc, hcd, hsc, ?_, rfl⟩
  intro x
  simp only [Set.mem_singleton_iff, forall_eq]
  constructor
  · intro hx; subst hx; simp [better]
  · intro h
    by_contra hx
    have hx' : x.1 ^ 2 + x.2 ^ 2 > 0 := by
      by_contra h0
      apply hx
      have h1 : x.1 = 0 := by nlinarith [sq_nonneg x.1, sq_nonneg x.2]
      have h2 : x.2 = 0 := by nlinarith [sq_nonneg x.1, sq_nonneg x.2]
      exact Prod.ext h1 h2
    apply h.1
    simp only [better, u]
    constructor <;> simp <;> nlinarith
