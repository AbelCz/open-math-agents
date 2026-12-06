import OMAStatements.S_mo_503383

open OMA.S_mo_503383 NormedSpace

lemma four_prod_deriv {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (a b c d : A) :
    iteratedDeriv 2 (fun t : ℝ => exp (t • a) * exp (t • b) * exp (t • c) * exp (t • d)) 0 =
      a * a + b * b + c * c + d * d +
      2 • (a * b + a * c + a * d + b * c + b * d + c * d) := by
  have hE : ∀ (x : A) (t : ℝ), HasDerivAt (fun u : ℝ => exp (u • x)) (exp (t • x) * x) t :=
    fun x t => hasDerivAt_exp_smul_const x t
  have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => exp (t • a) * exp (t • b) * exp (t • c) * exp (t • d))
      ((((exp (t • a) * a) * exp (t • b) + exp (t • a) * (exp (t • b) * b)) * exp (t • c)
        + (exp (t • a) * exp (t • b)) * (exp (t • c) * c)) * exp (t • d)
        + ((exp (t • a) * exp (t • b)) * exp (t • c)) * (exp (t • d) * d)) t := by
    intro t
    exact (((hE a t).mul (hE b t)).mul (hE c t)).mul (hE d t)
  have h2 : deriv (fun t : ℝ => exp (t • a) * exp (t • b) * exp (t • c) * exp (t • d)) =
      fun t => ((((exp (t • a) * a) * exp (t • b) + exp (t • a) * (exp (t • b) * b)) * exp (t • c)
        + (exp (t • a) * exp (t • b)) * (exp (t • c) * c)) * exp (t • d)
        + ((exp (t • a) * exp (t • b)) * exp (t • c)) * (exp (t • d) * d)) := by
    funext t; exact (h1 t).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, h2]
  have ea := hE a 0
  have eb := hE b 0
  have ec := hE c 0
  have ed := hE d 0
  have k1 := ((ea.mul_const a).mul eb).add (ea.mul (eb.mul_const b))
  have k2 := (k1.mul ec).add ((ea.mul eb).mul (ec.mul_const c))
  have k3 := (k2.mul ed).add (((ea.mul eb).mul ec).mul (ed.mul_const d))
  refine k3.deriv.trans ?_
  simp
  noncomm_ring

theorem OMA.solution : type_of% @OMA.S_mo_503383.main := by
  intro A _ _ _ X Y
  have e : (fun t : ℝ => NormedSpace.exp (t • X) * NormedSpace.exp (t • Y) *
        NormedSpace.exp ((-t) • X) * NormedSpace.exp ((-t) • Y)) =
      fun t : ℝ => NormedSpace.exp (t • X) * NormedSpace.exp (t • Y) *
        NormedSpace.exp (t • (-X)) * NormedSpace.exp (t • (-Y)) := by
    funext t; simp [neg_smul, smul_neg]
  rw [e, four_prod_deriv]
  rw [two_nsmul, two_smul ℝ]
  noncomm_ring
