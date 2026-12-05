import OMAStatements.S_mo_429367

open Polynomial Matrix

lemma son52_det_deriv {n : ℕ} (f : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (t : ℝ) (h : ∀ i j, HasDerivAt (fun s => f s i j) (B i j) t) :
    HasDerivAt (fun s => (f s).det)
      (∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∑ i : Fin n, B (σ i) i * ∏ j ∈ Finset.univ.erase i, f t (σ j) j) t := by
  have e : (fun s => (f s).det) = fun s => ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, f s (σ i) i := by
    funext s; rw [Matrix.det_apply]; simp [Units.smul_def]
  rw [e]
  refine HasDerivAt.fun_sum fun σ _ => ?_
  refine HasDerivAt.const_mul _ ?_
  have := HasDerivAt.fun_finsetProd (u := Finset.univ) (x := t)
    (f := fun i : Fin n => fun s => f s (σ i) i) (f' := fun i => B (σ i) i)
    (fun i _ => h (σ i) i)
  convert this using 1
  exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_429367.main := by
  intro n A B t hA
  have hev : ∀ u : ℝ, (det ((X : ℝ[X]) • B.map C + (A t).map C)).eval u = (A t + u • B).det := by
    intro u
    have := (Polynomial.evalRingHom u).map_det ((X : ℝ[X]) • B.map C + (A t).map C)
    simp only [Polynomial.coe_evalRingHom] at this
    rw [this]
    congr 1
    ext i j
    simp [add_comm]
    ring
  refine ⟨det ((X : ℝ[X]) • B.map C + (A t).map C), hev, ?_, ?_, ?_⟩
  · simpa using coeff_det_X_add_C_zero B (A t)
  · have h1 : HasDerivAt (fun s => (A s).det)
        (∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∑ i : Fin n, B (σ i) i * ∏ j ∈ Finset.univ.erase i, A t (σ j) j) t :=
      son52_det_deriv A B t hA
    have h2 : HasDerivAt (fun u : ℝ => (A t + u • B).det)
        (∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∑ i : Fin n, B (σ i) i * ∏ j ∈ Finset.univ.erase i,
            (A t + (0:ℝ) • B) (σ j) j) 0 := by
      refine son52_det_deriv (fun u : ℝ => A t + u • B) B 0 ?_
      intro i j
      have e : (fun s : ℝ => (A t + s • B) i j) = fun s => A t i j + s * B i j := by
        funext s; simp
      rw [e]
      have := ((hasDerivAt_id' (0:ℝ)).mul_const (B i j)).const_add (A t i j)
      rw [one_mul] at this
      exact this
    have h3 : deriv (fun u : ℝ => (A t + u • B).det) 0 =
        (derivative (det ((X : ℝ[X]) • B.map C + (A t).map C))).eval 0 := by
      rw [← Polynomial.deriv]
      congr 1
      funext u
      exact (hev u).symm
    rw [h1.deriv]
    have h4 := h2.deriv
    rw [h3] at h4
    simp only [zero_smul, add_zero] at h4
    rw [← h4, ← Polynomial.coeff_zero_eq_eval_zero, coeff_derivative]
    simp
  · simpa using coeff_det_X_add_C_card B (A t)
