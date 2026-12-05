import OMAStatements.S_mo_436091

open Polynomial

lemma son52_iter (j : ℕ) (p : ℝ[X]) :
    deriv^[j] (fun x : ℝ => p.eval x) = fun x => (derivative^[j] p).eval x := by
  induction j generalizing p with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have : deriv (fun x : ℝ => p.eval x) = fun x => (derivative p).eval x := by
      funext x; exact Polynomial.deriv p
    rw [this, ih]

lemma son52_zero (q : ℝ[X]) (k : ℕ) (hq : q.natDegree < k) {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ℓ : E →L[ℝ] ℝ) (z : E) :
    iteratedFDeriv ℝ k (fun w : E => q.eval (ℓ w)) z = 0 := by
  have h1 : iteratedFDeriv ℝ k ((fun t : ℝ => q.eval t) ∘ ℓ) z =
      (iteratedFDeriv ℝ k (fun t : ℝ => q.eval t) (ℓ z)).compContinuousLinearMap fun _ => ℓ :=
    ℓ.iteratedFDeriv_comp_right (n := (k : WithTop ℕ∞))
      (by simpa using Polynomial.contDiff_aeval (𝕜 := ℝ) q (k : WithTop ℕ∞)) z le_rfl
  have h2 : iteratedFDeriv ℝ k (fun t : ℝ => q.eval t) (ℓ z) = 0 := by
    rw [← norm_eq_zero, norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate,
      son52_iter, Polynomial.iterate_derivative_eq_zero hq]
    simp
  have h3 : (fun w : E => q.eval (ℓ w)) = (fun t : ℝ => q.eval t) ∘ ℓ := rfl
  rw [h3, h1, h2]
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_436091.main := by
  intro n k hn hk x K hconv hb hint hx
  rintro ⟨Cb, hC⟩
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  -- a nonzero functional killing x i0 - x i1
  obtain ⟨v, hv, hv0⟩ : ∃ v : (EuclideanSpace ℝ (Fin n)), v ∈ (ℝ ∙ (x i0 - x i1))ᗮ ∧ v ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h1 : (ℝ ∙ (x i0 - x i1))ᗮ = ⊥ := Submodule.eq_bot_iff _ |>.mpr hcon
    rw [Submodule.orthogonal_eq_bot_iff] at h1
    have h2 : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) ≤ 1 := by
      have h4 : Module.finrank ℝ (ℝ ∙ (x i0 - x i1)) ≤ 1 := by
        simpa using finrank_span_le_card (R := ℝ) ({x i0 - x i1} : Set (EuclideanSpace ℝ (Fin n)))
      rw [h1, finrank_top] at h4
      exact h4
    have h3 : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
    omega
  have hvd : inner ℝ v (x i0 - x i1) = 0 := by
    have := (Submodule.mem_orthogonal _ _).mp hv (x i0 - x i1) (Submodule.mem_span_singleton_self _)
    rw [real_inner_comm]; exact this
  let ℓ : (EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ := innerSL ℝ v
  have hℓv : ℓ v ≠ 0 := by
    show inner ℝ v v ≠ 0
    intro h; exact hv0 (inner_self_eq_zero.mp h)
  have hℓx : ℓ (x i0) = ℓ (x i1) := by
    have : ℓ (x i0 - x i1) = 0 := hvd
    rw [map_sub] at this
    linarith
  let q : ℝ[X] := ∏ j : Fin (k - 1), (X - C (ℓ (x ⟨j.1 + 1, by omega⟩)))
  have hqdeg : q.natDegree < k := by
    have : q.natDegree = k - 1 := by
      simp only [q]
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C _)]
      simp
    omega
  have hq0 : q ≠ 0 := (monic_prod_of_monic _ _ (fun j _ => monic_X_sub_C _)).ne_zero
  have hroot : ∀ i : Fin k, q.eval (ℓ (x i)) = 0 := by
    intro i
    simp only [q, eval_prod, eval_sub, eval_X, eval_C]
    by_cases h0 : i.1 = 0
    · apply Finset.prod_eq_zero (i := (⟨0, by omega⟩ : Fin (k-1))) (Finset.mem_univ _)
      have : i = i0 := Fin.ext h0
      subst this
      rw [hℓx]
      simp [i1]
    · apply Finset.prod_eq_zero (i := (⟨i.1 - 1, by omega⟩ : Fin (k-1))) (Finset.mem_univ _)
      have : (⟨i.1 - 1 + 1, by omega⟩ : Fin k) = i := Fin.ext (by simp; omega)
      rw [this]; simp
  have hcd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w : (EuclideanSpace ℝ (Fin n)) => q.eval (ℓ w)) := by
    have := (by simpa using Polynomial.contDiff_aeval (𝕜 := ℝ) q ((⊤ : ℕ∞) : WithTop ℕ∞) :
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t : ℝ => q.eval t))
    exact this.comp ℓ.contDiff
  have hzero := hC (fun w : (EuclideanSpace ℝ (Fin n)) => q.eval (ℓ w)) hcd hroot 0
    (fun z _ => by rw [son52_zero q k hqdeg ℓ z]; simp)
  -- find a point of K where it is nonzero
  obtain ⟨y0, hy0⟩ := hint
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y0 hy0
  have hfin : (q.roots.toFinset : Set ℝ).Finite := q.roots.toFinset.finite_toSet
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  set c : ℝ := ℓ v with hc
  let T : Set ℝ := {s | q.eval (ℓ y0 + s * c) = 0}
  have hTfin : T.Finite := by
    have hinj : Function.Injective (fun s : ℝ => ℓ y0 + s * c) := by
      intro a b hab
      have : a * c = b * c := by simpa using hab
      exact mul_right_cancel₀ hℓv this
    refine Set.Finite.subset (hfin.preimage hinj.injOn) ?_
    intro s hs
    simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset, mem_roots hq0]
    exact hs
  obtain ⟨s, hs, hsT⟩ := (Set.Ioo_infinite (show (0:ℝ) < ε / ‖v‖ by positivity)).exists_notMem_finite hTfin
  have hyK : y0 + s • v ∈ K := by
    have : y0 + s • v ∈ Metric.ball y0 ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      have : y0 + s • v - y0 = s • v := by abel
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos hs.1]
      calc s * ‖v‖ < ε / ‖v‖ * ‖v‖ := by gcongr; exact hs.2
        _ = ε := by field_simp
    exact interior_subset (hball this)
  have := hzero (y0 + s • v) hyK
  simp only [mul_zero] at this
  apply hsT
  show q.eval (ℓ y0 + s * c) = 0
  have h2 : ℓ (y0 + s • v) = ℓ y0 + s * c := by simp [hc]
  rw [h2] at this
  exact abs_nonpos_iff.mp this
