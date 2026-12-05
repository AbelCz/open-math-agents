import OMAStatements.S_mo_403284
import Mathlib

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_403284.main := by
  intro K _ _ n hn f hf
  haveI : Infinite K := CharZero.infinite K
  let AK := AlgebraicClosure K
  let i0 : Fin n := ⟨0, by omega⟩
  -- one variable restriction along a line
  let Ψ1 : (Fin n → K) → MvPolynomial (Fin n) K →+* Polynomial K := fun b =>
    (MvPolynomial.aeval (fun i => Polynomial.C (b i) * Polynomial.X) :
      MvPolynomial (Fin n) K →ₐ[K] Polynomial K).toRingHom
  have h_eval : ∀ b t (g : MvPolynomial (Fin n) K),
      (Ψ1 b g).eval t = MvPolynomial.eval (fun i => b i * t) g := by
    intro b t g
    induction g using MvPolynomial.induction_on with
    | C a => simp [Ψ1]
    | add p q hp hq => simp only [map_add, Polynomial.eval_add] at *; rw [hp, hq]
    | mul_X p j hp => simp only [map_mul, Polynomial.eval_mul] at *; rw [hp]; simp [Ψ1]
  obtain ⟨b, hb⟩ : ∃ b, (Ψ1 b f).natDegree ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hf (MvPolynomial.eval 0 f)
    apply MvPolynomial.funext
    intro x
    have h0 := hcon x
    rw [Polynomial.natDegree_eq_zero] at h0
    obtain ⟨c, hc⟩ := h0
    have e1 := h_eval x 1 f
    have e0 := h_eval x 0 f
    rw [← hc] at e1 e0
    simp at e1 e0
    have : MvPolynomial.eval x f = MvPolynomial.eval 0 f := by
      rw [← e1]; rw [e0]; simp
    simpa using this
  let s := Ψ1 b f
  let Φ : MvPolynomial (Fin n) K →+* Polynomial AK :=
    (Polynomial.mapRingHom (algebraMap K AK)).comp
      ((Polynomial.compRingHom (Polynomial.X ^ 2)).comp (Ψ1 b))
  let ι : Polynomial AK →+* MvPolynomial (Fin n) AK :=
    Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X i0)
  let u : Fin n → MvPolynomial (Fin n) K := fun i => MvPolynomial.C (b i) * MvPolynomial.X i0 ^ 2
  refine ⟨u, ?_⟩
  have hv : MvPolynomial.map (algebraMap K AK) (MvPolynomial.eval₂Hom MvPolynomial.C u f) = ι (Φ f) := by
    have : ((MvPolynomial.map (algebraMap K AK)).comp (MvPolynomial.eval₂Hom MvPolynomial.C u)) = ι.comp Φ := by
      apply MvPolynomial.ringHom_ext
      · intro a; simp [Φ, ι, Ψ1]
      · intro j; simp [Φ, ι, Ψ1, u]
    exact congrArg (fun F => F f) this
  intro v
  have hvv : v = ι (Φ f) := hv
  rw [hvv]
  let r := Φ f
  have hr : r = (Polynomial.map (algebraMap K AK) s).comp (Polynomial.X ^ 2) := by
    simp [r, Φ, s, Polynomial.map_comp]
  have hdeg : 2 ≤ r.natDegree := by
    rw [hr, Polynomial.natDegree_comp, Polynomial.natDegree_map]
    have : 0 < s.natDegree := Nat.pos_of_ne_zero hb
    simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X]
    omega
  have hev : ∀ a (p : Polynomial AK), MvPolynomial.eval (fun _ => a) (ι p) = p.eval a := by
    intro a p
    have : (MvPolynomial.eval (fun _ : Fin n => a)).comp ι = Polynomial.evalRingHom a := by
      apply Polynomial.ringHom_ext
      · intro c; simp [ι]
      · simp [ι]
    exact congrArg (fun F => F p) this
  have hroot : ∀ p : Polynomial AK, p.natDegree ≠ 0 → ¬ IsUnit (ι p) := by
    intro p hp hu
    have hp0 : p.degree ≠ 0 :=
      (Polynomial.natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hp)).ne'
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root p hp0
    have := (MvPolynomial.eval (fun _ : Fin n => a)).isUnit_map hu
    rw [hev] at this
    exact (ha ▸ this).ne_zero rfl
  have hr0 : r ≠ 0 := by
    intro h; rw [h] at hdeg; simp at hdeg
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have : r = 0 := by
      have hinj : Function.Injective ι := by
        intro p q hpq
        apply Polynomial.funext
        intro a
        have := congrArg (MvPolynomial.eval (fun _ : Fin n => a)) hpq
        rwa [hev, hev] at this
      apply hinj; rw [h]; simp
    exact hr0 this
  · exact hroot r (by omega)
  · intro hirr
    have hp0 : r.degree ≠ 0 := by
      exact (Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)).ne'
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root r hp0
    have hfac := Polynomial.mul_divByMonic_eq_iff_isRoot.mpr ha
    have hdq : (r /ₘ (Polynomial.X - Polynomial.C a)).natDegree ≠ 0 := by
      have := Polynomial.natDegree_divByMonic r (Polynomial.monic_X_sub_C a)
      simp only [Polynomial.natDegree_X_sub_C] at this
      omega
    have hm : ι r = ι (Polynomial.X - Polynomial.C a) * ι (r /ₘ (Polynomial.X - Polynomial.C a)) := by
      rw [← map_mul, hfac]
    rcases hirr.isUnit_or_isUnit hm with h | h
    · exact hroot _ (by simp) h
    · exact hroot _ hdq h
