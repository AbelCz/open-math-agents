import OMAStatements.S_mo_226289
import Mathlib
open OMA.S_mo_226289 Polynomial
open scoped Polynomial

lemma esymm_eval (s : Multiset ℂ) (k : ℕ) (t : ℂ) :
    (((s.map Polynomial.C : Multiset ℂ[X])).esymm k).eval t = s.esymm k := by
  have h1 : ∀ m : Multiset ℂ, ((m.map Polynomial.C).prod).eval t = m.prod := by
    intro m
    induction m using Multiset.induction with
    | empty => simp
    | cons a m ih => simp [ih]
  have h2 : ∀ m : Multiset (Multiset ℂ),
      (Polynomial.eval t (m.map (fun u => (u.map Polynomial.C).prod)).sum) = (m.map Multiset.prod).sum := by
    intro m
    induction m using Multiset.induction with
    | empty => simp
    | cons a m ih => simp [ih, h1]
  simp only [Multiset.esymm, Multiset.powersetCard_map, Multiset.map_map, Function.comp_def]
  exact h2 _

lemma cc_eval {n : ℕ} (x : Fin (n + 1) → ℂ) (k : Fin (n + 1)) (j : Fin n) :
    (complementCoeffs x j).eval (x k) = ((Finset.univ.val.map x).erase (x k)).esymm (j.val + 1) := by
  have hmem : x k ∈ (Finset.univ.val.map x) := Multiset.mem_map.2 ⟨k, Finset.mem_univ k, rfl⟩
  have hcard : Multiset.card ((Finset.univ.val.map x).erase (x k)) = n := by
    rw [Multiset.card_erase_of_mem hmem]; simp
  unfold complementCoeffs
  simp only
  rw [← Polynomial.coe_evalRingHom, ← Polynomial.coeff_map]
  rw [Polynomial.map_divByMonic _ (Polynomial.monic_X_add_C _)]
  have hF : (∏ i : Fin (n + 1), (Polynomial.X + Polynomial.C (Polynomial.C (x i))) : ℂ[X][X]).map
      (Polynomial.evalRingHom (x k)) =
      ((Finset.univ.val.map x).map (fun r => Polynomial.X + Polynomial.C r)).prod := by
    rw [Polynomial.map_prod, Finset.prod_eq_multiset_prod, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro i _
    simp
  rw [hF]
  have hX : (Polynomial.X + Polynomial.C (Polynomial.X : ℂ[X]) : ℂ[X][X]).map (Polynomial.evalRingHom (x k))
      = Polynomial.X + Polynomial.C (x k) := by simp
  rw [hX]
  conv_lhs => rw [← Multiset.cons_erase hmem]
  rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.mul_divByMonic_cancel_left _ (Polynomial.monic_X_add_C _)]
  rw [Multiset.prod_X_add_C_coeff _ (by rw [hcard]; omega), hcard]
  congr 1
  omega
lemma multiset_perm_split {n : ℕ} (x : Fin (n + 1) → ℂ) (σ : Equiv.Perm (Fin (n + 1))) :
    (Finset.univ.val.map fun i : Fin n => x (σ i.succ)) = (Finset.univ.val.map x).erase (x (σ 0)) := by
  have h1 : (Finset.univ.val.map x) = Finset.univ.val.map (fun i => x (σ i)) := by
    have := Multiset.map_univ_val_equiv σ
    calc Finset.univ.val.map x = (Finset.univ.val.map σ).map x := by rw [this]
      _ = _ := Multiset.map_map _ _ _
  have h2 : (Finset.univ.val.map (fun i : Fin (n+1) => x (σ i))) =
      x (σ 0) ::ₘ (Finset.univ.val.map fun i : Fin n => x (σ i.succ)) := by
    simp [Fin.univ_val_map, List.ofFn_succ]
  rw [h1, h2, Multiset.erase_cons_head]

theorem OMA.solution : type_of% @OMA.S_mo_226289.main := by
  intro n p hp
  obtain ⟨q, hq⟩ : ∃ q : MvPolynomial (Fin n) ℂ[X],
      MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) ℂ[X] (i.val + 1)) q = p := by
    obtain ⟨q, hq⟩ := (MvPolynomial.esymmAlgHom_fin_bijective (R := ℂ[X]) n).2 ⟨p, hp⟩
    refine ⟨q, ?_⟩
    have := MvPolynomial.esymmAlgHom_apply (σ := Fin n) (R := ℂ[X]) q
    rw [hq] at this
    exact this.symm
  refine ⟨q, fun x => ?_⟩
  have claimA : ∀ σ : Equiv.Perm (Fin (n + 1)),
      Polynomial.eval (x (σ 0))
        (MvPolynomial.aeval (fun i : Fin n => Polynomial.C (x (σ i.succ))) p) =
      Polynomial.eval (x (σ 0)) (MvPolynomial.eval (complementCoeffs x) q) := by
    intro σ
    rw [← hq]
    clear hq hp
    induction q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq =>
      simp only [map_add, Polynomial.eval_add, hp, hq]
    | mul_X p i h =>
      have hv : Polynomial.eval (x (σ 0)) (MvPolynomial.aeval (fun i : Fin n => Polynomial.C (x (σ i.succ)))
          (MvPolynomial.esymm (Fin n) ℂ[X] (i.val + 1))) = Polynomial.eval (x (σ 0)) (complementCoeffs x i) := by
        rw [MvPolynomial.aeval_esymm_eq_multiset_esymm, cc_eval, ← multiset_perm_split]
        have := esymm_eval (Finset.univ.val.map fun i : Fin n => x (σ i.succ)) (i.val + 1) (x (σ 0))
        rw [Multiset.map_map] at this
        exact this
      simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, Polynomial.eval_mul]
      rw [h, hv]
  have hσ : ∀ σ : Equiv.Perm (Fin (n + 1)),
      (Polynomial.eval (x (σ 0))
        (MvPolynomial.aeval (fun i : Fin n => Polynomial.C (x (σ i.succ))) p) = 0) ↔
      Polynomial.eval (x (σ 0)) (MvPolynomial.eval (complementCoeffs x) q) = 0 := by
    intro σ; rw [claimA σ]
  rw [forall_congr' hσ]
  generalize MvPolynomial.eval (complementCoeffs x) q = P
  constructor
  · intro h
    by_cases hP : P = 0
    · rw [hP]; exact dvd_zero _
    show (((Finset.univ.image x).val.map (fun z => Polynomial.X - Polynomial.C z)).prod) ∣ P
    rw [Multiset.prod_X_sub_C_dvd_iff_le_roots hP, Multiset.le_iff_subset (Finset.nodup _)]
    intro z hz
    have hz' : z ∈ Finset.univ.image x := hz
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hz'
    rw [Polynomial.mem_roots hP]
    have := h (Equiv.swap 0 k)
    simpa using this
  · intro h σ
    have h1 : (Polynomial.X - Polynomial.C (x (σ 0))) ∣ P :=
      (Finset.dvd_prod_of_mem (fun z => Polynomial.X - Polynomial.C z)
        (Finset.mem_image_of_mem x (Finset.mem_univ (σ 0)))).trans h
    exact Polynomial.dvd_iff_isRoot.1 h1
