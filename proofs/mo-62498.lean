import OMAStatements.S_mo_62498
import Mathlib
open Polynomial OMA.S_mo_62498
lemma samples_length (xs : List BinaryPoly) (k : ℕ) (a : BinaryPoly) :
    (samples xs k a).length = xs.length.choose k := by
  induction xs generalizing k a with
  | nil => cases k <;> simp [samples]
  | cons x xs ih =>
    cases k with
    | zero => simp [samples, ih]
    | succ k => simp only [samples, List.length_append, ih, List.length_cons]; rw [Nat.choose_succ_succ']; omega

lemma ch_nil (M : BinaryPoly) (k : ℕ) (r : BinaryPoly) :
    countHits M [] k r = by classical exact if k = 0 ∧ ¬ IsCoprime M r then 1 else 0 := by
  first | rfl | (rw [countHits]) | simp [countHits]

lemma ch_zero (M : BinaryPoly) (x : BinaryPoly) (t : List BinaryPoly) (r : BinaryPoly) :
    countHits M (x :: t) 0 r = countHits M t 0 r := by
  first | rfl | (rw [countHits]) | simp [countHits]

lemma ch_succ (M : BinaryPoly) (x : BinaryPoly) (t : List BinaryPoly) (k : ℕ) (r : BinaryPoly) :
    countHits M (x :: t) (k+1) r = countHits M t (k+1) r + countHits M t k ((r + x) %ₘ M) := by
  first | rfl | (rw [countHits]) | simp [countHits]

open Classical in
lemma inv (M : BinaryPoly) (xs : List BinaryPoly) :
    ∀ (k : ℕ) (a r : BinaryPoly) (c : BinaryPoly), a = r + M * c →
    countHits M xs k r = ((samples xs k a).filter (fun p => decide (¬ IsCoprime M p))).length := by
  induction xs with
  | nil =>
    intro k a r c h
    have hc : IsCoprime M a ↔ IsCoprime M r := by
      subst h
      exact IsCoprime.add_mul_left_right_iff
    cases k with
    | zero =>
      rw [ch_nil]
      by_cases hr : IsCoprime M r
      · have := hc.mpr hr; simp [samples, hr, this]
      · have : ¬ IsCoprime M a := fun h' => hr (hc.mp h')
        simp [samples, hr, this]
    | succ k => rw [ch_nil]; simp [samples]
  | cons x xs ih =>
    intro k a r c h
    cases k with
    | zero => rw [ch_zero]; simpa [samples] using ih 0 a r c h
    | succ k =>
      rw [ch_succ, samples, List.filter_append, List.length_append]
      rw [ih (k+1) a r c h]
      congr 1
      refine ih k (a + x) _ (c + ((r + x) /ₘ M)) ?_
      have := Polynomial.modByMonic_add_div (r + x) M
      rw [h]
      linear_combination (-1 : BinaryPoly) * this

open Classical in
lemma exists_iff (F : Finset BinaryPoly) (hF : ∀ p ∈ F, Irreducible p) (p : BinaryPoly) :
    (∃ q ∈ F, q ∣ p) ↔ ¬ IsCoprime (∏ q ∈ F, q) p := by
  constructor
  · rintro ⟨q, hq, hqp⟩ hcop
    have hu := hcop.isUnit_of_dvd' (Finset.dvd_prod_of_mem _ hq) hqp
    exact (hF q hq).not_isUnit hu
  · intro h
    by_contra hne
    push Not at hne
    apply h
    exact IsCoprime.prod_left fun q hq => ((hF q hq).coprime_iff_not_dvd).mpr (hne q hq)

open Classical in
theorem sol_aux :
    ∀ (lo hi d w : ℕ) (F : Finset BinaryPoly),
      (∀ p, p ∈ F ↔ Irreducible p ∧ lo ≤ p.natDegree ∧ p.natDegree ≤ hi) →
      let M := ∏ p ∈ F, p
      let powers : List BinaryPoly := (List.range d).map (fun i => X^i)
      let choices := samples powers w (X^d)
      choices.length = d.choose w ∧
      ((choices.filter (fun p => decide (∃ q ∈ F, q ∣ p))).length : ℚ) / (d.choose w : ℚ) =
        (countHits M powers w ((X^d) %ₘ M) : ℚ) / (d.choose w : ℚ) := by
  intro lo hi d w F hF M powers choices
  refine ⟨by simp [choices, samples_length, powers], ?_⟩
  have hirr : ∀ p ∈ F, Irreducible p := fun p hp => ((hF p).mp hp).1
  have h1 := inv M powers w (X^d) ((X^d) %ₘ M) ((X^d) /ₘ M) (by
    have := Polynomial.modByMonic_add_div (X^d) M
    exact this.symm)
  have h2 : (choices.filter (fun p => decide (∃ q ∈ F, q ∣ p))) =
      (choices.filter (fun p => decide (¬ IsCoprime M p))) := by
    apply List.filter_congr
    intro p _
    simp only [decide_eq_decide]
    exact exists_iff F hirr p
  rw [h2, ← h1]

theorem OMA.solution : type_of% @OMA.S_mo_62498.main := sol_aux
