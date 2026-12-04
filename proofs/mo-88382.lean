import OMAStatements.S_mo_88382
import Mathlib

open OMA.S_mo_88382 Finset
open scoped ENNReal BigOperators

namespace F2Coupon

variable {L : ℕ}

lemma hits_cons {t : ℕ} (i : Fin L) (w : Fin t → Fin L) (j : Fin L) :
    hits (Fin.cons i w : Fin (t+1) → Fin L) j = (if i = j then 1 else 0) + hits w j := by
  unfold hits
  rw [Fin.sum_univ_succ]
  simp [Fin.cons_zero, Fin.cons_succ]

lemma cap_cons {t : ℕ} (d : Fin L → ℕ) (i : Fin L) (w : Fin t → Fin L) :
    ∑ j, min (d j) (hits (Fin.cons i w : Fin (t+1) → Fin L) j)
      = (if d i = 0 then 0 else 1) + ∑ j, min (takeOne d i j) (hits w j) := by
  simp_rw [hits_cons]
  have hi : min (d i) ((if i = i then 1 else 0) + hits w i)
      = (if d i = 0 then 0 else 1) + min (takeOne d i i) (hits w i) := by
    rw [if_pos rfl]
    simp only [takeOne, Function.update_self]
    split_ifs with h <;> omega
  have hj : ∀ j ∈ univ.erase i, min (d j) ((if i = j then 1 else 0) + hits w j)
      = min (takeOne d i j) (hits w j) := by
    intro j hj
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    rw [if_neg (Ne.symm hne)]
    simp [takeOne, Function.update_of_ne hne]
  rw [← Finset.add_sum_erase _ _ (mem_univ i), hi, Finset.sum_congr rfl hj,
    ← Finset.add_sum_erase univ (fun j => min (takeOne d i j) (hits w j)) (mem_univ i)]
  ring

lemma takeOne_zero (d : Fin L → ℕ) (i : Fin L) (h : d i = 0) : takeOne d i = d := by
  funext j
  unfold takeOne
  by_cases hj : j = i
  · subst hj; simp [h]
  · simp [Function.update_of_ne hj]

noncomputable def aT (p : Fin L → ℝ≥0∞) (k : ℕ) (d : Fin L → ℕ) (t : ℕ) : ℝ≥0∞ :=
  ∑ w : Fin t → Fin L, if (∑ i, min (d i) (hits w i)) < k then ∏ j, p (w j) else 0

lemma dm_eq (p : Fin L → ℝ≥0∞) (k : ℕ) (d : Fin L → ℕ) :
    drawMean p k d = ∑' t, aT p k d t := rfl

lemma aT_zero (p : Fin L → ℝ≥0∞) (k : ℕ) (d : Fin L → ℕ) : aT p (k+1) d 0 = 1 := by
  simp [aT, hits]

lemma aT_succ (p : Fin L → ℝ≥0∞) (k : ℕ) (d : Fin L → ℕ) (t : ℕ) :
    aT p (k+1) d (t+1)
      = ∑ i, p i * (if d i = 0 then aT p (k+1) d t else aT p k (takeOne d i) t) := by
  unfold aT
  rw [← (Fin.consEquiv (fun _ : Fin (t+1) => Fin L)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases h : d i = 0
  · rw [if_pos h, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    show (if ∑ j, min (d j) (hits (Fin.cons i w : Fin (t+1) → Fin L) j) < k + 1
      then ∏ x, p ((Fin.cons i w : Fin (t+1) → Fin L) x) else 0) = _
    rw [cap_cons, if_pos h, takeOne_zero d i h, zero_add, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    split_ifs <;> simp
  · rw [if_neg h, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    show (if ∑ j, min (d j) (hits (Fin.cons i w : Fin (t+1) → Fin L) j) < k + 1
      then ∏ x, p ((Fin.cons i w : Fin (t+1) → Fin L) x) else 0) = _
    rw [cap_cons, if_neg h, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have e : (1 + ∑ j, min (takeOne d i j) (hits w j) < k + 1)
        ↔ (∑ j, min (takeOne d i j) (hits w j) < k) := by omega
    simp only [e]
    split_ifs <;> simp

lemma V_fix (r S : ℝ≥0∞) (hr : r ≤ 1) :
    r * ((1 - r)⁻¹ * (1 + S)) + (1 + S) = (1 - r)⁻¹ * (1 + S) := by
  by_cases h1 : r = 1
  · subst h1
    have : (1 : ℝ≥0∞) + S ≠ 0 := by simp
    rw [tsub_self, ENNReal.inv_zero, ENNReal.top_mul this]
    simp
  · have hlt : r < 1 := lt_of_le_of_ne hr h1
    have h0 : 1 - r ≠ 0 := by simpa [tsub_eq_zero_iff_le] using hlt
    have htop : 1 - r ≠ ∞ := ENNReal.sub_ne_top ENNReal.one_ne_top
    calc r * ((1 - r)⁻¹ * (1 + S)) + (1 + S)
        = r * ((1 - r)⁻¹ * (1 + S)) + (1 - r) * ((1 - r)⁻¹ * (1 + S)) := by
          rw [← mul_assoc (1 - r), ENNReal.mul_inv_cancel h0 htop, one_mul]
      _ = (r + (1 - r)) * ((1 - r)⁻¹ * (1 + S)) := by rw [add_mul]
      _ = (1 - r)⁻¹ * (1 + S) := by rw [add_tsub_cancel_of_le hr, one_mul]

lemma V_lower (D r S : ℝ≥0∞) (hr : r ≤ 1) (E : D = 1 + S + r * D) :
    (1 - r)⁻¹ * (1 + S) ≤ D := by
  by_cases hD : D = ∞
  · rw [hD]; exact le_top
  by_cases h1 : r = 1
  · exfalso
    subst h1
    rw [one_mul] at E
    have E' : D + 0 = D + (1 + S) := by rw [add_zero, add_comm]; exact E
    have h9 := (ENNReal.add_right_inj hD).mp E'
    have h8 : (1 : ℝ≥0∞) + S ≠ 0 := by simp
    exact h8 h9.symm
  · have hlt : r < 1 := lt_of_le_of_ne hr h1
    have h0 : 1 - r ≠ 0 := by simpa [tsub_eq_zero_iff_le] using hlt
    have htop : 1 - r ≠ ∞ := ENNReal.sub_ne_top ENNReal.one_ne_top
    have hrD : r * D ≠ ∞ := ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hr) hD
    have e2 : (1 - r) * D + r * D = D := by
      rw [← add_mul, tsub_add_cancel_of_le hr, one_mul]
    have e3 : 1 + S + r * D = (1 - r) * D + r * D := by rw [e2]; exact E.symm
    have e4 : 1 + S = (1 - r) * D := (ENNReal.add_left_inj hrD).mp e3
    rw [e4, ← mul_assoc, ENNReal.inv_mul_cancel h0 htop, one_mul]

lemma rej_le (p : Fin L → ℝ≥0∞) (hp : ∑ i, p i = 1) (d : Fin L → ℕ) : rejected p d ≤ 1 := by
  rw [← hp]
  unfold rejected
  refine Finset.sum_le_sum (fun i _ => ?_)
  split_ifs <;> simp

lemma split_sum (p : Fin L → ℝ≥0∞) (d : Fin L → ℕ) (X : ℝ≥0∞) (Y : Fin L → ℝ≥0∞) :
    ∑ i, p i * (if d i = 0 then X else Y i)
      = (∑ i, if d i = 0 then 0 else p i * Y i) + rejected p d * X := by
  unfold rejected
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  split_ifs <;> simp

lemma D_eq (p : Fin L → ℝ≥0∞) (hp : ∑ i, p i = 1) (k : ℕ) (d : Fin L → ℕ) :
    drawMean p (k+1) d = (1 - rejected p d)⁻¹ *
      (1 + ∑ i, if d i = 0 then 0 else p i * drawMean p k (takeOne d i)) := by
  have hr := rej_le p hp d
  set S := ∑ i, if d i = 0 then 0 else p i * drawMean p k (takeOne d i) with hS
  have H : (∑' t, aT p (k+1) d t) = 1 + S + rejected p d * ∑' t, aT p (k+1) d t := by
    have h0 : (∑' t, aT p (k+1) d t) = aT p (k+1) d 0 + ∑' t, aT p (k+1) d (t+1) :=
      tsum_eq_zero_add' ENNReal.summable
    have h1 : (∑' t, aT p (k+1) d (t+1))
        = ∑ i, p i * (if d i = 0 then (∑' t, aT p (k+1) d t) else drawMean p k (takeOne d i)) := by
      simp_rw [aT_succ]
      rw [Summable.tsum_finsetSum (fun i _ => ENNReal.summable)]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [ENNReal.tsum_mul_left]
      congr 1
      split_ifs
      · rfl
      · rfl
    conv_lhs => rw [h0, aT_zero, h1, split_sum, ← hS]
    ring
  have E : drawMean p (k+1) d = 1 + S + rejected p d * drawMean p (k+1) d := H
  apply le_antisymm
  · rw [dm_eq]
    apply ENNReal.tsum_le_of_sum_range_le
    intro T
    induction T with
    | zero => simp
    | succ T ih =>
      rw [Finset.sum_range_succ', aT_zero]
      simp_rw [aT_succ]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      have : ∀ i, (∑ t ∈ range T, (if d i = 0 then aT p (k+1) d t else aT p k (takeOne d i) t))
          ≤ if d i = 0 then (1 - rejected p d)⁻¹ * (1 + S) else drawMean p k (takeOne d i) := by
        intro i
        split_ifs
        · exact ih
        · rw [dm_eq]; exact ENNReal.sum_le_tsum _
      calc (∑ i, p i * ∑ t ∈ range T, (if d i = 0 then aT p (k+1) d t else aT p k (takeOne d i) t)) + 1
          ≤ (∑ i, p i * (if d i = 0 then (1 - rejected p d)⁻¹ * (1 + S) else drawMean p k (takeOne d i))) + 1 := by
            gcongr with i _
            exact this i
        _ = (1 - rejected p d)⁻¹ * (1 + S) := by
            rw [split_sum, ← hS]
            rw [show S + rejected p d * ((1 - rejected p d)⁻¹ * (1 + S)) + 1
              = rejected p d * ((1 - rejected p d)⁻¹ * (1 + S)) + (1 + S) by ring]
            exact V_fix _ _ hr
  · exact V_lower _ _ _ hr E

lemma dm_value (p : Fin L → ℝ≥0∞) (hp : ∑ i, p i = 1) :
    ∀ (k : ℕ) (d : Fin L → ℕ), drawMean p k d = value p k d := by
  intro k
  induction k with
  | zero => intro d; simp [drawMean, value]
  | succ k ih =>
    intro d
    rw [D_eq p hp, value]
    simp_rw [ih]

lemma cap_takeOne (p : Fin L → ℝ≥0∞) (d : Fin L → ℕ) (i : Fin L) (hpi : p i ≠ 0) (hdi : d i ≠ 0) :
    capacity p (takeOne d i) + 1 = capacity p d := by
  unfold capacity
  have hj : ∀ j ∈ univ.erase i, (if p j = 0 then 0 else takeOne d i j) = (if p j = 0 then 0 else d j) := by
    intro j hj
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    simp [takeOne, Function.update_of_ne hne]
  rw [← Finset.add_sum_erase _ _ (mem_univ i),
    ← Finset.add_sum_erase univ (fun j => if p j = 0 then 0 else d j) (mem_univ i),
    Finset.sum_congr rfl hj, if_neg hpi, if_neg hpi]
  simp only [takeOne, Function.update_self]
  omega

lemma rej_ne_one (p : Fin L → ℝ≥0∞) (hp : ∑ i, p i = 1) (d : Fin L → ℕ) :
    rejected p d ≠ 1 ↔ ∃ i, d i ≠ 0 ∧ p i ≠ 0 := by
  have e : rejected p d + ∑ i, (if d i = 0 then 0 else p i) = 1 := by
    rw [← hp]
    unfold rejected
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs <;> simp
  constructor
  · intro h
    by_contra hne
    push Not at hne
    apply h
    have h0 : ∑ i, (if d i = 0 then 0 else p i) = 0 :=
      Finset.sum_eq_zero (fun i _ => by
        split_ifs with h0
        · rfl
        · exact hne i h0)
    rw [h0, add_zero] at e
    exact e
  · rintro ⟨i, hdi, hpi⟩ h1
    rw [h1] at e
    have h0 : ∑ i, (if d i = 0 then 0 else p i) = 0 :=
      (ENNReal.add_right_inj ENNReal.one_ne_top).mp (e.trans (add_zero 1).symm)
    have h2 := (Finset.sum_eq_zero_iff.mp h0) i (mem_univ i)
    rw [if_neg hdi] at h2
    exact hpi h2

lemma fin_iff (p : Fin L → ℝ≥0∞) (hp : ∑ i, p i = 1) :
    ∀ (k : ℕ) (d : Fin L → ℕ), value p k d ≠ ∞ ↔ k ≤ capacity p d := by
  intro k
  induction k with
  | zero => intro d; simp [value]
  | succ k ih =>
    intro d
    rw [value]
    have hr := rej_le p hp d
    have hpi_top : ∀ i, p i ≠ ∞ := fun i =>
      ne_top_of_le_ne_top ENNReal.one_ne_top
        (hp ▸ Finset.single_le_sum (fun _ _ => bot_le) (mem_univ i))
    have hS : (1 + ∑ i, if d i = 0 then 0 else p i * value p k (takeOne d i)) ≠ ∞
        ↔ ∀ i, d i ≠ 0 → p i ≠ 0 → k ≤ capacity p (takeOne d i) := by
      rw [ENNReal.add_ne_top]
      simp only [ne_eq, ENNReal.one_ne_top, not_false_eq_true, true_and]
      rw [ENNReal.sum_eq_top]
      constructor
      · intro h i hdi hpi
        apply (ih _).mp
        intro htop
        apply h
        refine ⟨i, mem_univ i, ?_⟩
        rw [if_neg hdi, htop]
        exact ENNReal.mul_top hpi
      · rintro h ⟨i, _, hi⟩
        by_cases hdi : d i = 0
        · rw [if_pos hdi] at hi; exact ENNReal.zero_ne_top hi
        · rw [if_neg hdi] at hi
          by_cases hpi : p i = 0
          · rw [hpi, zero_mul] at hi; exact ENNReal.zero_ne_top hi
          · exact ENNReal.mul_ne_top (hpi_top i) ((ih _).mpr (h i hdi hpi)) hi
    have hinv : (1 - rejected p d)⁻¹ ≠ ∞ ↔ rejected p d ≠ 1 := by
      rw [ENNReal.inv_ne_top]
      constructor
      · intro h h1; apply h; rw [h1]; simp
      · intro h h0; apply h; exact le_antisymm hr (tsub_eq_zero_iff_le.mp h0)
    have hA0 : (1 - rejected p d)⁻¹ ≠ 0 :=
      ENNReal.inv_ne_zero.mpr (ENNReal.sub_ne_top ENNReal.one_ne_top)
    have hB0 : (1 + ∑ i, if d i = 0 then 0 else p i * value p k (takeOne d i)) ≠ 0 := by simp
    have hmul : (1 - rejected p d)⁻¹ * (1 + ∑ i, if d i = 0 then 0 else p i * value p k (takeOne d i)) ≠ ∞
        ↔ (1 - rejected p d)⁻¹ ≠ ∞ ∧ (1 + ∑ i, if d i = 0 then 0 else p i * value p k (takeOne d i)) ≠ ∞ := by
      constructor
      · intro h
        exact ⟨fun hA => h (by rw [hA]; exact ENNReal.top_mul hB0),
          fun hB => h (by rw [hB]; exact ENNReal.mul_top hA0)⟩
      · rintro ⟨a, b⟩; exact ENNReal.mul_ne_top a b
    rw [hmul, hinv, hS, rej_ne_one p hp d]
    constructor
    · rintro ⟨⟨i, hdi, hpi⟩, h⟩
      have h1 := h i hdi hpi
      have h2 := cap_takeOne p d i hpi hdi
      omega
    · intro h
      obtain ⟨i, hi⟩ : ∃ i, (if p i = 0 then 0 else d i) ≠ 0 := by
        by_contra hc
        push Not at hc
        have h0 : capacity p d = 0 := Finset.sum_eq_zero (fun i _ => hc i)
        omega
      have hpi : p i ≠ 0 := by
        intro h0; rw [if_pos h0] at hi; exact hi rfl
      have hdi : d i ≠ 0 := by
        rw [if_neg hpi] at hi; exact hi
      refine ⟨⟨i, hdi, hpi⟩, fun j hdj hpj => ?_⟩
      have h2 := cap_takeOne p d j hpj hdj
      omega

end F2Coupon

theorem OMA.solution : type_of% @OMA.S_mo_88382.main := by
  intro L p d N hp hmono hle hN
  refine ⟨F2Coupon.dm_value p hp N d, ?_⟩
  rw [F2Coupon.dm_value p hp N d]
  exact F2Coupon.fin_iff p hp N d
