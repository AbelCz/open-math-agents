import OMAStatements.S_mo_98876
import Mathlib

open OMA.S_mo_98876

noncomputable def histF {t : ℕ} (x : Fin t → ℕ) : ℕ → ℚ :=
  fun r => ∑ l, if x l = r then (1 : ℚ) else 0

lemma histF_update {t : ℕ} (x : Fin t → ℕ) (i : Fin t) (hi : 0 < x i) :
    histF (Function.update x i (x i - 1)) = move (histF x) (x i) := by
  funext j
  unfold histF move
  have h1 : (fun l => if Function.update x i (x i - 1) l = j then (1 : ℚ) else 0)
      = Function.update (fun l => if x l = j then (1 : ℚ) else 0) i
          (if x i - 1 = j then 1 else 0) := by
    funext l
    by_cases hl : l = i
    · subst hl; simp
    · simp [Function.update_of_ne hl]
  rw [h1, Finset.sum_update_of_mem (Finset.mem_univ i)]
  have h2 := Finset.add_sum_erase Finset.univ (fun l => if x l = j then (1 : ℚ) else 0)
    (Finset.mem_univ i)
  have h3 : (Finset.univ \ {i}) = Finset.univ.erase i := by
    ext l; simp
  rw [h3]
  linarith

lemma active_card {t : ℕ} (x : Fin t → ℕ) : ((active x).card : ℚ) = (t : ℚ) - histF x 0 := by
  unfold histF active
  rw [Finset.sum_boole]
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin t)))
    (fun i => 0 < x i)
  simp only [Finset.card_univ, Fintype.card_fin] at this
  have h2 : (Finset.univ.filter fun i => ¬ 0 < x i) = Finset.univ.filter fun i => x i = 0 := by
    ext i; simp
  rw [h2] at this
  have : ((Finset.univ.filter fun i => 0 < x i).card : ℚ)
      + ((Finset.univ.filter fun i => x i = 0).card : ℚ) = t := by exact_mod_cast this
  linarith

lemma histF_eq_card {t : ℕ} (x : Fin t → ℕ) (r : ℕ) :
    histF x r = ((Finset.univ.filter fun i => x i = r).card : ℚ) := by
  unfold histF; rw [Finset.sum_boole]

lemma gen (t s : ℕ) (payoff : ℚ → ℚ) : ∀ (k : ℕ) (x : Fin t → ℕ), (∀ i, x i ≤ s) →
    labeled payoff k x = bySize t s payoff k (histF x) := by
  intro k
  induction k with
  | zero =>
    intro x hx
    simp only [labeled, bySize]
    rw [active_card]
  | succ k ih =>
    intro x hx
    simp only [labeled, bySize]
    rw [active_card]
    congr 1
    have hterm : ∀ i ∈ active x, labeled payoff k (Function.update x i (x i - 1))
        = bySize t s payoff k (move (histF x) (x i)) := by
      intro i hi
      have hi' : 0 < x i := by simpa [active] using hi
      rw [ih _ ?_, histF_update x i hi']
      intro l
      by_cases hl : l = i
      · subst hl; have := hx l; simp; omega
      · rw [Function.update_of_ne hl]; exact hx l
    rw [Finset.sum_congr rfl hterm]
    have hmaps : ∀ i ∈ active x, x i ∈ Finset.Icc 1 s := by
      intro i hi
      have hi' : 0 < x i := by simpa [active] using hi
      exact Finset.mem_Icc.2 ⟨hi', hx i⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl (fun r hr => ?_)
    have hr1 : 1 ≤ r := (Finset.mem_Icc.1 hr).1
    have : ∀ i ∈ (active x).filter (fun i => x i = r),
        bySize t s payoff k (move (histF x) (x i)) = bySize t s payoff k (move (histF x) r) := by
      intro i hi
      rw [(Finset.mem_filter.1 hi).2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, histF_eq_card]
    congr 2
    congr 1
    ext i
    simp only [active, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨by omega, h⟩

theorem OMA.solution : type_of% @OMA.S_mo_98876.main := by
  intro t s k _ payoff
  have := gen t s payoff k (fun _ : Fin t => s) (fun _ => le_rfl)
  rw [this]
  congr 1
  funext r
  unfold histF
  by_cases h : s = r <;> simp [h]
