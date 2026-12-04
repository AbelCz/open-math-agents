import OMAStatements.S_arxiv_1902_07301
import Mathlib

open scoped BigOperators

namespace OMA.S_arxiv_1902_07301

private lemma key {P : Type} [PartialOrder P] (p : P) (J : LowerSet P) :
    enter p J = leave p (row J) := by
  have hiff : Minimal (· ∉ J) p ↔ Maximal (· ∈ row J) p := by
    constructor
    · intro hp
      refine ⟨?_, ?_⟩
      · show p ∈ lowerClosure {p | Minimal (· ∉ J) p}
        exact subset_lowerClosure hp
      · intro q hq hpq
        have hq' : q ∈ lowerClosure {p | Minimal (· ∉ J) p} := hq
        rw [mem_lowerClosure] at hq'
        obtain ⟨s, hs, hqs⟩ := hq'
        have hsp : s ≤ p := hs.2 hp.1 (hpq.trans hqs)
        exact hqs.trans hsp
    · intro hp
      have hp' : p ∈ lowerClosure {p | Minimal (· ∉ J) p} := hp.1
      rw [mem_lowerClosure] at hp'
      obtain ⟨s, hs, hps⟩ := hp'
      have hsrow : s ∈ row J := by
        show s ∈ lowerClosure {p | Minimal (· ∉ J) p}
        exact subset_lowerClosure hs
      have hsp : s ≤ p := hp.2 hsrow hps
      have : p = s := le_antisymm hps hsp
      rw [this]
      exact hs
  unfold enter leave
  by_cases h : Minimal (· ∉ J) p
  · rw [if_pos h, if_pos (hiff.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]

end OMA.S_arxiv_1902_07301

open OMA.S_arxiv_1902_07301 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1902_07301.main := by
  classical
  intro P _ _ δ hCDE I k hk hper
  let orbit : ℕ → LowerSet P := fun i => (row^[i]) I
  let w : LowerSet P → ℝ := fun J => ∑ i ∈ Finset.range k, if orbit i = J then (1 : ℝ) else 0
  have regroup : ∀ f : LowerSet P → ℝ, ∑ J, w J * f J = ∑ i ∈ Finset.range k, f (orbit i) := by
    intro f
    simp only [w, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [ite_mul]
  have hsucc : ∀ i, orbit (i + 1) = row (orbit i) := fun i =>
    Function.iterate_succ_apply' row i I
  have hbal : ∀ p, (∑ J, w J * enter p J) = ∑ J, w J * leave p J := by
    intro p
    rw [regroup, regroup]
    have h1 : ∑ i ∈ Finset.range k, enter p (orbit i) =
        ∑ i ∈ Finset.range k, leave p (orbit (i + 1)) :=
      Finset.sum_congr rfl fun i _ => by rw [hsucc, key]
    rw [h1]
    have h2 := Finset.sum_range_succ' (fun i => leave p (orbit i)) k
    have h3 := Finset.sum_range_succ (fun i => leave p (orbit i)) k
    have h4 : orbit k = orbit 0 := hper
    rw [h4] at h3
    linarith
  have hw : ∀ J, 0 ≤ w J := fun J =>
    Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
  have h := hCDE w hw hbal
  rw [regroup] at h
  have hsum : ∑ J, w J = k := by
    have := regroup (fun _ => (1 : ℝ))
    simpa using this
  rw [hsum] at h
  rw [h, mul_comm]
