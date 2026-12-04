import OMAStatements.S_arxiv_2503_18827
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_18827.main := by
  intro p _ K L ι _ _ _ _ _ _ _ _ _ a α hα
  have key : ∀ c : ι → ZMod p, ((∑ i, c i • α i) ∈ Set.range (algebraMap K L)) ↔
      ((∑ i, c i • a i) ∈ Set.range (fun x : K => x ^ p - x)) := by
    intro c
    have hmap : ∀ (z : ZMod p) (k : K), algebraMap K L (z • k) = z • algebraMap K L k := by
      intro z k
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_assoc]
    have h℘ : (∑ i, c i • α i) ^ p - (∑ i, c i • α i) = algebraMap K L (∑ i, c i • a i) := by
      rw [sum_pow_char, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_pow, ZMod.pow_card, ← smul_sub, hα, hmap]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨y, ?_⟩
      apply (algebraMap K L).injective
      rw [← h℘, ← hy]
      simp
    · rintro ⟨y, hy⟩
      have hy' : y ^ p - y = ∑ i, c i • a i := hy
      set β := ∑ i, c i • α i with hβ
      have hz : (β - algebraMap K L y) ^ p = β - algebraMap K L y := by
        rw [sub_pow_char]
        have h1 : algebraMap K L (y ^ p - y) = β ^ p - β := by rw [hy', h℘]
        rw [map_sub, map_pow] at h1
        linear_combination -h1
      have hmem : β - algebraMap K L y ∈ (⊥ : Subfield L) :=
        (Subfield.mem_bot_iff_pow_eq_self L p).mpr hz
      have hmem2 : β - algebraMap K L y ∈ (algebraMap K L).fieldRange :=
        (bot_le : (⊥ : Subfield L) ≤ (algebraMap K L).fieldRange) hmem
      obtain ⟨w, hw⟩ := hmem2
      refine ⟨w + y, ?_⟩
      rw [map_add, hw]
      ring
  constructor
  · intro h c hc
    exact h c ((key c).mpr hc)
  · intro h c hc
    exact h c ((key c).mp hc)
