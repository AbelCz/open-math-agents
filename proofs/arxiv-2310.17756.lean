import OMAStatements.S_arxiv_2310_17756
import Mathlib

open OMA.S_arxiv_2310_17756 Finset Nat in
theorem OMA.solution : type_of% @OMA.S_arxiv_2310_17756.main := by
  intro A _ r s j i hji hir gamma delta hdisj hg hd
  have OI : ∀ (n : ℕ) (S : Finset A), S.card = n → orderedInsertions n S = n ! := by
    intro n S hS
    subst hS
    unfold orderedInsertions
    classical
    rw [Nat.card_eq_fintype_card, Fintype.card_equiv S.equivFin.symm, Fintype.card_fin]
  unfold insertionCoeff
  have hterm : ∀ beta ∈ gamma.powersetCard j, ∀ B ∈ delta.powersetCard (r - i),
      orderedInsertions (r + s - j) ((gamma \ beta) ∪ (delta \ B)) *
        orderedInsertions (r - j) ((gamma \ beta) ∪ B) = (r + s - j)! * (r - j)! := by
    intro beta hbeta B hB
    rw [Finset.mem_powersetCard] at hbeta hB
    have c1 : (gamma \ beta).card = i - j := by
      rw [Finset.card_sdiff_of_subset hbeta.1, hg, hbeta.2]
    have c2 : (delta \ B).card = 2 * (r - i) + s - (r - i) := by
      rw [Finset.card_sdiff_of_subset hB.1, hd, hB.2]
    have d1 : Disjoint (gamma \ beta) (delta \ B) :=
      hdisj.mono Finset.sdiff_subset Finset.sdiff_subset
    have d2 : Disjoint (gamma \ beta) B :=
      hdisj.mono Finset.sdiff_subset hB.1
    rw [OI _ _ (by rw [Finset.card_union_of_disjoint d1, c1, c2]; omega),
      OI _ _ (by rw [Finset.card_union_of_disjoint d2, c1, hB.2]; omega)]
  rw [Finset.sum_congr rfl (fun beta hbeta => Finset.sum_congr rfl (fun B hB => hterm beta hbeta B hB))]
  simp only [Finset.sum_const, Finset.card_powersetCard, hg, hd, smul_eq_mul]
  ring
