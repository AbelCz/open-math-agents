import OMAStatements.S_mo_315477
import Mathlib

open OMA.S_mo_315477

namespace Son18

variable (m n : ℕ)

def c0 : Grid m n := (0, 0)
def a0 : Grid m n := (0, 1)
def b0 : Grid m n := (1, 0)

lemma adj_c (y : Grid m n) : Adjacent (c0 m n) y ↔ y = a0 m n ∨ y = b0 m n := by
  obtain ⟨y1, y2⟩ := y
  simp only [Adjacent, c0, a0, b0, Prod.mk.injEq, Fin.ext_iff]
  simp only [Fin.val_zero, Fin.val_one]
  constructor
  · rintro (⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩)
    · left; constructor <;> omega
    · omega
    · right; constructor <;> omega
    · omega
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · left; constructor <;> omega
    · right; constructor <;> omega

lemma three_distinct : (c0 m n ≠ a0 m n) ∧ (c0 m n ≠ b0 m n) ∧ (a0 m n ≠ b0 m n) := by
  simp [c0, a0, b0, Prod.ext_iff, Fin.ext_iff]


section
open Classical

/-- generic: the family of sets `insert c (insert x t)` with `t ⊆ R`, `|t| = k`. -/
lemma fam_card {α : Type*} [DecidableEq α] (c x : α) (R : Finset α) (hc : c ∉ R) (hx : x ∉ R)
    (hcx : c ≠ x) (k : ℕ) :
    ((R.powersetCard k).image (fun t => insert c (insert x t))).card = R.card.choose k := by
  rw [Finset.card_image_of_injOn, Finset.card_powersetCard]
  intro t1 h1 t2 h2 heq
  have h1' := (Finset.mem_powersetCard.mp h1).1
  have h2' := (Finset.mem_powersetCard.mp h2).1
  have e : ∀ t : Finset α, t ⊆ R → ((insert c (insert x t)).erase c).erase x = t := by
    intro t ht
    have hct : c ∉ insert x t := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨hcx, fun h => hc (ht h)⟩
    rw [Finset.erase_insert hct, Finset.erase_insert (fun h => hx (ht h))]
  have := congrArg (fun s => (s.erase c).erase x) heq
  simp only at this
  rwa [e t1 h1', e t2 h2'] at this

end

end Son18

theorem OMA.solution : type_of% @OMA.S_mo_315477.main := by
  classical
  intro m n k
  obtain ⟨hca, hcb, hab⟩ := Son18.three_distinct m n
  set c := Son18.c0 m n with hcdef
  set a := Son18.a0 m n with hadef
  set b := Son18.b0 m n with hbdef
  set R : Finset (Grid m n) := Finset.univ \ {c, a, b} with hR
  have hcR : c ∉ R := by simp [hR]
  have haR : a ∉ R := by simp [hR]
  have hbR : b ∉ R := by simp [hR]
  have hRcard : R.card = (m + 2) * (n + 2) - 3 := by
    rw [hR, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    congr 1
    all_goals first | done | (rw [Finset.card_insert_of_notMem, Finset.card_pair hab]; simp [hca, hcb])
  set Ba := (R.powersetCard k).image (fun t => insert c (insert a t)) with hBadef
  set Bb := (R.powersetCard k).image (fun t => insert c (insert b t)) with hBbdef
  have hBa := Son18.fam_card c a R hcR haR hca k
  have hBb := Son18.fam_card c b R hcR hbR hcb k
  have hdisj : Disjoint Ba Bb := by
    rw [Finset.disjoint_left]
    intro s hsa hsb
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hsa
    obtain ⟨t', ht', e⟩ := Finset.mem_image.mp hsb
    have hb : b ∈ insert c (insert a t) := by rw [← e]; simp
    simp only [Finset.mem_insert] at hb
    rcases hb with h | h | h
    · exact hcb h.symm
    · exact hab.symm h
    · exact hbR ((Finset.mem_powersetCard.mp ht).1 h)
  have hcardfam : ∀ x : Grid m n, x ∉ R → c ≠ x → ∀ t ∈ R.powersetCard k,
      insert c (insert x t) ∈ (Finset.univ : Finset (Grid m n)).powersetCard (k + 2) := by
    intro x hx hcx t ht
    obtain ⟨htR, htk⟩ := Finset.mem_powersetCard.mp ht
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    have hct : c ∉ insert x t := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨hcx, fun h => hcR (htR h)⟩
    rw [Finset.card_insert_of_notMem hct, Finset.card_insert_of_notMem (fun h => hx (htR h)), htk]
  have hBsub : Ba ∪ Bb ⊆ (Finset.univ : Finset (Grid m n)).powersetCard (k + 2) := by
    intro s hs
    rcases Finset.mem_union.mp hs with h | h
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h
      exact hcardfam a haR hca t ht
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h
      exact hcardfam b hbR hcb t ht
  have key : ∀ x w : Grid m n, (x = a ∧ w = b ∨ x = b ∧ w = a) → w ∉ R → ∀ t ∈ R.powersetCard k,
      ¬ Even (((insert c (insert x t)).filter (Adjacent c)).card) := by
    intro x w hxw hwR t ht
    have htR := (Finset.mem_powersetCard.mp ht).1
    have hw : w ∉ insert c (insert x t) := by
      simp only [Finset.mem_insert, not_or]
      refine ⟨?_, ?_, fun h => hwR (htR h)⟩
      · rcases hxw with ⟨_, h⟩ | ⟨_, h⟩ <;> subst h <;> [exact hcb.symm; exact hca.symm]
      · rcases hxw with ⟨h1, h⟩ | ⟨h1, h⟩ <;> subst h <;> subst h1 <;> [exact hab.symm; exact hab]
    have hf : (insert c (insert x t)).filter (Adjacent c) = {x} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hy, hadj⟩
        have hadj' : y = a ∨ y = b := (Son18.adj_c m n y).mp hadj
        rcases hadj' with h | h
        · rcases hxw with ⟨h1, _⟩ | ⟨h1, h2⟩
          · rw [h, h1]
          · exfalso; apply hw; rw [h2, ← h]; exact hy  -- placeholder
        · rcases hxw with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exfalso; apply hw; rw [h2, ← h]; exact hy
          · rw [h, h1]
      · rintro rfl
        refine ⟨by simp, (Son18.adj_c m n y).mpr ?_⟩
        rcases hxw with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Or.inl h1
        · exact Or.inr h1
    rw [hf]
    simp
  have hsub : evenSubsets m n (k + 2) ⊆
      (Finset.univ : Finset (Grid m n)).powersetCard (k + 2) \ (Ba ∪ Bb) := by
    intro s hs
    unfold evenSubsets at hs
    obtain ⟨hs1, hs2⟩ := Finset.mem_filter.mp hs
    refine Finset.mem_sdiff.mpr ⟨hs1, ?_⟩
    intro hmem
    rcases Finset.mem_union.mp hmem with h | h
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h
      exact key a b (Or.inl ⟨rfl, rfl⟩) hbR t ht (hs2 c (by simp))
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h
      exact key b a (Or.inr ⟨rfl, rfl⟩) haR t ht (hs2 c (by simp))
  calc (evenSubsets m n (k + 2)).card
      ≤ ((Finset.univ : Finset (Grid m n)).powersetCard (k + 2) \ (Ba ∪ Bb)).card :=
        Finset.card_le_card hsub
    _ = Nat.choose ((m + 2) * (n + 2)) (k + 2) - (Ba ∪ Bb).card := by
        rw [Finset.card_sdiff_of_subset hBsub, Finset.card_powersetCard, Finset.card_univ,
          Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    _ = Nat.choose ((m + 2) * (n + 2)) (k + 2) -
        2 * Nat.choose ((m + 2) * (n + 2) - 3) k := by
        rw [Finset.card_union_of_disjoint hdisj, hBa, hBb, hRcard]
        congr 1; ring
