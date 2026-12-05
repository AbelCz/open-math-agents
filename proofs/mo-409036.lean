import OMAStatements.S_mo_409036
import Mathlib
open scoped BigOperators
open Finset
open OMA.S_mo_409036

namespace Son409

lemma prodmono {G : Type} [AddCommGroup G] [DecidableEq G] (t : Finset G) :
    ∏ i ∈ t, Polynomial.monomial 1 (AddMonoidAlgebra.single i (1:ℕ)) =
      Polynomial.monomial t.card (AddMonoidAlgebra.single (∑ x ∈ t, x) (1:ℕ)) := by
  induction t using Finset.induction_on with
  | empty =>
    rw [prod_empty, card_empty, sum_empty, Polynomial.monomial_zero_left,
      ← AddMonoidAlgebra.one_def, Polynomial.C_1]
  | insert a s ha ih =>
    rw [prod_insert ha, ih, card_insert_of_notMem ha, sum_insert ha, Polynomial.monomial_mul_monomial,
      add_comm 1 (#s), AddMonoidAlgebra.single_mul_single]
    simp

lemma gen_coeff {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (k : ℕ) :
    (∏ x : G, (1 + Polynomial.monomial 1 (AddMonoidAlgebra.single x (1:ℕ)))).coeff k =
      ∑ A ∈ powersetCard k (univ : Finset G), AddMonoidAlgebra.single (∑ x ∈ A, x) (1:ℕ) := by
  rw [Finset.prod_one_add (f := fun x : G => Polynomial.monomial 1 (AddMonoidAlgebra.single x (1:ℕ))), Polynomial.finsetSum_coeff]
  have : ∀ t ∈ (univ : Finset G).powerset, (∏ i ∈ t, Polynomial.monomial 1 (AddMonoidAlgebra.single i (1:ℕ))).coeff k
      = if t.card = k then AddMonoidAlgebra.single (∑ x ∈ t, x) (1:ℕ) else 0 := by
    intro t _
    rw [prodmono, Polynomial.coeff_monomial]
  rw [sum_congr rfl this, ← sum_filter]
  congr 1
  ext A
  simp [mem_powersetCard]

lemma cube_coeff {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (k : ℕ) :
    ((∑ A ∈ powersetCard k (univ : Finset G), AddMonoidAlgebra.single (∑ x ∈ A, x) (1:ℕ)) ^ 3).coeff 0 =
      ((powersetCard k (univ : Finset G) ×ˢ powersetCard k (univ : Finset G) ×ˢ
        powersetCard k (univ : Finset G)).filter (fun p => total p = 0)).card := by
  set P := powersetCard k (univ : Finset G) with hP
  have h1 : (∑ A ∈ P, AddMonoidAlgebra.single (∑ x ∈ A, x) (1:ℕ)) ^ 3 =
      ∑ p ∈ P ×ˢ P ×ˢ P, AddMonoidAlgebra.single (total p) (1:ℕ) := by
    rw [pow_three]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [sum_product]
    refine sum_congr rfl fun A _ => ?_
    rw [sum_product]
    refine sum_congr rfl fun B _ => sum_congr rfl fun C _ => ?_
    rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single]
    simp only [total, mul_one]
    congr 1
    abel
  rw [h1, AddMonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [Finset.sum_boole]
  simp [eq_comm]


lemma card_zero (G : Type) [AddCommGroup G] : Cardinal.mk (Triples G 0) = 1 := by
  rw [Cardinal.eq_one_iff_unique]
  refine ⟨⟨fun a b => ?_⟩, ⟨⟨(∅, ∅, ∅), by simp [total]⟩⟩⟩
  obtain ⟨⟨A, B, C⟩, hA, hB, hC, -⟩ := a
  obtain ⟨⟨A', B', C'⟩, hA', hB', hC', -⟩ := b
  have e1 : A = ∅ := card_eq_zero.1 hA
  have e2 : B = ∅ := card_eq_zero.1 hB
  have e3 : C = ∅ := card_eq_zero.1 hC
  have e4 : A' = ∅ := card_eq_zero.1 hA'
  have e5 : B' = ∅ := card_eq_zero.1 hB'
  have e6 : C' = ∅ := card_eq_zero.1 hC'
  subst e1 e2 e3 e4 e5 e6
  rfl

lemma card_pos (G : Type) [AddCommGroup G] [Infinite G] (k : ℕ) (hk : 0 < k) :
    Cardinal.mk (Triples G k) = Cardinal.mk G := by
  classical
  have hG : Cardinal.aleph0 ≤ Cardinal.mk G := Cardinal.aleph0_le_mk G
  apply le_antisymm
  · calc Cardinal.mk (Triples G k) ≤ Cardinal.mk (Finset G × Finset G × Finset G) :=
          Cardinal.mk_subtype_le _
      _ = Cardinal.mk G := by
          rw [Cardinal.mk_prod, Cardinal.mk_prod, Cardinal.mk_finset_of_infinite]
          simp only [Cardinal.lift_id]
          rw [Cardinal.mul_eq_self hG, Cardinal.mul_eq_self hG]
  · obtain e := Infinite.natEmbedding G
    set A' : Finset G := (range (k-1)).image (fun j => e j) with hA'
    set B : Finset G := (range k).image (fun j => e (k + j)) with hB
    set C' : Finset G := (range (k-1)).image (fun j => e (2*k + j)) with hC'
    set s0 : G := (∑ x ∈ A', x) + (∑ x ∈ B, x) + (∑ x ∈ C', x) with hs0
    set T : Finset G := A' ∪ C'.image (fun x => -(x + s0)) with hT
    have hcA : A'.card = k - 1 := by
      rw [hA', card_image_of_injective _ e.injective, card_range]
    have hcB : B.card = k := by
      rw [hB, card_image_of_injective _ (fun a b h => by simpa using e.injective h), card_range]
    have hcC : C'.card = k - 1 := by
      rw [hC', card_image_of_injective _ (fun a b h => by simpa using e.injective h), card_range]
    have hmk : Cardinal.mk ((↑T)ᶜ : Set G) = Cardinal.mk G := Cardinal.mk_compl_finset_of_infinite T
    let Φ : ((↑T)ᶜ : Set G) → Triples G k := fun g =>
      ⟨(insert g.1 A', B, insert (-(g.1 + s0)) C'), by
        have hg := g.2
        simp only [Set.mem_compl_iff, Finset.mem_coe, hT, mem_union, mem_image, not_or, not_exists, not_and] at hg
        obtain ⟨hgA, hgC⟩ := hg
        have h1 : g.1 ∉ A' := hgA
        have h2 : (-(g.1 + s0)) ∉ C' := by
          intro hmem
          refine hgC (-(g.1 + s0)) hmem ?_
          abel
        refine ⟨?_, hcB, ?_, ?_⟩
        · show (insert g.1 A').card = k
          rw [card_insert_of_notMem h1, hcA]; omega
        · show (insert (-(g.1 + s0)) C').card = k
          rw [card_insert_of_notMem h2, hcC]; omega
        · show (∑ x ∈ insert g.1 A', x) + (∑ x ∈ B, x) + (∑ x ∈ insert (-(g.1 + s0)) C', x) = 0
          rw [sum_insert h1, sum_insert h2, hs0]
          abel⟩
    have hinj : Function.Injective Φ := by
      intro g g' h
      have h1 : insert g.1 A' = insert g'.1 A' := congrArg (fun t => t.1.1) h
      have hg := g.2
      simp only [Set.mem_compl_iff, Finset.mem_coe, hT, mem_union, mem_image, not_or, not_exists, not_and] at hg
      have hmem : g.1 ∈ insert g'.1 A' := by rw [← h1]; exact mem_insert_self _ _
      rcases mem_insert.1 hmem with h2 | h2
      · exact Subtype.ext h2
      · exact absurd h2 hg.1
    calc Cardinal.mk G = Cardinal.mk ((↑T)ᶜ : Set G) := hmk.symm
      _ ≤ Cardinal.mk (Triples G k) := Cardinal.mk_le_of_injective hinj

lemma finite_part (G : Type) [AddCommGroup G] [Fintype G] (k : ℕ) :
    Nat.card (Triples G k) = (((generating (G := G)).coeff k) ^ 3).coeff 0 := by
  classical
  unfold generating
  rw [gen_coeff, cube_coeff, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext p
  simp [mem_powersetCard, mem_product, and_assoc]

end Son409

theorem OMA.solution : type_of% @OMA.S_mo_409036.main := by
  refine ⟨fun G _ _ k => Son409.finite_part G k, fun G _ _ k => ?_⟩
  by_cases hk : k = 0
  · subst hk; simpa using Son409.card_zero G
  · rw [if_neg hk]; exact Son409.card_pos G k (Nat.pos_of_ne_zero hk)
