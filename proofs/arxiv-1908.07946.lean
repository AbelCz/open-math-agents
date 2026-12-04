import OMAStatements.S_arxiv_1908_07946
import Mathlib

-- Credit: @AbelCz

open OMA.S_arxiv_1908_07946

section l1aux
variable {X : Type*}

lemma l1_eq (x : X →₀ ℚ) (s : Finset X) (hs : x.support ⊆ s) : l1 x = ∑ i ∈ s, |x i| := by
  unfold l1
  exact Finsupp.sum_of_support_subset x hs _ (fun i _ => by simp)

lemma l1_nonneg (x : X →₀ ℚ) : 0 ≤ l1 x := by
  rw [l1_eq x x.support subset_rfl]
  exact Finset.sum_nonneg fun i _ => abs_nonneg _

lemma l1_zero : l1 (0 : X →₀ ℚ) = 0 := by simp [l1]

lemma l1_add [DecidableEq X] (a b : X →₀ ℚ) : l1 (a + b) ≤ l1 a + l1 b := by
  have hs : (a + b).support ⊆ a.support ∪ b.support := Finsupp.support_add
  rw [l1_eq (a + b) _ hs, l1_eq a (a.support ∪ b.support) Finset.subset_union_left,
    l1_eq b (a.support ∪ b.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by simpa using abs_add_le (a i) (b i)

lemma l1_smul (q : ℚ) (a : X →₀ ℚ) : l1 (q • a) = |q| * l1 a := by
  classical
  have hs : (q • a).support ⊆ a.support := Finsupp.support_smul
  rw [l1_eq (q • a) _ hs, l1_eq a a.support subset_rfl, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp [abs_mul]

lemma l1_equiv {Y : Type*} (σ : X ≃ Y) (a : X →₀ ℚ) : l1 (a.equivMapDomain σ) = l1 a := by
  unfold l1
  rw [Finsupp.equivMapDomain_eq_mapDomain, Finsupp.sum_mapDomain_index_inj σ.injective]

lemma l1_sum [DecidableEq X] {ι : Type*} (s : Finset ι) (f : ι → X →₀ ℚ) :
    l1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l1_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (l1_add _ _).trans (by linarith)

end l1aux

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_07946.main := by
  intro G X Y _ _ _ R S hR hS φ hφ
  classical
  set B : X → ℚ := fun x => l1 (φ (Finsupp.single x 1)) with hB
  have hBinv : ∀ (g : G) (r : X), B (g • r) = B r := by
    intro g r
    simp only [hB]
    have : (Finsupp.single (g • r) (1 : ℚ)) = (Finsupp.single r (1 : ℚ)).equivMapDomain (MulAction.toPerm g) := by
      rw [Finsupp.equivMapDomain_single]; rfl
    rw [this, hφ, l1_equiv]
  set C : ℚ := 1 + ∑ r ∈ R, B r with hC
  have hBnn : ∀ x, 0 ≤ B x := fun x => l1_nonneg _
  have hsum_nn : 0 ≤ ∑ r ∈ R, B r := Finset.sum_nonneg fun r _ => hBnn r
  have hBC : ∀ x, B x ≤ C := by
    intro x
    obtain ⟨r, hr, g, rfl⟩ := hR x
    rw [hBinv]
    have : B r ≤ ∑ r ∈ R, B r := Finset.single_le_sum (fun r _ => hBnn r) hr
    linarith
  refine ⟨C, by linarith, fun x => ?_⟩
  have hx : x = ∑ i ∈ x.support, Finsupp.single i (x i) := by
    conv_lhs => rw [← Finsupp.sum_single x]
    rfl
  have h1 : φ x = ∑ i ∈ x.support, (x i) • φ (Finsupp.single i 1) := by
    conv_lhs => rw [hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_smul, Finsupp.smul_single_one]
  rw [h1]
  refine (l1_sum _ _).trans ?_
  rw [l1_eq x x.support subset_rfl, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [l1_smul]
  have := hBC i
  have h2 : l1 (φ (Finsupp.single i 1)) ≤ C := this
  nlinarith [abs_nonneg (x i)]
