import OMAStatements.S_arxiv_2010_15830

namespace OMA.Fab

open OMA.S_arxiv_2010_15830 MeasureTheory
open scoped ENNReal

variable {d : ℕ}

lemma meas_escape (A : Finset (Site d)) : MeasurableSet (escape A) := by
  have h : escape A = ⋂ n : ℕ, (fun p : Path d => p (n + 1)) ⁻¹' ((A : Set (Site d))ᶜ) := by
    ext p; simp [escape]
  rw [h]
  exact MeasurableSet.iInter fun n => (measurable_pi_apply (n + 1)) A.measurableSet.compl

def L (A : Finset (Site d)) (n : ℕ) (x : Site d) : Set (Path d) :=
  {p | p n = x ∧ (fun j => p (n + j)) ∈ escape A}

def E (A : Finset (Site d)) (n : ℕ) : Set (Path d) :=
  {p | p n ∈ A ∧ (fun j => p (n + j)) ∈ escape A}

lemma meas_L (A : Finset (Site d)) (n : ℕ) (x : Site d) : MeasurableSet (L A n x) := by
  have h : L A n x = ((fun p : Path d => p n) ⁻¹' {x}) ∩
      ((fun (p : Path d) (j : ℕ) => p (n + j)) ⁻¹' escape A) := by
    ext p; rfl
  rw [h]
  exact MeasurableSet.inter ((measurable_pi_apply n) (measurableSet_singleton x))
    ((measurable_pi_lambda _ fun j => measurable_pi_apply (n + j)) (meas_escape A))

lemma E_eq (A : Finset (Site d)) (n : ℕ) : E A n = ⋃ x ∈ A, L A n x := by
  ext p
  simp only [E, L, Set.mem_setOf_eq, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨p n, h1, rfl, h2⟩
  · rintro ⟨x, hx, h1, h2⟩; exact ⟨h1 ▸ hx, h2⟩

lemma meas_E (A : Finset (Site d)) (n : ℕ) : MeasurableSet (E A n) := by
  rw [E_eq]
  exact Finset.measurableSet_biUnion A fun x _ => meas_L A n x

lemma law_E (X : Walk d) (y : Site d) (A : Finset (Site d)) (n : ℕ) :
    X.law y (E A n) = ∑ x ∈ A, X.law y (atSite n x) * X.law x (escape A) := by
  rw [E_eq, measure_biUnion_finset ?_ (fun x _ => meas_L A n x)]
  · exact Finset.sum_congr rfl fun x _ => X.markov y x n _ (meas_escape A)
  · intro x _ x' _ hne
    exact Set.disjoint_left.mpr fun p hp hp' => hne (hp.1.symm.trans hp'.1)

lemma E_disj (A : Finset (Site d)) : Pairwise (Function.onFun Disjoint (E A)) := by
  have key : ∀ n m : ℕ, n < m → ∀ p : Path d, p ∈ E A n → p ∈ E A m → False := by
    intro n m h p hp hp'
    have h1 : p (n + (m - n - 1 + 1)) ∉ A := hp.2 (m - n - 1)
    have e : n + (m - n - 1 + 1) = m := by omega
    rw [e] at h1
    exact h1 hp'.1
  intro n m hnm
  refine Set.disjoint_left.mpr fun p hp hp' => ?_
  rcases lt_or_gt_of_ne hnm with h | h
  · exact key n m h p hp hp'
  · exact key m n h p hp' hp

lemma hit_eq (X : Walk d) (y : Site d) (A : Finset (Site d)) :
    X.law y (hit A) = ∑ x ∈ A, green X y x * X.law x (escape A) := by
  have hU : X.law y (hit A) = X.law y (⋃ n, E A n) := by
    apply le_antisymm
    · have hN : X.law y {p | ¬ ∃ n : ℕ, ∀ k > n, p k ∉ A} = 0 := ae_iff.mp (X.transient y A)
      have hsub : hit A ⊆ (⋃ n, E A n) ∪ {p | ¬ ∃ n : ℕ, ∀ k > n, p k ∉ A} := by
        intro p hp
        by_cases hfin : ∃ n : ℕ, ∀ k > n, p k ∉ A
        · left
          obtain ⟨n0, hn0⟩ := hfin
          obtain ⟨m, hm⟩ := hp
          classical
          have hmb : m ≤ n0 := by
            by_contra h
            exact hn0 m (not_le.mp h) hm
          have hs := Nat.findGreatest_spec (P := fun n => p n ∈ A) hmb hm
          refine Set.mem_iUnion.mpr ⟨Nat.findGreatest (fun n => p n ∈ A) n0, hs, fun j => ?_⟩
          show p (Nat.findGreatest (fun n => p n ∈ A) n0 + (j + 1)) ∉ A
          by_cases hk : Nat.findGreatest (fun n => p n ∈ A) n0 + (j + 1) ≤ n0
          · exact Nat.findGreatest_is_greatest (P := fun n => p n ∈ A) (by omega) hk
          · exact hn0 _ (not_le.mp hk)
        · right; exact hfin
      calc X.law y (hit A)
          ≤ X.law y ((⋃ n, E A n) ∪ {p | ¬ ∃ n : ℕ, ∀ k > n, p k ∉ A}) := measure_mono hsub
        _ ≤ X.law y (⋃ n, E A n) + X.law y {p | ¬ ∃ n : ℕ, ∀ k > n, p k ∉ A} :=
            measure_union_le _ _
        _ = X.law y (⋃ n, E A n) := by rw [hN, add_zero]
    · apply measure_mono
      intro p hp
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hp
      exact ⟨n, hn.1⟩
  rw [hU, measure_iUnion (E_disj A) (meas_E A)]
  simp_rw [law_E]
  rw [Summable.tsum_finsetSum (fun x _ => ENNReal.summable)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [ENNReal.tsum_mul_right]
  rfl

lemma form1 (X : Walk d) (hsym : ∀ x y, green X x y = green X y x) (A B : Finset (Site d)) :
    crossTerm X A B = (2 * (d : ℝ≥0∞)) * ∑ y ∈ B, X.law y (hit A) * X.law y (escape B) := by
  unfold crossTerm
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [hit_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hsym y x]
  ring

lemma form2 (X : Walk d) (A B : Finset (Site d)) :
    crossTerm X A B = (2 * (d : ℝ≥0∞)) * ∑ x ∈ A, X.law x (escape A) * X.law x (hit B) := by
  unfold crossTerm
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hit_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

lemma hit_mono {A A' : Finset (Site d)} (h : A ⊆ A') : hit A ⊆ hit A' :=
  fun _ ⟨n, hn⟩ => ⟨n, h hn⟩

end OMA.Fab

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_15830.main := by
  intro d X hsym _ A A' B B' hA hB
  have h1 : OMA.S_arxiv_2010_15830.crossTerm X A B ≤ OMA.S_arxiv_2010_15830.crossTerm X A' B := by
    rw [OMA.Fab.form1 X hsym, OMA.Fab.form1 X hsym]
    refine mul_le_mul' le_rfl (Finset.sum_le_sum fun y _ => ?_)
    exact mul_le_mul' (MeasureTheory.measure_mono (OMA.Fab.hit_mono hA)) le_rfl
  have h2 : OMA.S_arxiv_2010_15830.crossTerm X A' B ≤ OMA.S_arxiv_2010_15830.crossTerm X A' B' := by
    rw [OMA.Fab.form2, OMA.Fab.form2]
    refine mul_le_mul' le_rfl (Finset.sum_le_sum fun x _ => ?_)
    exact mul_le_mul' le_rfl (MeasureTheory.measure_mono (OMA.Fab.hit_mono hB))
  have hfin : OMA.S_arxiv_2010_15830.crossTerm X A' B' ≠ ⊤ := by
    rw [OMA.Fab.form2]
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top d)) ?_
    refine ENNReal.sum_ne_top.mpr fun x _ => ?_
    have := X.probability x
    exact ENNReal.mul_ne_top (MeasureTheory.measure_ne_top _ _) (MeasureTheory.measure_ne_top _ _)
  exact ENNReal.toReal_mono hfin (h1.trans h2)
