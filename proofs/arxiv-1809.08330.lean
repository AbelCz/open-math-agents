import OMAStatements.S_arxiv_1809_08330
import Mathlib
-- Credit: @AbelCz
open OMA.S_arxiv_1809_08330 in
open scoped Classical in
theorem OMA.solution : type_of% @OMA.S_arxiv_1809_08330.main := by
  intro n p hp α hα i r rZ
  obtain ⟨hα0, hα1⟩ := hα
  have hn : 0 < n := Fin.pos i
  set p' : Fin n → ℝ := Function.update p i 0 with hp'
  have hthr0 : ∀ k : ℕ, 0 ≤ threshold n α k := fun k => by
    unfold threshold; positivity
  have hmono : ∀ k l : ℕ, k ≤ l → threshold n α k ≤ threshold n α l := by
    intro k l hkl
    unfold threshold
    have : (k : ℝ) ≤ l := by exact_mod_cast hkl
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this hα0.le) hn'.le
  have hbelow : ∀ t : ℝ, 0 ≤ t → below p' t = insert i (below p t) := by
    intro t ht
    ext j
    simp only [below, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hj : j = i
    · subst hj; simp [hp', ht]
    · simp [hp', Function.update_of_ne hj, hj]
  have hbmono : ∀ s t : ℝ, s ≤ t → below p s ⊆ below p t := by
    intro s t hst j hj
    simp only [below, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj.trans hst
  have hmem : ∀ (q : Fin n → ℝ) (k : ℕ), k ∈ eligible q α ↔
      k ≤ n ∧ k ≤ (below q (threshold n α k)).card := by
    intro q k
    simp [eligible, Nat.lt_succ_iff]
  have hr_mem : r ∈ eligible p α := Finset.max'_mem _ _
  have hr'_mem : rZ ∈ eligible p' α := Finset.max'_mem _ _
  have hr_le : ∀ k ∈ eligible p α, k ≤ r := fun k hk => Finset.le_max' _ k hk
  have hr'_le : ∀ k ∈ eligible p' α, k ≤ rZ := fun k hk => Finset.le_max' _ k hk
  obtain ⟨hrn, hrc⟩ := (hmem p r).1 hr_mem
  obtain ⟨hrn', hrc'⟩ := (hmem p' rZ).1 hr'_mem
  have hcardn : ∀ s : Finset (Fin n), s.card ≤ n := fun s => by
    simpa using Finset.card_le_univ s
  have hrr : r ≤ rZ := by
    apply hr'_le
    rw [hmem]
    refine ⟨hrn, ?_⟩
    rw [hbelow _ (hthr0 r)]
    exact hrc.trans (Finset.card_le_card (Finset.subset_insert _ _))
  have hB1 : p i ≤ threshold n α rZ → rZ = r := by
    intro h
    apply le_antisymm _ hrr
    apply hr_le
    rw [hmem]
    refine ⟨hrn', ?_⟩
    rw [hbelow _ (hthr0 rZ)] at hrc'
    have : i ∈ below p (threshold n α rZ) := by
      simp [below, h]
    rwa [Finset.insert_eq_of_mem this] at hrc'
  have hB2 : rZ = r → p i ≤ threshold n α rZ := by
    intro h
    by_contra hcon
    have hnot : i ∉ below p (threshold n α rZ) := by simp [below, hcon]
    rw [h] at hnot hcon
    have hc1 : r + 1 ≤ (below p' (threshold n α r)).card := by
      rw [hbelow _ (hthr0 r), Finset.card_insert_of_notMem hnot]
      omega
    have hle : r + 1 ≤ n := hc1.trans (hcardn _)
    have : r + 1 ∈ eligible p' α := by
      rw [hmem]
      refine ⟨hle, hc1.trans (Finset.card_le_card ?_)⟩
      rw [hbelow _ (hthr0 r), hbelow _ (hthr0 (r + 1))]
      apply Finset.insert_subset_insert
      exact hbmono _ _ (hmono _ _ (Nat.le_succ r))
    have := hr'_le _ this
    omega
  exact ⟨⟨fun h => h.trans (hmono _ _ hrr), fun h => by rw [← hB1 h]; exact h⟩, ⟨hB1, hB2⟩⟩
