import OMAStatements.S_mo_234251
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

theorem OMA.solution : type_of% @OMA.S_mo_234251.main := by
  intro V
  obtain ⟨n, hn⟩ : ∃ n : ℕ, V < (n : ℝ) / 2 ∧ 0 < n := by
    refine ⟨⌈2 * V⌉₊ + 1, ?_, by omega⟩
    have := Nat.le_ceil (2 * V)
    push_cast
    linarith
  set e : Fin n → ℝ := fun i => ((i : ℕ) + 1 : ℝ) / (4 * (n + 1)) with he
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn.2
  have he0 : ∀ i, 0 < e i := fun i => by simp only [he]; positivity
  have he1 : ∀ i, e i < 1 / 4 := by
    intro i
    simp only [he]
    have : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.2
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have heinj : ∀ i j, e i = e j → i = j := by
    intro i j h
    simp only [he] at h
    have h2 : ((i : ℕ) : ℝ) = (j : ℕ) := by
      have := h
      field_simp at this
      linarith
    exact Fin.ext (by exact_mod_cast h2)
  set U : Set ℝ := {x | ∃ i : Fin n, x = e i ∨ x = 1 - e i} with hU
  let A : Fin (n + 1) → Set ℝ := Fin.cons (Set.Icc (0:ℝ) 1 \ U) (fun i => {e i, 1 - e i})
  refine ⟨n + 1, A, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · refine ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩
      rintro ⟨j, hj | hj⟩
      · linarith [he0 j]
      · linarith [he1 j]
    · exact ⟨e j, by simp [A]⟩
  · have key : ∀ i j : Fin n, i ≠ j → Disjoint ({e i, 1 - e i} : Set ℝ) {e j, 1 - e j} := by
      intro i j hij
      rw [Set.disjoint_left]
      intro x hx hx'
      have hne : e i ≠ e j := fun h => hij (heinj _ _ h)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hx'
      have := he1 i
      have := he1 j
      rcases hx with rfl | rfl <;> rcases hx' with h | h
      all_goals first | exact hne h | exact hne (by linarith) | linarith
    have key0 : ∀ j : Fin n, Disjoint (Set.Icc (0:ℝ) 1 \ U) {e j, 1 - e j} := by
      intro j
      rw [Set.disjoint_left]
      intro x hx hx'
      apply hx.2
      exact ⟨j, by simpa using hx'⟩
    intro i j
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
    all_goals intro hij'
    · exact absurd rfl hij'
    · simpa [A] using key0 b
    · simpa [A] using (key0 a).symm
    · have : a ≠ b := fun h => hij' (by rw [h])
      simpa [A] using key a b this
  · ext x
    simp only [Set.mem_iUnion]
    rw [Fin.exists_fin_succ]
    simp only [A, Fin.cons_zero, Fin.cons_succ, Set.mem_diff, Set.mem_insert_iff,
      Set.mem_singleton_iff, hU, Set.mem_setOf_eq]
    constructor
    · rintro (h | ⟨j, h⟩)
      · exact h.1
      · have := he0 j
        have := he1 j
        rcases h with rfl | rfl <;> constructor <;> linarith
    · intro hx
      by_cases h : ∃ i : Fin n, x = e i ∨ x = 1 - e i
      · obtain ⟨j, hj⟩ := h
        exact Or.inr ⟨j, hj⟩
      · exact Or.inl ⟨hx, h⟩
  · rw [Fin.sum_univ_succ]
    have h0 : (0:ℝ) ≤ sSup (A 0) - sInf (A 0) := by
      have hmem : (0:ℝ) ∈ A 0 := by
        refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
        rintro ⟨j, hj | hj⟩
        · linarith [he0 j]
        · linarith [he1 j]
      have hb : ∀ x ∈ A 0, x ∈ Set.Icc (0:ℝ) 1 := fun x hx => hx.1
      have a1 : 0 ≤ sSup (A 0) := le_csSup ⟨1, fun x hx => (hb x hx).2⟩ hmem
      have a2 : sInf (A 0) ≤ 0 := csInf_le ⟨0, fun x hx => (hb x hx).1⟩ hmem
      linarith
    have h1 : ∀ j : Fin n, (1:ℝ) / 2 ≤ sSup (A j.succ) - sInf (A j.succ) := by
      intro j
      have := he1 j
      simp only [A, Fin.cons_succ]
      rw [csSup_pair, csInf_pair, max_eq_right (by linarith), min_eq_left (by linarith)]
      linarith
    have h2 : (n : ℝ) * (1 / 2) ≤ ∑ j : Fin n, (sSup (A j.succ) - sInf (A j.succ)) := by
      have : ∑ _j : Fin n, (1 / 2 : ℝ) ≤ ∑ j : Fin n, (sSup (A j.succ) - sInf (A j.succ)) := by
        gcongr with j _
        exact h1 j
      simpa using this
    linarith [hn.1]
