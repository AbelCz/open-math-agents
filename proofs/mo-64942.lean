import OMAStatements.S_mo_64942
import Mathlib

open OMA.S_mo_64942

noncomputable def son18rank {n : ℕ} (a : Axis n → ℝ) : Axis n → Axis n := fun i =>
  ⟨(Finset.univ.filter (fun j => a j < a i)).card, by
    have h : (Finset.univ.filter (fun j => a j < a i)) ⊂ (Finset.univ : Finset (Axis n)) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, ?_⟩
      intro h
      have : i ∈ (Finset.univ.filter (fun j => a j < a i)) := by rw [h]; exact Finset.mem_univ _
      simp at this
    have := Finset.card_lt_card h
    simpa using this⟩

lemma son18rank_lt {n : ℕ} (a : Axis n → ℝ) (i j : Axis n) :
    son18rank a i < son18rank a j ↔ a i < a j := by
  show (Finset.univ.filter (fun k => a k < a i)).card < (Finset.univ.filter (fun k => a k < a j)).card ↔ _
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have : (Finset.univ.filter (fun k => a k < a j)) ⊆ (Finset.univ.filter (fun k => a k < a i)) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact lt_of_lt_of_le hk hc
    exact absurd (Finset.card_le_card this) (not_le.mpr h)
  · intro h
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact lt_trans hk h
    · intro he
      have : i ∈ (Finset.univ.filter (fun k => a k < a j)) := by
        simp [h]
      rw [← he] at this
      simp at this

lemma son18rank_table {n : ℕ} (a : Axis n → ℝ) : table (son18rank a) = table a := by
  funext i j
  simp only [table]
  rw [decide_eq_decide]
  exact (Fin.lt_def).trans (son18rank_lt a i j)

noncomputable def son18scale {n : ℕ} (f : Axis n → Axis n) : Axis n → ℝ := fun i =>
  (((f i : ℕ) : ℝ) - ((f low : ℕ) : ℝ)) / (((f high : ℕ) : ℝ) - ((f low : ℕ) : ℝ))

lemma son18scale_table {n : ℕ} (f : Axis n → Axis n) (h : f low < f high) :
    table (son18scale f) = table f := by
  have hD : (0 : ℝ) < ((f high : ℕ) : ℝ) - ((f low : ℕ) : ℝ) := by
    have : (f low : ℕ) < (f high : ℕ) := h
    have : ((f low : ℕ) : ℝ) < ((f high : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  funext i j
  simp only [table]
  rw [decide_eq_decide]
  unfold son18scale
  rw [div_lt_div_iff_of_pos_right hD, sub_lt_sub_iff_right]
  constructor
  · intro hh
    exact_mod_cast hh
  · intro hh
    exact_mod_cast hh

theorem OMA.solution : type_of% @OMA.S_mo_64942.main := by
  intro n g
  refine ⟨?_, ?_⟩
  · intro p hv hm
    refine ⟨(son18rank p.1, son18rank p.2.1, p.2.2), ?_, ?_, ?_, rfl⟩
    · unfold enumerate
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [son18rank_table]
      exact ⟨hv, hm⟩
    · exact son18rank_table p.1
    · exact son18rank_table p.2.1
  · intro q hq
    unfold enumerate at hq
    rw [Finset.mem_filter] at hq
    obtain ⟨-, hv, hm⟩ := hq
    have h1 : q.1 low < q.1 high := of_decide_eq_true (hv.1 : decide (q.1 low < q.1 high) = true)
    have h2 : q.2.1 low < q.2.1 high := of_decide_eq_true (hv.2.1 : decide (q.2.1 low < q.2.1 high) = true)
    have hD1 : (((q.1 high : ℕ) : ℝ) - ((q.1 low : ℕ) : ℝ)) ≠ 0 := by
      have : (q.1 low : ℕ) < (q.1 high : ℕ) := h1
      have : ((q.1 low : ℕ) : ℝ) < ((q.1 high : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hD2 : (((q.2.1 high : ℕ) : ℝ) - ((q.2.1 low : ℕ) : ℝ)) ≠ 0 := by
      have : (q.2.1 low : ℕ) < (q.2.1 high : ℕ) := h2
      have : ((q.2.1 low : ℕ) : ℝ) < ((q.2.1 high : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    refine ⟨(son18scale q.1, son18scale q.2.1, q.2.2), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · show son18scale q.1 low = 0
      unfold son18scale; simp
    · show son18scale q.1 high = 1
      unfold son18scale; exact div_self hD1
    · show son18scale q.2.1 low = 0
      unfold son18scale; simp
    · show son18scale q.2.1 high = 1
      unfold son18scale; exact div_self hD2
    · simp only [son18scale_table _ h1, son18scale_table _ h2]
      exact hv
    · simp only [son18scale_table _ h1, son18scale_table _ h2]
      exact hm
    · exact son18scale_table _ h1
    · exact son18scale_table _ h2
