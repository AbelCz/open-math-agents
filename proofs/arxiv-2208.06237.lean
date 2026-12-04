import OMAStatements.S_arxiv_2208_06237

namespace Fab4AL
open OMA.S_arxiv_2208_06237

theorem eval_eq {K : Type*} [Field K] {k : ℕ} (v : AddValuation K (Value k)) (f : Kˣ)
    (a : Lex (Fin k → ℝ)) (ha : (a : Value k) = v (f : K)) : eval v f = ofLex a := by
  unfold eval
  rw [← ha]
  rfl

theorem exists_coe {K : Type*} [Field K] {k : ℕ} (v : AddValuation K (Value k)) (f : Kˣ) :
    ∃ a : Lex (Fin k → ℝ), (a : Value k) = v (f : K) :=
  WithTop.ne_top_iff_exists.mp ((AddValuation.ne_top_iff v).mpr f.ne_zero)

theorem openU {K : Type*} [Field K] {k : ℕ} (f g : Kˣ) :
    IsOpen {φ : Kˣ → Fin k → ℝ | ∃ j, 0 < φ f j ∧ ∀ i, |φ g i| < φ f j / 2} := by
  have e : {φ : Kˣ → Fin k → ℝ | ∃ j, 0 < φ f j ∧ ∀ i, |φ g i| < φ f j / 2} =
      ⋃ j, ({φ : Kˣ → Fin k → ℝ | 0 < φ f j} ∩ ⋂ i, {φ : Kˣ → Fin k → ℝ | |φ g i| < φ f j / 2}) := by
    ext φ
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter]
  rw [e]
  refine isOpen_iUnion fun j => IsOpen.inter ?_ (isOpen_iInter_of_finite fun i => ?_)
  · exact isOpen_lt continuous_const (by fun_prop)
  · exact isOpen_lt (by fun_prop) (by fun_prop)

end Fab4AL

open Fab4AL OMA.S_arxiv_2208_06237 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2208_06237.main := by
  intro K _ k S f
  by_cases hf : (1 : K) + (f : K) = 0
  · have hall : {v : S | v.val (f : K) ≤ 0} = Set.univ := by
      ext v
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      have h1 : (f : K) = -1 := by linear_combination hf
      rw [h1, AddValuation.map_neg, AddValuation.map_one]
    rw [hall]
    exact @isClosed_univ _ (tropicalTopology S)
  · let g : Kˣ := Units.mk0 (1 + (f : K)) hf
    have hg : (g : K) = 1 + (f : K) := rfl
    rw [← @isOpen_compl_iff _ _ (tropicalTopology S)]
    refine (@isOpen_induced_iff _ _ _ _ _).mpr
      ⟨{φ : Kˣ → Fin k → ℝ | ∃ j, 0 < φ f j ∧ ∀ i, |φ g i| < φ f j / 2}, openU f g, ?_⟩
    ext v
    obtain ⟨a, ha⟩ := exists_coe v.val f
    obtain ⟨b, hb⟩ := exists_coe v.val g
    have ea := eval_eq v.val f a ha
    have eb := eval_eq v.val g b hb
    have h1 : v.val (1 : K) = ((0 : Lex (Fin k → ℝ)) : Value k) := by
      rw [AddValuation.map_one]; rfl
    simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_compl_iff, not_le]
    rw [ea, eb]
    constructor
    · rintro ⟨j, hj, hi⟩
      by_contra hcon
      rw [not_lt] at hcon
      rcases hcon.lt_or_eq with hlt | heq
      · have h2 : v.val ((f : K) + 1) = v.val (f : K) :=
          AddValuation.map_add_eq_of_lt_left v.val (by rw [AddValuation.map_one]; exact hlt)
        rw [add_comm, ← hg, ← ha, ← hb] at h2
        have h3 : b = a := WithTop.coe_injective h2
        have := hi j
        rw [h3] at this
        rw [abs_of_pos hj] at this
        linarith
      · rw [← ha] at heq
        have h3 : a = 0 := WithTop.coe_injective heq
        rw [h3] at hj
        exact lt_irrefl _ hj
    · intro hpos
      rw [← ha] at hpos
      have hpos' : (0 : Lex (Fin k → ℝ)) < a := WithTop.coe_lt_coe.mp hpos
      have h2 : v.val ((1 : K) + (f : K)) = v.val (1 : K) :=
        AddValuation.map_add_eq_of_lt_left v.val (by rw [AddValuation.map_one, ← ha]; exact hpos)
      rw [← hg, ← hb, h1] at h2
      have h3 : b = 0 := WithTop.coe_injective h2
      obtain ⟨j, _, hj2⟩ := hpos'
      refine ⟨j, hj2, fun i => ?_⟩
      rw [h3]
      have h0 : (ofLex (0 : Lex (Fin k → ℝ))) i = 0 := rfl
      rw [h0, abs_zero]
      have : (0 : ℝ) < ofLex a j := hj2
      linarith
