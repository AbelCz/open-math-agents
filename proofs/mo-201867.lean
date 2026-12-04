import OMAStatements.S_mo_201867
import Mathlib

open Matrix OMA.S_mo_201867

theorem OMA.meanMin {ι : Type} (s : Finset ι) (hs : s.Nonempty) (M : ι → ℝ) (u : ℝ) :
    ∑ i ∈ s, ((∑ i ∈ s, M i) / s.card - M i) ^ 2 ≤ ∑ i ∈ s, (u - M i) ^ 2 := by
  have hc : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have h1 : ∑ i ∈ s, M i = s.card * ((∑ i ∈ s, M i) / s.card) := by field_simp
  generalize (∑ i ∈ s, M i) / s.card = μ at h1
  have h2 : ∑ i ∈ s, (u - M i) ^ 2 = ∑ i ∈ s, (μ - M i) ^ 2 + s.card * (u - μ) ^ 2 := by
    have h3 : ∀ i ∈ s, (u - M i) ^ 2
        = (μ - M i) ^ 2 + ((u - μ) ^ 2 + 2 * (u - μ) * μ) - 2 * (u - μ) * M i := by
      intro i _
      ring
    rw [Finset.sum_congr rfl h3]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, h1]
    ring
  rw [h2]
  nlinarith [sq_nonneg (u - μ)]

theorem OMA.solution : type_of% @OMA.S_mo_201867.main := by
  intro n k _ D
  classical
  have hS0 : (0 : ℝ) ≤ ∑ a, ∑ b, (D a b) ^ 2 :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
  have hA0 : (0 : ℝ) ≤ ∑ a, ∑ b, |D a b| :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _
  generalize hS : (∑ a, ∑ b, (D a b) ^ 2 : ℝ) = S at hS0
  generalize hB : S + (∑ a, ∑ b, |D a b|) + 1 = B
  have hBS : S + 1 ≤ B := by linarith
  have hcol : ∀ V : Matrix (Fin k) (Fin k) ℝ, Orthogonal V → ∀ b, ∑ c, (V c b) ^ 2 = 1 := by
    intro V hV b
    have h := congrFun (congrFun hV b) b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h
    rw [← h]
    exact Finset.sum_congr rfl fun c _ => sq _
  have hVb : ∀ V : Matrix (Fin k) (Fin k) ℝ, Orthogonal V → ∀ i j, |V i j| ≤ 1 := by
    intro V hV i j
    rw [← sq_le_one_iff_abs_le_one, ← hcol V hV j]
    exact Finset.single_le_sum (f := fun c => (V c j) ^ 2) (fun c _ => sq_nonneg _)
      (Finset.mem_univ i)
  have hDV : ∀ V : Matrix (Fin k) (Fin k) ℝ, Orthogonal V → ∀ a b, |(D * V) a b| ≤ S + 1 := by
    intro V hV a b
    have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun c => D a c) (fun c => V c b)
    rw [hcol V hV b, mul_one] at cs
    have hrow : ∑ c, (D a c) ^ 2 ≤ S := by
      rw [← hS]
      exact Finset.single_le_sum (f := fun a => ∑ b, (D a b) ^ 2)
        (fun i _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a)
    have h2 : ((D * V) a b) ^ 2 ≤ S := by
      rw [Matrix.mul_apply]
      exact cs.trans hrow
    have h3 : |(D * V) a b| ^ 2 ≤ S := by rwa [sq_abs]
    nlinarith [abs_nonneg ((D * V) a b), sq_nonneg (|(D * V) a b| - 1)]
  have hcompact : IsCompact {p : Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ |
      Toeplitz p.1 ∧ Orthogonal p.2 ∧ (∀ i j, |p.1 i j| ≤ B) ∧ ∀ i j, |p.2 i j| ≤ 1} := by
    have h1 : IsCompact (Set.pi Set.univ fun (_ : Fin n) => Set.pi Set.univ fun (_ : Fin k) =>
        Set.Icc (-B) B) := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
    have h2 : IsCompact (Set.pi Set.univ fun (_ : Fin k) => Set.pi Set.univ fun (_ : Fin k) =>
        Set.Icc (-1 : ℝ) 1) := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
    have box : IsCompact (X := Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ)
        ((Set.pi Set.univ fun (_ : Fin n) => Set.pi Set.univ fun (_ : Fin k) => Set.Icc (-B) B) ×ˢ
        (Set.pi Set.univ fun (_ : Fin k) => Set.pi Set.univ fun (_ : Fin k) =>
          Set.Icc (-1 : ℝ) 1)) := h1.prod h2
    have hT : IsClosed {p : Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ |
        Toeplitz p.1} := by
      have e : {p : Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ | Toeplitz p.1}
          = ⋂ i, ⋂ j, ⋂ i', ⋂ j', {p : Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ |
            ((i : Fin n).val : ℤ) - (j : Fin k).val = ((i' : Fin n).val : ℤ) - (j' : Fin k).val →
              p.1 i j = p.1 i' j'} := by
        ext p
        simp [Toeplitz]
      rw [e]
      refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun i' =>
        isClosed_iInter fun j' => ?_
      by_cases hc : ((i : Fin n).val : ℤ) - (j : Fin k).val = ((i' : Fin n).val : ℤ) - (j' : Fin k).val
      · simp only [hc, true_implies]
        exact isClosed_eq (continuous_fst.matrix_elem i j) (continuous_fst.matrix_elem i' j')
      · simp [hc]
    have hO : IsClosed {p : Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ |
        Orthogonal p.2} :=
      isClosed_eq (continuous_snd.matrix_transpose.matrix_mul continuous_snd) continuous_const
    have e : {p : Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ |
        Toeplitz p.1 ∧ Orthogonal p.2 ∧ (∀ i j, |p.1 i j| ≤ B) ∧ ∀ i j, |p.2 i j| ≤ 1}
        = ((Set.pi Set.univ fun (_ : Fin n) => Set.pi Set.univ fun (_ : Fin k) => Set.Icc (-B) B) ×ˢ
        (Set.pi Set.univ fun (_ : Fin k) => Set.pi Set.univ fun (_ : Fin k) =>
          Set.Icc (-1 : ℝ) 1)) ∩ ({p | Toeplitz p.1} ∩ {p | Orthogonal p.2}) := by
      ext p
      simp only [Set.mem_setOf_eq, abs_le]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨⟨fun i _ j _ => h3 i j, fun i _ j _ => h4 i j⟩, h1, h2⟩
      · rintro ⟨⟨h3, h4⟩, h1, h2⟩
        exact ⟨h1, h2, fun i j => h3 i trivial j trivial, fun i j => h4 i trivial j trivial⟩
    rw [e]
    exact box.inter_right (hT.inter hO)
  have hne : ({p : Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ |
      Toeplitz p.1 ∧ Orthogonal p.2 ∧ (∀ i j, |p.1 i j| ≤ B) ∧ ∀ i j, |p.2 i j| ≤ 1}).Nonempty := by
    refine ⟨(0, 1), ?_, ?_, ?_, ?_⟩
    · intro i j i' j' _
      rfl
    · simp [Orthogonal]
    · intro i j
      simp only [Matrix.zero_apply, abs_zero]
      linarith
    · exact hVb 1 (by simp [Orthogonal])
  have hcont : Continuous (fun p : Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ =>
      loss D p.1 p.2) := by
    show Continuous (fun p : Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ =>
      ∑ i, ∑ j, (p.1 i j - (D * p.2) i j) ^ 2)
    exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
      ((continuous_fst.matrix_elem i j).sub
        ((continuous_const.matrix_mul continuous_snd).matrix_elem i j)).pow 2
  obtain ⟨⟨T0, Q0⟩, hmem, hmin⟩ := hcompact.exists_isMinOn hne hcont.continuousOn
  refine ⟨T0, Q0, hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2, ?_⟩
  intro U V hU hV
  have hfibne : ∀ q : Fin n × Fin k, (Finset.univ.filter (fun q' : Fin n × Fin k =>
      (q'.1.val : ℤ) - q'.2.val = (q.1.val : ℤ) - q.2.val)).Nonempty :=
    fun q => ⟨q, by simp⟩
  have hWT : Toeplitz (fun i j => (∑ q ∈ Finset.univ.filter (fun q : Fin n × Fin k =>
      (q.1.val : ℤ) - q.2.val = (i.val : ℤ) - j.val), (D * V) q.1 q.2)
      / ((Finset.univ.filter (fun q : Fin n × Fin k =>
      (q.1.val : ℤ) - q.2.val = (i.val : ℤ) - j.val)).card : ℝ) : Matrix (Fin n) (Fin k) ℝ) := by
    intro i j i' j' h
    simp only [h]
  have hWb : ∀ i j, |(∑ q ∈ Finset.univ.filter (fun q : Fin n × Fin k =>
      (q.1.val : ℤ) - q.2.val = ((i : Fin n).val : ℤ) - (j : Fin k).val), (D * V) q.1 q.2)
      / ((Finset.univ.filter (fun q : Fin n × Fin k =>
      (q.1.val : ℤ) - q.2.val = (i.val : ℤ) - j.val)).card : ℝ)| ≤ B := by
    intro i j
    have hc : (0 : ℝ) < ((Finset.univ.filter (fun q : Fin n × Fin k =>
        (q.1.val : ℤ) - q.2.val = (i.val : ℤ) - j.val)).card : ℝ) := by
      exact_mod_cast (hfibne (i, j)).card_pos
    rw [abs_div, abs_of_pos hc, div_le_iff₀ hc]
    calc |∑ q ∈ Finset.univ.filter (fun q : Fin n × Fin k =>
          (q.1.val : ℤ) - q.2.val = (i.val : ℤ) - j.val), (D * V) q.1 q.2|
        ≤ ∑ q ∈ Finset.univ.filter (fun q : Fin n × Fin k =>
          (q.1.val : ℤ) - q.2.val = (i.val : ℤ) - j.val), |(D * V) q.1 q.2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ q ∈ Finset.univ.filter (fun q : Fin n × Fin k =>
          (q.1.val : ℤ) - q.2.val = (i.val : ℤ) - j.val), B :=
          Finset.sum_le_sum fun q _ => (hDV V hV q.1 q.2).trans hBS
      _ = B * _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have h1 := isMinOn_iff.mp hmin (_, V) ⟨hWT, hV, hWb, hVb V hV⟩
  refine h1.trans ?_
  show ∑ i, ∑ j, (_ - (D * V) i j) ^ 2 ≤ ∑ i, ∑ j, (U i j - (D * V) i j) ^ 2
  rw [← Fintype.sum_prod_type' (f := fun i j => (U i j - (D * V) i j) ^ 2),
    ← Fintype.sum_prod_type' (f := fun (i : Fin n) (j : Fin k) =>
      ((∑ q ∈ Finset.univ.filter (fun q : Fin n × Fin k =>
      (q.1.val : ℤ) - q.2.val = (i.val : ℤ) - j.val), (D * V) q.1 q.2)
      / ((Finset.univ.filter (fun q : Fin n × Fin k =>
      (q.1.val : ℤ) - q.2.val = (i.val : ℤ) - j.val)).card : ℝ) - (D * V) i j) ^ 2)]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
      (t := Finset.univ.image (fun q : Fin n × Fin k => (q.1.val : ℤ) - q.2.val))
      (g := fun q : Fin n × Fin k => (q.1.val : ℤ) - q.2.val)
      (fun q _ => Finset.mem_image_of_mem _ (Finset.mem_univ q)),
    ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
      (t := Finset.univ.image (fun q : Fin n × Fin k => (q.1.val : ℤ) - q.2.val))
      (g := fun q : Fin n × Fin k => (q.1.val : ℤ) - q.2.val)
      (fun q _ => Finset.mem_image_of_mem _ (Finset.mem_univ q))]
  apply Finset.sum_le_sum
  intro d hd
  obtain ⟨q0, -, rfl⟩ := Finset.mem_image.mp hd
  have e1 : ∀ q ∈ Finset.univ.filter (fun q : Fin n × Fin k =>
      (q.1.val : ℤ) - q.2.val = (q0.1.val : ℤ) - q0.2.val),
      (U q.1 q.2 - (D * V) q.1 q.2) ^ 2 = (U q0.1 q0.2 - (D * V) q.1 q.2) ^ 2 := by
    intro q hq
    rw [hU q.1 q.2 q0.1 q0.2 (Finset.mem_filter.mp hq).2]
  have e2 : ∀ q ∈ Finset.univ.filter (fun q : Fin n × Fin k =>
      (q.1.val : ℤ) - q.2.val = (q0.1.val : ℤ) - q0.2.val),
      ((∑ q' ∈ Finset.univ.filter (fun q' : Fin n × Fin k =>
      (q'.1.val : ℤ) - q'.2.val = (q.1.val : ℤ) - q.2.val), (D * V) q'.1 q'.2)
      / ((Finset.univ.filter (fun q' : Fin n × Fin k =>
      (q'.1.val : ℤ) - q'.2.val = (q.1.val : ℤ) - q.2.val)).card : ℝ) - (D * V) q.1 q.2) ^ 2
      = ((∑ q' ∈ Finset.univ.filter (fun q' : Fin n × Fin k =>
      (q'.1.val : ℤ) - q'.2.val = (q0.1.val : ℤ) - q0.2.val), (D * V) q'.1 q'.2)
      / ((Finset.univ.filter (fun q' : Fin n × Fin k =>
      (q'.1.val : ℤ) - q'.2.val = (q0.1.val : ℤ) - q0.2.val)).card : ℝ) - (D * V) q.1 q.2) ^ 2 := by
    intro q hq
    rw [(Finset.mem_filter.mp hq).2]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2]
  exact OMA.meanMin _ (hfibne q0) (fun q => (D * V) q.1 q.2) (U q0.1 q0.2)
