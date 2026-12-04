import OMAStatements.S_mo_207516
import Mathlib

open scoped Pointwise
open OMA.S_mo_207516 MeasureTheory

theorem OMA.discVal (a b : ℝ) (C : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) :
    mixedDisc 2 (fill 2 1 1 (Matrix.diagonal ![a, b]) (Matrix.diagonal ![b, a]) C)
      = (a * a + b * b) / 2 := by
  have hm : (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ)
      = Finsupp.equivFunOnFinite.symm (fun _ : Fin 2 => 1) := by
    ext i
    fin_cases i <;> simp
  have hm' : (Finsupp.single (1 : Fin 2) 1 + Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ)
      = Finsupp.equivFunOnFinite.symm (fun _ : Fin 2 => 1) := by
    rw [add_comm, hm]
  have h0 : (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ)
      ≠ Finsupp.equivFunOnFinite.symm (fun _ : Fin 2 => 1) := by
    intro h
    have := DFunLike.congr_fun h 1
    simp at this
  have h1 : (Finsupp.single (1 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ)
      ≠ Finsupp.equivFunOnFinite.symm (fun _ : Fin 2 => 1) := by
    intro h
    have := DFunLike.congr_fun h 0
    simp at this
  have hdet : Matrix.det (∑ k, (MvPolynomial.X k : MvPolynomial (Fin 2) ℝ) •
      (fill 2 1 1 (Matrix.diagonal ![a, b]) (Matrix.diagonal ![b, a]) C k).map
        (MvPolynomial.C : ℝ → MvPolynomial (Fin 2) ℝ))
      = (MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 1) a
          + MvPolynomial.monomial (Finsupp.single (1 : Fin 2) 1) b)
        * (MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 1) b
          + MvPolynomial.monomial (Finsupp.single (1 : Fin 2) 1) a) := by
    rw [Matrix.det_fin_two]
    simp only [Fin.sum_univ_two, fill, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, ← MvPolynomial.C_mul_X_eq_monomial]
    simp
    ring
  unfold mixedDisc
  rw [hdet]
  simp only [mul_add, add_mul, MvPolynomial.monomial_mul, MvPolynomial.coeff_add,
    MvPolynomial.coeff_monomial, hm, hm', if_neg h0, if_neg h1, if_true]
  norm_num [Nat.factorial]
  ring

theorem OMA.numFail : ¬ ((1 / 2 : ℝ) • (1 / 2 : ℝ) ^ ((1 : ℝ) / ((1 + 1 : ℕ) : ℝ))
    + (1 / 2 : ℝ) • (1 / 2 : ℝ) ^ ((1 : ℝ) / ((1 + 1 : ℕ) : ℝ))
    ≤ (1 / 4 : ℝ) ^ ((1 : ℝ) / ((1 + 1 : ℕ) : ℝ))) := by
  intro h
  have hlt : (1 / 4 : ℝ) ^ ((1 : ℝ) / ((1 + 1 : ℕ) : ℝ)) < (1 / 2 : ℝ) ^ ((1 : ℝ) / ((1 + 1 : ℕ) : ℝ)) :=
    Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  linarith

theorem OMA.discFail (P : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Prop)
    (h1 : P 2 (Matrix.diagonal ![1, 0])) (h2 : P 2 (Matrix.diagonal ![0, 1])) :
    ¬ DiscConcave P := by
  intro h
  have hc := h 2 1 1 le_rfl le_rfl le_rfl (Matrix.diagonal ![1, 0]) (Matrix.diagonal ![0, 1])
    (Matrix.diagonal ![0, 1]) (Matrix.diagonal ![1, 0]) (fun _ => Matrix.diagonal ![1, 0])
    h1 h2 h2 h1 (fun _ => h1)
  have key : ∀ a : ℝ, (a • Matrix.diagonal ![(1 : ℝ), 0] + (1 - a) • Matrix.diagonal ![(0 : ℝ), 1]
        : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal ![a, 1 - a] ∧
      (a • Matrix.diagonal ![(0 : ℝ), 1] + (1 - a) • Matrix.diagonal ![(1 : ℝ), 0]
        : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal ![1 - a, a] := by
    intro a
    constructor <;> (ext i j; fin_cases i <;> fin_cases j <;> simp)
  have hf : ∀ a : ℝ, mixedDisc 2 (fill 2 1 1
      (a • Matrix.diagonal ![(1 : ℝ), 0] + (1 - a) • Matrix.diagonal ![(0 : ℝ), 1])
      (a • Matrix.diagonal ![(0 : ℝ), 1] + (1 - a) • Matrix.diagonal ![(1 : ℝ), 0])
      (fun _ => Matrix.diagonal ![1, 0])) = (a * a + (1 - a) * (1 - a)) / 2 := by
    intro a
    rw [(key a).1, (key a).2, OMA.discVal]
  have h3 := hc.2 (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by simp)
    (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by simp) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have hx : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) = 1 / 2 := by norm_num
  beta_reduce at h3
  try rw [hx] at h3
  simp only [hf] at h3
  have e0 : ((0 : ℝ) * 0 + (1 - 0) * (1 - 0)) / 2 = 1 / 2 := by norm_num
  have e1 : ((1 : ℝ) * 1 + (1 - 1) * (1 - 1)) / 2 = 1 / 2 := by norm_num
  have eh : ((1 / 2 : ℝ) * (1 / 2) + (1 - 1 / 2) * (1 - 1 / 2)) / 2 = 1 / 4 := by norm_num
  rw [e0, e1, eh] at h3
  exact OMA.numFail h3

theorem OMA.boxAdd (u v : Fin 2 → ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Set.Icc 0 u + Set.Icc 0 v = Set.Icc 0 (u + v) := by
  ext z
  rw [Set.mem_add]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨add_nonneg hx.1 hy.1, add_le_add hx.2 hy.2⟩
  · intro hz
    refine ⟨fun i => min (z i) (u i), ⟨fun i => le_min (hz.1 i) (hu i), fun i => min_le_right _ _⟩,
      fun i => z i - min (z i) (u i), ⟨fun i => ?_, fun i => ?_⟩, ?_⟩
    · simp only [Pi.zero_apply, sub_nonneg]
      exact min_le_left _ _
    · have h1 : z i ≤ u i + v i := hz.2 i
      have h2 : 0 ≤ v i := hv i
      show z i - min (z i) (u i) ≤ v i
      rcases le_total (z i) (u i) with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith
    · funext i
      simp

theorem OMA.boxSmul (c : ℝ) (hc : 0 < c) (u : Fin 2 → ℝ) :
    c • Set.Icc (0 : Fin 2 → ℝ) u = Set.Icc 0 (c • u) := by
  ext z
  rw [Set.mem_smul_set]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun i => ?_, fun i => ?_⟩
    · simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg hc.le (hx.1 i)
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hx.2 i) hc.le
  · intro hz
    refine ⟨c⁻¹ • z, ⟨fun i => ?_, fun i => ?_⟩, ?_⟩
    · simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr hc.le) (hz.1 i)
    · have h1 : z i ≤ c * u i := hz.2 i
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [inv_mul_le_iff₀ hc]
      exact h1
    · rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]

theorem OMA.volBox (u : Fin 2 → ℝ) (hu : 0 ≤ u) :
    (volume (Set.Icc 0 u)).toReal = u 0 * u 1 := by
  rw [Real.volume_Icc_pi_toReal hu, Fin.prod_univ_two]
  simp

theorem OMA.mixedVolVal (X Y : Set (Fin 2 → ℝ)) (C : Fin 2 → Set (Fin 2 → ℝ)) :
    mixedVol 2 (fill 2 1 1 X Y C)
      = ((volume (X + Y)).toReal - (volume X).toReal - (volume Y).toReal) / 2 := by
  have hp : (Finset.univ : Finset (Fin 2)).powerset = {∅, {0}, {1}, {0, 1}} := by decide
  have hz : volume (0 : Set (Fin 2 → ℝ)) = 0 := by
    rw [← Set.singleton_zero]
    exact measure_singleton _
  unfold mixedVol
  rw [hp, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Finset.sum_empty, Finset.sum_singleton, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1),
    Finset.card_empty, Finset.card_singleton, Finset.card_pair (by decide : (0 : Fin 2) ≠ 1),
    fill, hz]
  norm_num [Nat.factorial]
  ring

theorem OMA.volFail : ¬ VolConcave := by
  intro h
  have hu : (0 : Fin 2 → ℝ) ≤ ![1, 0] := by
    intro i; fin_cases i <;> simp
  have hv : (0 : Fin 2 → ℝ) ≤ ![0, 1] := by
    intro i; fin_cases i <;> simp
  have hK : IsBody 2 (Set.Icc (0 : Fin 2 → ℝ) ![1, 0]) :=
    ⟨Set.nonempty_Icc.mpr hu, isCompact_Icc, convex_Icc _ _⟩
  have hK' : IsBody 2 (Set.Icc (0 : Fin 2 → ℝ) ![0, 1]) :=
    ⟨Set.nonempty_Icc.mpr hv, isCompact_Icc, convex_Icc _ _⟩
  have hc := h 2 1 1 le_rfl le_rfl le_rfl (Set.Icc (0 : Fin 2 → ℝ) ![1, 0])
    (Set.Icc (0 : Fin 2 → ℝ) ![0, 1]) (Set.Icc (0 : Fin 2 → ℝ) ![0, 1])
    (Set.Icc (0 : Fin 2 → ℝ) ![1, 0]) (fun _ => Set.Icc (0 : Fin 2 → ℝ) ![1, 0])
    hK hK' hK' hK (fun _ => hK)
  have h3 := hc.2 (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by simp)
    (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by simp) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have hx : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) = 1 / 2 := by norm_num
  have hsq : Set.Icc (0 : Fin 2 → ℝ) ![1, 0] + Set.Icc (0 : Fin 2 → ℝ) ![0, 1]
      = Set.Icc 0 (![1, 0] + ![0, 1]) := OMA.boxAdd _ _ hu hv
  have vK : (volume (Set.Icc (0 : Fin 2 → ℝ) ![1, 0])).toReal = 0 := by
    rw [OMA.volBox _ hu]; simp
  have vK' : (volume (Set.Icc (0 : Fin 2 → ℝ) ![0, 1])).toReal = 0 := by
    rw [OMA.volBox _ hv]; simp
  have vsq : (volume (Set.Icc (0 : Fin 2 → ℝ) (![1, 0] + ![0, 1]))).toReal = 1 := by
    rw [OMA.volBox _ (add_nonneg hu hv)]; simp
  have hv0 : mixedVol 2 (fill 2 1 1
      ((0 : ℝ) • Set.Icc (0 : Fin 2 → ℝ) ![1, 0] + (1 - (0 : ℝ)) • Set.Icc (0 : Fin 2 → ℝ) ![0, 1])
      ((0 : ℝ) • Set.Icc (0 : Fin 2 → ℝ) ![0, 1] + (1 - (0 : ℝ)) • Set.Icc (0 : Fin 2 → ℝ) ![1, 0])
      (fun _ => Set.Icc (0 : Fin 2 → ℝ) ![1, 0])) = 1 / 2 := by
    rw [sub_zero, one_smul, one_smul, Set.zero_smul_set hK.1, Set.zero_smul_set hK'.1, zero_add, zero_add,
      OMA.mixedVolVal, add_comm, hsq, vsq, vK, vK']
    norm_num
  have hv1 : mixedVol 2 (fill 2 1 1
      ((1 : ℝ) • Set.Icc (0 : Fin 2 → ℝ) ![1, 0] + (1 - (1 : ℝ)) • Set.Icc (0 : Fin 2 → ℝ) ![0, 1])
      ((1 : ℝ) • Set.Icc (0 : Fin 2 → ℝ) ![0, 1] + (1 - (1 : ℝ)) • Set.Icc (0 : Fin 2 → ℝ) ![1, 0])
      (fun _ => Set.Icc (0 : Fin 2 → ℝ) ![1, 0])) = 1 / 2 := by
    rw [sub_self, one_smul, one_smul, Set.zero_smul_set hK.1, Set.zero_smul_set hK'.1, add_zero, add_zero,
      OMA.mixedVolVal, hsq, vsq, vK, vK']
    norm_num
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hQ : (1 / 2 : ℝ) • Set.Icc (0 : Fin 2 → ℝ) ![1, 0] + (1 / 2 : ℝ) • Set.Icc (0 : Fin 2 → ℝ) ![0, 1]
      = Set.Icc 0 ![1 / 2, 1 / 2] := by
    rw [OMA.boxSmul _ (by norm_num), OMA.boxSmul _ (by norm_num), OMA.boxAdd]
    · congr 1
      funext i
      fin_cases i <;> simp
    · intro i; fin_cases i <;> simp
    · intro i; fin_cases i <;> simp
  have hQ' : (1 / 2 : ℝ) • Set.Icc (0 : Fin 2 → ℝ) ![0, 1] + (1 / 2 : ℝ) • Set.Icc (0 : Fin 2 → ℝ) ![1, 0]
      = Set.Icc 0 ![1 / 2, 1 / 2] := by
    rw [add_comm, hQ]
  have hq : (0 : Fin 2 → ℝ) ≤ ![1 / 2, 1 / 2] := by
    intro i; fin_cases i <;> simp
  have hvh : mixedVol 2 (fill 2 1 1
      ((1 / 2 : ℝ) • Set.Icc (0 : Fin 2 → ℝ) ![1, 0] + (1 - (1 / 2 : ℝ)) • Set.Icc (0 : Fin 2 → ℝ) ![0, 1])
      ((1 / 2 : ℝ) • Set.Icc (0 : Fin 2 → ℝ) ![0, 1] + (1 - (1 / 2 : ℝ)) • Set.Icc (0 : Fin 2 → ℝ) ![1, 0])
      (fun _ => Set.Icc (0 : Fin 2 → ℝ) ![1, 0])) = 1 / 4 := by
    rw [hhalf, hQ, hQ', OMA.mixedVolVal, OMA.boxAdd _ _ hq hq, OMA.volBox _ hq,
      OMA.volBox _ (add_nonneg hq hq)]
    simp
    norm_num
  beta_reduce at h3
  try rw [hx] at h3
  rw [hv0, hv1, hvh] at h3
  exact OMA.numFail h3

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_207516.main) := by
  rintro (h | h | h)
  · exact OMA.discFail _ (Matrix.isSymm_diagonal _) (Matrix.isSymm_diagonal _) h
  · refine OMA.discFail _ ?_ ?_ h
    · rw [Matrix.posSemidef_diagonal_iff]
      intro i; fin_cases i <;> simp
    · rw [Matrix.posSemidef_diagonal_iff]
      intro i; fin_cases i <;> simp
  · exact OMA.volFail h
