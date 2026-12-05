import OMAStatements.S_mo_356802
import Mathlib
open Finset
namespace Son356

noncomputable def ff (v : ℤ) : ℝ := if v ≠ 0 then ((v:ℝ)^2)⁻¹ else 0

lemma ff_nonneg (v : ℤ) : 0 ≤ ff v := by unfold ff; split_ifs <;> positivity

lemma Tle (m : ℕ) : ∑ v ∈ Finset.Icc (-(m:ℤ)) m, ff v ≤ 4 := by
  have hsub : Finset.Icc (-(m:ℤ)) m ⊆ (range (m+1)).image (fun k : ℕ => (k:ℤ)) ∪ (range (m+1)).image (fun k : ℕ => -(k:ℤ)) := by
    intro v hv
    simp only [mem_Icc] at hv
    simp only [mem_union, mem_image, mem_range]
    rcases le_or_gt 0 v with h | h
    · left; exact ⟨v.toNat, by omega, by omega⟩
    · right; exact ⟨(-v).toNat, by omega, by omega⟩
  have hR : ∑ k ∈ range (m+1), ff (k:ℤ) ≤ 2 := by
    have : ∑ k ∈ range (m+1), ff (k:ℤ) = ∑ k ∈ Ioo 0 (m+1), (((k:ℕ):ℝ)^2)⁻¹ := by
      have e : Ioo 0 (m+1) = (range (m+1)).filter (· ≠ 0) := by ext k; simp; omega
      rw [e, sum_filter]; unfold ff; simp
    rw [this]
    have := sum_Ioo_inv_sq_le (α := ℝ) 0 (m+1)
    simpa using this
  calc ∑ v ∈ Finset.Icc (-(m:ℤ)) m, ff v
      ≤ ∑ v ∈ (range (m+1)).image (fun k : ℕ => (k:ℤ)) ∪ (range (m+1)).image (fun k : ℕ => -(k:ℤ)), ff v :=
        sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => ff_nonneg v)
    _ ≤ ∑ v ∈ (range (m+1)).image (fun k : ℕ => (k:ℤ)), ff v + ∑ v ∈ (range (m+1)).image (fun k : ℕ => -(k:ℤ)), ff v := by
        have := sum_union_inter (s₁ := (range (m+1)).image (fun k : ℕ => (k:ℤ))) (s₂ := (range (m+1)).image (fun k : ℕ => -(k:ℤ))) (f := ff)
        have h2 : 0 ≤ ∑ v ∈ (range (m+1)).image (fun k : ℕ => (k:ℤ)) ∩ (range (m+1)).image (fun k : ℕ => -(k:ℤ)), ff v :=
          sum_nonneg fun v _ => ff_nonneg v
        linarith
    _ ≤ 4 := by
        rw [sum_image (by intro a _ b _ h; simpa using h), sum_image (by intro a _ b _ h; simpa using h)]
        have : ∀ k : ℕ, ff (-(k:ℤ)) = ff (k:ℤ) := by intro k; unfold ff; simp
        simp only [this]
        linarith

noncomputable def gg (p : ℤ × ℤ) : ℝ := 1 / (((p.1:ℝ))^2 + ((p.2:ℝ))^2)

lemma boxb (m : ℕ) (P : Finset (ℤ × ℤ))
    (hP : ∀ p ∈ P, p ≠ 0 ∧ p.1 ∈ Finset.Icc (-(m:ℤ)) m ∧ p.2 ∈ Finset.Icc (-(m:ℤ)) m) :
    ∑ p ∈ P, gg p ≤ 16 * m + 8 := by
  set B := Finset.Icc (-(m:ℤ)) m with hB
  have hcard : (B.card : ℝ) = 2 * m + 1 := by
    rw [hB, Int.card_Icc]
    have : ((m:ℤ) + 1 - -(m:ℤ)).toNat = 2 * m + 1 := by omega
    rw [this]; push_cast; ring
  have hsub : P ⊆ B ×ˢ B := fun p hp => by
    have := hP p hp
    exact mem_product.2 ⟨this.2.1, this.2.2⟩
  calc ∑ p ∈ P, gg p ≤ ∑ p ∈ P, (ff p.2 + ff p.1) := by
        refine sum_le_sum fun p hp => ?_
        obtain ⟨hne, -, -⟩ := hP p hp
        unfold gg ff
        by_cases hv : p.2 = 0
        · have hu : p.1 ≠ 0 := by
            intro hu; exact hne (Prod.ext hu hv)
          simp [hv, hu]
        · have hv' : ((p.2:ℤ):ℝ) ≠ 0 := by exact_mod_cast hv
          have hpos : 0 < ((p.2:ℤ):ℝ)^2 := by positivity
          have h1 : 1 / (((p.1:ℤ):ℝ)^2 + ((p.2:ℤ):ℝ)^2) ≤ (((p.2:ℤ):ℝ)^2)⁻¹ := by
            rw [one_div]
            exact inv_anti₀ hpos (by nlinarith [sq_nonneg ((p.1:ℤ):ℝ)])
          have h2 : 0 ≤ (if p.1 ≠ 0 then (((p.1:ℤ):ℝ)^2)⁻¹ else 0) := by split_ifs <;> positivity
          simp only [hv, ne_eq, not_false_eq_true, if_true]
          simp only [ne_eq] at *
          simp only [hv, not_false_eq_true, if_true] at *
          linarith
    _ ≤ ∑ p ∈ B ×ˢ B, (ff p.2 + ff p.1) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => add_nonneg (ff_nonneg _) (ff_nonneg _))
    _ ≤ 16 * m + 8 := by
        have hT : ∑ v ∈ B, ff v ≤ 4 := Tle m
        rw [sum_product]
        simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
        have hc0 : (0:ℝ) ≤ B.card := by positivity
        rw [hcard] at *
        nlinarith [hT]

noncomputable def XX (m : ℕ) (s : ℝ) (i : Fin (m*m)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[s * (((finProdFinEquiv.symm i).1 : ℕ) : ℝ), s * (((finProdFinEquiv.symm i).2 : ℕ) : ℝ)]

lemma XX_norm_sq (m : ℕ) (s : ℝ) (i j : Fin (m*m)) :
    ‖XX m s i - XX m s j‖ ^ 2 = s ^ 2 * ((((finProdFinEquiv.symm i).1 : ℕ) - (((finProdFinEquiv.symm j).1 : ℕ) : ℝ)) ^ 2 +
      ((((finProdFinEquiv.symm i).2 : ℕ) : ℝ) - (((finProdFinEquiv.symm j).2 : ℕ) : ℝ)) ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, XX]
  ring

lemma inner_le (m : ℕ) (s : ℝ) (hs : 0 < s) (i : Fin (m*m)) :
    ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), (‖XX m s i - XX m s j‖ ^ 2)⁻¹ ≤ (16 * m + 8) / s ^ 2 := by
  set e := (finProdFinEquiv : Fin m × Fin m ≃ Fin (m*m)).symm with he
  let φ : Fin (m*m) → ℤ × ℤ := fun j =>
    ((((e i).1 : ℕ) : ℤ) - (((e j).1 : ℕ) : ℤ), (((e i).2 : ℕ) : ℤ) - (((e j).2 : ℕ) : ℤ))
  have hφ : ∀ j j', φ j = φ j' → j = j' := by
    intro j j' h
    simp only [φ, Prod.mk.injEq] at h
    have h1 : (e j).1 = (e j').1 := Fin.ext (by omega)
    have h2 : (e j).2 = (e j').2 := Fin.ext (by omega)
    exact e.injective (Prod.ext h1 h2)
  have heq : ∀ j ∈ Finset.univ.filter (fun j => j ≠ i),
      (‖XX m s i - XX m s j‖ ^ 2)⁻¹ = (s ^ 2)⁻¹ * gg (φ j) := by
    intro j _
    rw [XX_norm_sq]
    unfold gg
    simp only [φ]
    push_cast
    rw [mul_inv, one_div]
  rw [sum_congr rfl heq, ← mul_sum]
  have hsum : ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), gg (φ j) ≤ 16 * m + 8 := by
    rw [← sum_image (f := gg) (s := Finset.univ.filter (fun j => j ≠ i)) (g := φ)
      (fun a _ b _ h => hφ a b h)]
    apply boxb
    intro p hp
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hp
    have hji : j ≠ i := (mem_filter.1 hj).2
    have h1 := (e i).1.isLt
    have h2 := (e i).2.isLt
    have h3 := (e j).1.isLt
    have h4 := (e j).2.isLt
    refine ⟨?_, ?_, ?_⟩
    · intro h0
      exact hji (hφ j i (by rw [h0]; ext <;> simp [φ]))
    · simp only [φ, mem_Icc]; omega
    · simp only [φ, mem_Icc]; omega
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hsum (by positivity)

end Son356

theorem OMA.solution : type_of% @OMA.S_mo_356802.main := by
  rintro ⟨c, hc, N₀, H⟩
  obtain ⟨m, hm1, hmN, hmc⟩ : ∃ m : ℕ, 1 ≤ m ∧ N₀ ≤ m * m ∧ 48 / c ^ 2 < (m : ℝ) := by
    refine ⟨max (max 1 N₀) (⌈48 / c ^ 2⌉₊ + 1), ?_, ?_, ?_⟩
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · have h1 : N₀ ≤ max (max 1 N₀) (⌈48 / c ^ 2⌉₊ + 1) :=
        le_trans (le_max_right _ _) (le_max_left _ _)
      exact le_trans h1 (Nat.le_mul_self _)
    · have h1 : ⌈48 / c ^ 2⌉₊ + 1 ≤ max (max 1 N₀) (⌈48 / c ^ 2⌉₊ + 1) := le_max_right _ _
      have h2 : (48 / c ^ 2 : ℝ) ≤ ⌈48 / c ^ 2⌉₊ := Nat.le_ceil _
      have h3 := (Nat.cast_le (α := ℝ)).2 h1
      rw [Nat.cast_add, Nat.cast_one] at h3
      linarith
  have hmR : (1:ℝ) ≤ m := by exact_mod_cast hm1
  have hmpos : (0:ℝ) < m := by linarith
  set K : ℝ := 16 * m + 8 with hK
  set s2 : ℝ := K / ((m:ℝ) * m) with hs2
  have hs2pos : 0 < s2 := by positivity
  set s : ℝ := Real.sqrt s2 with hs
  have hspos : 0 < s := Real.sqrt_pos.2 hs2pos
  have hss : s ^ 2 = s2 := Real.sq_sqrt hs2pos.le
  have hinj : Function.Injective (Son356.XX m s) := by
    intro i j h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
    simp [Son356.XX] at h0 h1
    have a1 : ((finProdFinEquiv.symm i).1 : ℕ) = (finProdFinEquiv.symm j).1 := by
      rcases h0 with h0 | h0
      · exact_mod_cast h0
      · exact absurd h0 hspos.ne'
    have a2 : ((finProdFinEquiv.symm i).2 : ℕ) = (finProdFinEquiv.symm j).2 := by
      rcases h1 with h1 | h1
      · exact_mod_cast h1
      · exact absurd h1 hspos.ne'
    exact finProdFinEquiv.symm.injective (Prod.ext (Fin.ext a1) (Fin.ext a2))
  have hF : OMA.S_mo_356802.F (Son356.XX m s) ≤ 1 := by
    unfold OMA.S_mo_356802.F
    have hN : (0:ℝ) < ((m * m : ℕ) : ℝ) := by push_cast; positivity
    have hin : ∀ i : Fin (m*m), ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
        (‖Son356.XX m s i - Son356.XX m s j‖ ^ 2)⁻¹ ≤ ((m * m : ℕ) : ℝ) := by
      intro i
      refine (Son356.inner_le m s hspos i).trans ?_
      rw [hss, hs2, hK]
      push_cast
      exact le_of_eq (by field_simp)
    have := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hin i)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    nlinarith
  have hnorm : OMA.S_mo_356802.confNorm (Son356.XX m s) < c * ((m * m : ℕ) : ℝ) := by
    unfold OMA.S_mo_356802.confNorm
    have hN : (0:ℝ) < c * ((m * m : ℕ) : ℝ) := by push_cast; positivity
    apply (Real.sqrt_lt' hN).2
    have hb : ∀ i : Fin (m*m), ‖Son356.XX m s i‖ ^ 2 ≤ s ^ 2 * (2 * (m:ℝ) ^ 2) := by
      intro i
      have hq1 := (finProdFinEquiv.symm i).1.isLt
      have hq2 := (finProdFinEquiv.symm i).2.isLt
      rw [EuclideanSpace.norm_sq_eq]
      unfold Son356.XX
      generalize finProdFinEquiv.symm i = q at hq1 hq2 ⊢
      simp [Fin.sum_univ_two]
      have h1 : ((q.1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hq1.le
      have h2 : ((q.2 : ℕ) : ℝ) ≤ m := by exact_mod_cast hq2.le
      have h1' : (0:ℝ) ≤ ((q.1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have h2' : (0:ℝ) ≤ ((q.2 : ℕ) : ℝ) := Nat.cast_nonneg _
      have e1 : (s * ((q.1 : ℕ) : ℝ)) ^ 2 ≤ s ^ 2 * (m:ℝ) ^ 2 := by
        rw [mul_pow]; gcongr
      have e2 : (s * ((q.2 : ℕ) : ℝ)) ^ 2 ≤ s ^ 2 * (m:ℝ) ^ 2 := by
        rw [mul_pow]; gcongr
      nlinarith
    have := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    refine this.trans_lt ?_
    rw [hss, hs2, hK]
    push_cast
    have e : (m:ℝ) * m * (K / (m * m) * (2 * m ^ 2)) = 2 * m ^ 2 * K := by
      rw [hK]; field_simp
    rw [hK] at e
    rw [e]
    have hc2 : 48 < c ^ 2 * m := by
      have := (div_lt_iff₀ (by positivity : (0:ℝ) < c ^ 2)).1 hmc
      linarith
    nlinarith [mul_pos hmpos hmpos, pow_pos hmpos 3, mul_pos (pow_pos hmpos 3) (sub_pos.2 hc2)]
  have := H (m * m) hmN (Son356.XX m s) hinj hF
  linarith
