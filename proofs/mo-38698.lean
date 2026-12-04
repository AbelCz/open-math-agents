import OMAStatements.S_mo_38698
import Mathlib

open scoped Matrix.Norms.Frobenius
open Matrix
open scoped ComplexOrder

namespace Fab3

theorem det_le_one {r : ℕ} (G : Matrix (Fin r) (Fin r) ℂ) (hG : G.PosSemidef)
    (ht : (G.trace).re ≤ r) : ‖G.det‖ ≤ 1 := by
  have hH := hG.isHermitian
  rw [hH.det_eq_prod_eigenvalues]
  have htr : G.trace = ∑ i, (hH.eigenvalues i : ℂ) := hH.trace_eq_sum_eigenvalues
  have hnn : ∀ i, 0 ≤ hH.eigenvalues i := hG.eigenvalues_nonneg
  have hsum : ∑ i, hH.eigenvalues i ≤ r := by
    have : (G.trace).re = ∑ i, hH.eigenvalues i := by rw [htr]; simp
    linarith
  have hP : 0 ≤ ∏ i, hH.eigenvalues i := Finset.prod_nonneg fun i _ => hnn i
  rw [norm_prod]
  refine le_of_eq_of_le (Finset.prod_congr rfl fun i _ => ?_ :
    _ = ∏ i, hH.eigenvalues i) ?_
  · simp [abs_of_nonneg (hnn i)]
  rcases Nat.eq_zero_or_pos r with h0 | hpos
  · subst h0; simp
  have hr : (0 : ℝ) < r := by exact_mod_cast hpos
  have key := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ : Fin r => (1 : ℝ) / r)
    (fun i => hH.eigenvalues i) (fun i _ => by positivity)
    (by simp; field_simp) (fun i _ => hnn i)
  rw [Real.finsetProd_rpow _ _ (fun i _ => hnn i), ← Finset.mul_sum] at key
  have h1 : (∏ i, hH.eigenvalues i) ^ ((1 : ℝ) / r) ≤ 1 := by
    refine key.trans ?_
    rw [div_mul_eq_mul_div, one_mul, div_le_one hr]; exact hsum
  by_contra hcon
  push Not at hcon
  have := Real.one_lt_rpow hcon (by positivity : (0 : ℝ) < 1 / r)
  linarith

theorem alt_reduce {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [AddCommGroup F] [Module ℂ F] {r : ℕ} (f : E [⋀^Fin r]→ₗ[ℂ] F) (v : Fin r → E)
    (hv : ∀ i, ‖v i‖ ≤ 1) :
    f v = 0 ∨ ∃ (u : Fin r → E) (c : ℂ), Orthonormal ℂ u ∧ ‖c‖ ≤ 1 ∧
      ∀ φ : F →ₗ[ℂ] ℂ, φ (f v) = c * φ (f u) := by
  by_cases hli : LinearIndependent ℂ v
  swap
  · exact Or.inl (f.map_linearDependent v hli)
  right
  set V := Submodule.span ℂ (Set.range v) with hV
  have hfr : Module.finrank ℂ V = r := by
    rw [finrank_span_eq_card hli]; simp
  haveI : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  let ob : OrthonormalBasis (Fin r) ℂ V := (stdOrthonormalBasis ℂ V).reindex (finCongr hfr)
  let v' : Fin r → V := fun i => ⟨v i, Submodule.subset_span (Set.mem_range_self i)⟩
  refine ⟨fun j => (ob j : E), ob.toBasis.det v', ?_, ?_, ?_⟩
  · exact ob.orthonormal.comp_linearIsometry V.subtypeₗᵢ
  · rw [Module.Basis.det_apply]
    set M := ob.toBasis.toMatrix v' with hM
    have hMe : ∀ j i, M j i = inner ℂ (ob j) (v' i) := by
      intro j i
      rw [hM, Module.Basis.toMatrix_apply, ob.coe_toBasis_repr_apply, ob.repr_apply_apply]
    have hG : (Mᴴ * M).PosSemidef := posSemidef_conjTranspose_mul_self M
    have htr : ((Mᴴ * M).trace).re ≤ r := by
      have : (Mᴴ * M).trace = ∑ i, ((‖v' i‖ ^ 2 : ℝ) : ℂ) := by
        rw [Matrix.trace]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.diag_apply, Matrix.mul_apply, ← ob.sum_sq_norm_inner_right (v' i)]
        push_cast
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.conjTranspose_apply, hMe]; exact RCLike.conj_mul _
      rw [this, ← Complex.ofReal_sum, Complex.ofReal_re]
      calc ∑ i, ‖v' i‖ ^ 2 ≤ ∑ i : Fin r, (1 : ℝ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h1 : ‖v' i‖ ≤ 1 := hv i
            have h0 := norm_nonneg (v' i)
            nlinarith
        _ = r := by simp
    have h := det_le_one _ hG htr
    rw [det_mul, det_conjTranspose, norm_mul, norm_star] at h
    have h0 := norm_nonneg M.det
    nlinarith
  · intro φ
    have h := AlternatingMap.eq_smul_basis_det ob.toBasis
      (φ.compAlternatingMap (f.compLinearMap V.subtype))
    have h2 := DFunLike.congr_fun h v'
    simp only [AlternatingMap.smul_apply, smul_eq_mul] at h2
    rw [mul_comm]
    exact h2

theorem frob_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ‖A‖ ^ 2 = ∑ a, ∑ b, ‖A a b‖ ^ 2 := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp only [Real.rpow_two]

theorem cs2 {n : ℕ} (f g : Fin n → Fin n → ℝ) :
    (∑ a, ∑ b, f a b * g a b) ^ 2 ≤ (∑ a, ∑ b, f a b ^ 2) * (∑ a, ∑ b, g a b ^ 2) := by
  have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin n))
    (fun p => f p.1 p.2) (fun p => g p.1 p.2)
  simpa [Fintype.sum_prod_type] using this

theorem cs2c {n : ℕ} (Z K : Fin n → Fin n → ℂ) :
    ‖∑ a, ∑ b, Z a b * K a b‖ ^ 2 ≤
      (∑ a, ∑ b, ‖Z a b‖ ^ 2) * (∑ a, ∑ b, ‖K a b‖ ^ 2) := by
  have h1 : ‖∑ a, ∑ b, Z a b * K a b‖ ≤ ∑ a, ∑ b, ‖Z a b‖ * ‖K a b‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [norm_mul]
  have h2 := cs2 (fun a b => ‖Z a b‖) (fun a b => ‖K a b‖)
  have h0 := norm_nonneg (∑ a, ∑ b, Z a b * K a b)
  calc ‖∑ a, ∑ b, Z a b * K a b‖ ^ 2 ≤ (∑ a, ∑ b, ‖Z a b‖ * ‖K a b‖) ^ 2 := by gcongr
    _ ≤ _ := h2

theorem kern {ι : Type*} [Fintype ι] {r : ℕ} (x : Fin r → ι → ℂ)
    (hx : ∀ j k, ∑ p, star (x j p) * x k p = if j = k then 1 else 0) :
    ∑ p, ∑ q, ‖∑ j, star (x j p) * x j q‖ ^ 2 = r := by
  have hc : ((∑ p, ∑ q, ‖∑ j, star (x j p) * x j q‖ ^ 2 : ℝ) : ℂ) = (r : ℂ) := by
    push_cast
    have e1 : ∀ p q, ((‖∑ j, star (x j p) * x j q‖ : ℝ) : ℂ) ^ 2 =
        ∑ j, ∑ k, (star (x j p) * x k p) * (star (x k q) * x j q) := by
      intro p q
      rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      simp only [map_mul, RCLike.star_def, RCLike.conj_conj]
      ring
    simp_rw [e1]
    have e2 : ∀ j k : Fin r, (if j = k then (1 : ℂ) else 0) * (if k = j then 1 else 0) =
        if j = k then 1 else 0 := by
      intro j k
      by_cases h : j = k
      · subst h; simp
      · have h' : ¬ k = j := fun e => h e.symm
        simp [h, h']
    calc ∑ p, ∑ q, ∑ j, ∑ k, (star (x j p) * x k p) * (star (x k q) * x j q)
        = ∑ p, ∑ j, ∑ q, ∑ k, (star (x j p) * x k p) * (star (x k q) * x j q) :=
          Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ = ∑ j, ∑ p, ∑ q, ∑ k, (star (x j p) * x k p) * (star (x k q) * x j q) :=
          Finset.sum_comm
      _ = ∑ j, ∑ p, ∑ k, ∑ q, (star (x j p) * x k p) * (star (x k q) * x j q) :=
          Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ = ∑ j, ∑ k, ∑ p, ∑ q, (star (x j p) * x k p) * (star (x k q) * x j q) :=
          Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ j, ∑ k, (∑ p, star (x j p) * x k p) * (∑ q, star (x k q) * x j q) := by
          simp_rw [Finset.sum_mul_sum]
      _ = ∑ j : Fin r, ∑ k : Fin r, (if j = k then (1 : ℂ) else 0) := by
          simp_rw [hx, e2]
      _ = r := by simp
  exact_mod_cast hc

theorem unit_norm {n r : ℕ} (B : Fin r → Matrix (Fin n) (Fin n) ℂ)
    (hB : ∀ j k, ∑ a, ∑ b, star (B j a b) * B k a b = if j = k then 1 else 0) (j : Fin r) :
    ‖B j‖ = 1 := by
  have h : ((‖B j‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [frob_sq]; push_cast
    have := hB j j
    simp only [if_true] at this
    rw [← this]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      (RCLike.conj_mul _).symm
  have h2 : ‖B j‖ ^ 2 = 1 := by exact_mod_cast h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h2

theorem phi_bound {n r : ℕ} (B : Fin r → Matrix (Fin n) (Fin n) ℂ)
    (hB : ∀ j k, ∑ a, ∑ b, star (B j a b) * B k a b = if j = k then 1 else 0)
    (Z : Matrix (Fin n) (Fin n) ℂ) :
    ‖∑ j, (B j)ᴴ * Z * B j‖ ^ 2 ≤ r * ‖Z‖ ^ 2 := by
  have hk := kern (ι := Fin n × Fin n) (fun j p => B j p.1 p.2)
    (by intro j k; simpa [Fintype.sum_prod_type] using hB j k)
  simp only [Fintype.sum_prod_type] at hk
  rw [frob_sq, frob_sq]
  have entry : ∀ c d, (∑ j, (B j)ᴴ * Z * B j) c d =
      ∑ a, ∑ b, Z a b * ∑ j, star (B j a c) * B j b d := by
    intro c d
    have e0 : (∑ j, (B j)ᴴ * Z * B j) c d =
        ∑ j, ∑ b, ∑ a, star (B j a c) * Z a b * B j b d := by
      simp [Matrix.sum_apply, Matrix.mul_apply, Finset.sum_mul]
    rw [e0]
    calc ∑ j, ∑ b, ∑ a, star (B j a c) * Z a b * B j b d
        = ∑ b, ∑ j, ∑ a, star (B j a c) * Z a b * B j b d := Finset.sum_comm
      _ = ∑ b, ∑ a, ∑ j, star (B j a c) * Z a b * B j b d :=
          Finset.sum_congr rfl fun b _ => Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ j, star (B j a c) * Z a b * B j b d := Finset.sum_comm
      _ = ∑ a, ∑ b, Z a b * ∑ j, star (B j a c) * B j b d := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
  calc ∑ c, ∑ d, ‖(∑ j, (B j)ᴴ * Z * B j) c d‖ ^ 2
      = ∑ c, ∑ d, ‖∑ a, ∑ b, Z a b * ∑ j, star (B j a c) * B j b d‖ ^ 2 := by
        simp_rw [entry]
    _ ≤ ∑ c, ∑ d, (∑ a, ∑ b, ‖Z a b‖ ^ 2) *
          (∑ a, ∑ b, ‖∑ j, star (B j a c) * B j b d‖ ^ 2) :=
        Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ =>
          cs2c (fun a b => Z a b) (fun a b => ∑ j, star (B j a c) * B j b d)
    _ = (∑ a, ∑ b, ‖Z a b‖ ^ 2) *
          ∑ c, ∑ d, ∑ a, ∑ b, ‖∑ j, star (B j a c) * B j b d‖ ^ 2 := by
        simp_rw [Finset.mul_sum]
    _ = (∑ a, ∑ b, ‖Z a b‖ ^ 2) *
          ∑ a, ∑ c, ∑ b, ∑ d, ‖∑ j, star (B j a c) * B j b d‖ ^ 2 := by
        congr 1
        calc ∑ c, ∑ d, ∑ a, ∑ b, ‖∑ j, star (B j a c) * B j b d‖ ^ 2
            = ∑ c, ∑ a, ∑ d, ∑ b, ‖∑ j, star (B j a c) * B j b d‖ ^ 2 :=
              Finset.sum_congr rfl fun c _ => Finset.sum_comm
          _ = ∑ a, ∑ c, ∑ d, ∑ b, ‖∑ j, star (B j a c) * B j b d‖ ^ 2 := Finset.sum_comm
          _ = ∑ a, ∑ c, ∑ b, ∑ d, ‖∑ j, star (B j a c) * B j b d‖ ^ 2 :=
              Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = r * ∑ a, ∑ b, ‖Z a b‖ ^ 2 := by rw [hk, mul_comm]

theorem frob_tr {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    ((‖M‖ : ℝ) : ℂ) ^ 2 = (Mᴴ * M).trace := by
  have h : ((‖M‖ ^ 2 : ℝ) : ℂ) = (Mᴴ * M).trace := by
    rw [frob_sq, Matrix.trace]; push_cast
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.conjTranspose_apply]; exact (RCLike.conj_mul _).symm
  rw [← h]; push_cast; rfl

theorem tr_cs {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℂ) : ‖(M * N).trace‖ ≤ ‖M‖ * ‖N‖ := by
  have h : (M * N).trace = ∑ a, ∑ b, M a b * N b a := by
    simp [Matrix.trace, Matrix.mul_apply]
  have h2 := cs2c (fun a b => M a b) (fun a b => N b a)
  rw [← h] at h2
  have hN : ∑ a, ∑ b, ‖N b a‖ ^ 2 = ‖N‖ ^ 2 := by rw [frob_sq, Finset.sum_comm]
  rw [← frob_sq, hN, ← mul_pow] at h2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h2

theorem two_step {n r : ℕ} (B : Fin r → Matrix (Fin n) (Fin n) ℂ)
    (hB : ∀ j k, ∑ a, ∑ b, star (B j a b) * B k a b = if j = k then 1 else 0)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    ∑ j, ∑ k, ‖X * B j * B k‖ ^ 2 ≤ Real.sqrt r ^ 3 * ‖X‖ ^ 2 := by
  have hc : ((∑ j, ∑ k, ‖X * B j * B k‖ ^ 2 : ℝ) : ℂ) =
      ((∑ j, (B j)ᴴ * (Xᴴ * X) * B j) * (∑ k, B k * (B k)ᴴ)).trace := by
    push_cast
    simp_rw [frob_tr]
    simp only [Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hnn : 0 ≤ ∑ j, ∑ k, ‖X * B j * B k‖ ^ 2 :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => by positivity
  have hS : ∑ j, ∑ k, ‖X * B j * B k‖ ^ 2 =
      ‖((∑ j, (B j)ᴴ * (Xᴴ * X) * B j) * (∑ k, B k * (B k)ᴴ)).trace‖ := by
    rw [← hc, Complex.norm_real, Real.norm_of_nonneg hnn]
  rw [hS]
  refine (tr_cs _ _).trans ?_
  have hs0 : 0 ≤ Real.sqrt r := Real.sqrt_nonneg _
  have hss : Real.sqrt r ^ 2 = r := Real.sq_sqrt (Nat.cast_nonneg r)
  have hZ : ‖Xᴴ * X‖ ≤ ‖X‖ ^ 2 := by
    have := frobenius_norm_mul Xᴴ X
    rw [frobenius_norm_conjTranspose] at this
    nlinarith
  have hΦ : ‖∑ j, (B j)ᴴ * (Xᴴ * X) * B j‖ ≤ Real.sqrt r * ‖X‖ ^ 2 := by
    have h1 := phi_bound B hB (Xᴴ * X)
    have h2 : ‖∑ j, (B j)ᴴ * (Xᴴ * X) * B j‖ ^ 2 ≤ (Real.sqrt r * ‖X‖ ^ 2) ^ 2 := by
      rw [mul_pow, hss]
      refine h1.trans ?_
      have : ‖Xᴴ * X‖ ^ 2 ≤ (‖X‖ ^ 2) ^ 2 := by
        have h0 := norm_nonneg (Xᴴ * X)
        gcongr
      nlinarith [Nat.cast_nonneg (α := ℝ) r]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h2
  have hP : ‖∑ k, B k * (B k)ᴴ‖ ≤ r := by
    calc ‖∑ k, B k * (B k)ᴴ‖ ≤ ∑ k : Fin r, (1 : ℝ) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
          have := frobenius_norm_mul (B k) (B k)ᴴ
          rw [frobenius_norm_conjTranspose, unit_norm B hB k, mul_one] at this
          exact this
      _ = r := by simp
  calc ‖∑ j, (B j)ᴴ * (Xᴴ * X) * B j‖ * ‖∑ k, B k * (B k)ᴴ‖
      ≤ (Real.sqrt r * ‖X‖ ^ 2) * r := by gcongr
    _ = Real.sqrt r ^ 3 * ‖X‖ ^ 2 := by
        nth_rewrite 2 [← hss]; ring

noncomputable def pr {n r m : ℕ} (B : Fin r → Matrix (Fin n) (Fin n) ℂ) (w : Fin m → Fin r) :
    Matrix (Fin n) (Fin n) ℂ :=
  (List.ofFn fun i => B (w i)).prod

theorem pr_cons {n r m : ℕ} (B : Fin r → Matrix (Fin n) (Fin n) ℂ) (j : Fin r)
    (w : Fin m → Fin r) : pr B (Fin.cons j w : Fin (m + 1) → Fin r) = B j * pr B w := by
  simp [pr, List.ofFn_succ]

noncomputable def W {n r : ℕ} (B : Fin r → Matrix (Fin n) (Fin n) ℂ) (m : ℕ)
    (X : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ∑ w : Fin m → Fin r, ‖X * pr B w‖ ^ 2

theorem W_zero {n r : ℕ} (B : Fin r → Matrix (Fin n) (Fin n) ℂ)
    (X : Matrix (Fin n) (Fin n) ℂ) : W B 0 X = ‖X‖ ^ 2 := by
  simp [W, pr]

theorem W_succ {n r : ℕ} (B : Fin r → Matrix (Fin n) (Fin n) ℂ) (m : ℕ)
    (X : Matrix (Fin n) (Fin n) ℂ) : W B (m + 1) X = ∑ j, W B m (X * B j) := by
  unfold W
  rw [← (Fin.consEquiv fun _ : Fin (m + 1) => Fin r).sum_comp
    (fun w => ‖X * pr B w‖ ^ 2), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun w _ => ?_
  show ‖X * pr B (Fin.cons j w : Fin (m + 1) → Fin r)‖ ^ 2 = ‖X * B j * pr B w‖ ^ 2
  rw [pr_cons, Matrix.mul_assoc]

theorem W_bound {n r : ℕ} (B : Fin r → Matrix (Fin n) (Fin n) ℂ)
    (hB : ∀ j k, ∑ a, ∑ b, star (B j a b) * B k a b = if j = k then 1 else 0)
    (hr : 1 ≤ r) : ∀ (m : ℕ) (X : Matrix (Fin n) (Fin n) ℂ),
      W B m X ≤ r * (Real.sqrt r ^ 3) ^ (m / 2) * ‖X‖ ^ 2 := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  intro m
  induction m using Nat.twoStepInduction with
  | zero =>
    intro X
    rw [W_zero]
    have := sq_nonneg ‖X‖
    simp only [Nat.zero_div, pow_zero, mul_one]
    nlinarith
  | one =>
    intro X
    rw [W_succ]
    simp only [W_zero]
    have h12 : 1 / 2 = 0 := by norm_num
    rw [h12, pow_zero, mul_one]
    calc ∑ j, ‖X * B j‖ ^ 2 ≤ ∑ j : Fin r, ‖X‖ ^ 2 := Finset.sum_le_sum fun j _ => by
          have := frobenius_norm_mul X (B j)
          rw [unit_norm B hB j, mul_one] at this
          have h0 := norm_nonneg (X * B j)
          gcongr
      _ = r * ‖X‖ ^ 2 := by simp
  | more m ih0 ih1 =>
    intro X
    rw [W_succ]
    simp_rw [W_succ]
    calc ∑ j, ∑ k, W B m (X * B j * B k)
        ≤ ∑ j, ∑ k, r * (Real.sqrt r ^ 3) ^ (m / 2) * ‖X * B j * B k‖ ^ 2 :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ih0 _
      _ = r * (Real.sqrt r ^ 3) ^ (m / 2) * ∑ j, ∑ k, ‖X * B j * B k‖ ^ 2 := by
          simp_rw [Finset.mul_sum]
      _ ≤ r * (Real.sqrt r ^ 3) ^ (m / 2) * (Real.sqrt r ^ 3 * ‖X‖ ^ 2) := by
          have := two_step B hB X
          gcongr
      _ = r * (Real.sqrt r ^ 3) ^ ((m + 2) / 2) * ‖X‖ ^ 2 := by
          rw [Nat.add_div_right m (by norm_num), pow_succ]; ring

theorem ortho_bound {n r : ℕ} (B : Fin r → Matrix (Fin n) (Fin n) ℂ)
    (hB : ∀ j k, ∑ a, ∑ b, star (B j a b) * B k a b = if j = k then 1 else 0)
    (hr : 1 ≤ r) :
    ‖OMA.S_mo_38698.normalizedStandard B‖ ^ 2 * r.factorial ≤
      (r : ℝ) ^ 2 * (Real.sqrt r ^ 3) ^ ((r - 1) / 2) := by
  have hT : ∑ w : Fin r → Fin r, ‖pr B w‖ ^ 2 ≤
      (r : ℝ) ^ 2 * (Real.sqrt r ^ 3) ^ ((r - 1) / 2) := by
    obtain ⟨m, hm⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
    have e : ∑ w : Fin r → Fin r, ‖pr B w‖ ^ 2 = ∑ j, W B (r - 1) (B j) := by
      subst hm
      have : ∑ w : Fin (m + 1) → Fin (m + 1), ‖pr B w‖ ^ 2 = W B (m + 1) 1 := by simp [W]
      rw [this, W_succ]; simp
    rw [e]
    calc ∑ j, W B (r - 1) (B j) ≤ ∑ j : Fin r, (r : ℝ) * (Real.sqrt r ^ 3) ^ ((r - 1) / 2) :=
          Finset.sum_le_sum fun j _ => by
            have := W_bound B hB hr (r - 1) (B j)
            rwa [unit_norm B hB j, one_pow, mul_one] at this
      _ = _ := by simp; ring
  have hS : ‖∑ σ : Equiv.Perm (Fin r), ((Equiv.Perm.sign σ : ℤ) : ℂ) • pr B σ‖ ^ 2 ≤
      r.factorial * ∑ w : Fin r → Fin r, ‖pr B w‖ ^ 2 := by
    have h1 : ‖∑ σ : Equiv.Perm (Fin r), ((Equiv.Perm.sign σ : ℤ) : ℂ) • pr B σ‖ ≤
        ∑ σ : Equiv.Perm (Fin r), ‖pr B σ‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
      rw [norm_smul]
      have : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [this, one_mul]
    have h2 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Equiv.Perm (Fin r))))
      (f := fun σ => ‖pr B σ‖)
    have h3 : ∑ σ : Equiv.Perm (Fin r), ‖pr B σ‖ ^ 2 ≤ ∑ w : Fin r → Fin r, ‖pr B w‖ ^ 2 := by
      have := Finset.sum_image (s := (Finset.univ : Finset (Equiv.Perm (Fin r))))
        (g := fun σ : Equiv.Perm (Fin r) => (σ : Fin r → Fin r))
        (f := fun w => ‖pr B w‖ ^ 2) (fun a _ b _ h => DFunLike.coe_injective h)
      rw [← this]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => by positivity)
    have hcard : (Finset.univ : Finset (Equiv.Perm (Fin r))).card = r.factorial := by
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    rw [hcard] at h2
    have h0 := norm_nonneg (∑ σ : Equiv.Perm (Fin r), ((Equiv.Perm.sign σ : ℤ) : ℂ) • pr B σ)
    calc _ ≤ (∑ σ : Equiv.Perm (Fin r), ‖pr B σ‖) ^ 2 := by gcongr
      _ ≤ r.factorial * ∑ σ : Equiv.Perm (Fin r), ‖pr B σ‖ ^ 2 := h2
      _ ≤ _ := by gcongr
  have hN : ‖OMA.S_mo_38698.normalizedStandard B‖ = (r.factorial : ℝ)⁻¹ *
      ‖∑ σ : Equiv.Perm (Fin r), ((Equiv.Perm.sign σ : ℤ) : ℂ) • pr B σ‖ := by
    unfold OMA.S_mo_38698.normalizedStandard
    rw [norm_smul]
    simp [pr]
  rw [hN, mul_pow]
  have hf : (0 : ℝ) < r.factorial := by positivity
  calc ((r.factorial : ℝ)⁻¹) ^ 2 *
        ‖∑ σ : Equiv.Perm (Fin r), ((Equiv.Perm.sign σ : ℤ) : ℂ) • pr B σ‖ ^ 2 * r.factorial
      ≤ ((r.factorial : ℝ)⁻¹) ^ 2 *
        (r.factorial * ((r : ℝ) ^ 2 * (Real.sqrt r ^ 3) ^ ((r - 1) / 2))) * r.factorial := by
        gcongr
        exact hS.trans (by gcongr)
    _ = (r : ℝ) ^ 2 * (Real.sqrt r ^ 3) ^ ((r - 1) / 2) := by field_simp

noncomputable def unvec (n : ℕ) :
    EuclideanSpace ℂ (Fin n × Fin n) →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ where
  toFun x := Matrix.of fun a b => x (a, b)
  map_add' x y := by ext a b; simp
  map_smul' c x := by ext a b; simp

noncomputable def vec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    EuclideanSpace ℂ (Fin n × Fin n) :=
  WithLp.toLp 2 fun p => A p.1 p.2

theorem unvec_vec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : unvec n (vec A) = A := by
  ext a b; simp [unvec, vec]

theorem norm_vec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : ‖vec A‖ = ‖A‖ := by
  have h : ‖vec A‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, frob_sq, Fintype.sum_prod_type]; rfl
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

noncomputable def altf (n r : ℕ) :
    EuclideanSpace ℂ (Fin n × Fin n) [⋀^Fin r]→ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
  (((r.factorial : ℂ)⁻¹) • MultilinearMap.alternatization
    (MultilinearMap.mkPiAlgebraFin ℂ r (Matrix (Fin n) (Fin n) ℂ))).compLinearMap (unvec n)

theorem altf_apply {n r : ℕ} (x : Fin r → EuclideanSpace ℂ (Fin n × Fin n)) :
    altf n r x = OMA.S_mo_38698.normalizedStandard (fun i => unvec n (x i)) := by
  unfold altf OMA.S_mo_38698.normalizedStandard
  simp only [AlternatingMap.compLinearMap_apply, AlternatingMap.smul_apply,
    MultilinearMap.alternatization_apply, MultilinearMap.domDomCongr_apply,
    MultilinearMap.mkPiAlgebraFin_apply]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ]

theorem reduce {n r : ℕ} (A : Fin r → Matrix (Fin n) (Fin n) ℂ) (hA : ∀ i, ‖A i‖ ≤ 1) :
    OMA.S_mo_38698.normalizedStandard A = 0 ∨ ∃ B : Fin r → Matrix (Fin n) (Fin n) ℂ,
      (∀ j k, ∑ a, ∑ b, star (B j a b) * B k a b = if j = k then 1 else 0) ∧
      ‖OMA.S_mo_38698.normalizedStandard A‖ ≤ ‖OMA.S_mo_38698.normalizedStandard B‖ := by
  have hA' : OMA.S_mo_38698.normalizedStandard A = altf n r (fun i => vec (A i)) := by
    rw [altf_apply]; simp only [unvec_vec]
  rcases alt_reduce (altf n r) (fun i => vec (A i))
    (fun i => by rw [norm_vec]; exact hA i) with h | ⟨u, c, hu, hc, hφ⟩
  · left; rw [hA', h]
  · right
    refine ⟨fun j => unvec n (u j), ?_, ?_⟩
    · intro j k
      have := (orthonormal_iff_ite.mp hu) j k
      rw [← this]
      simp [unvec, PiLp.inner_apply, Fintype.sum_prod_type, mul_comm]
    · have he : OMA.S_mo_38698.normalizedStandard A =
          c • OMA.S_mo_38698.normalizedStandard (fun j => unvec n (u j)) := by
        rw [hA', ← altf_apply]
        ext a b
        have := hφ (Matrix.entryLinearMap ℂ ℂ a b)
        simpa using this
      rw [he, norm_smul]
      have := norm_nonneg (OMA.S_mo_38698.normalizedStandard fun j => unvec n (u j))
      nlinarith

theorem final_bound {r : ℕ} (hr : 1 ≤ r) (ε : ℝ) (hε : 0 < ε)
    (hrD : (16 * Real.exp 2 / ε ^ 4) ^ 2 ≤ r) (a : ℝ) (ha : 0 ≤ a)
    (h : a ^ 2 * r.factorial ≤ (r : ℝ) ^ 2 * (Real.sqrt r ^ 3) ^ ((r - 1) / 2)) :
    a ≤ ε ^ r := by
  set s := Real.sqrt r with hs
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hss : s ^ 2 = r := Real.sq_sqrt hrpos.le
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : 1 ≤ s := by nlinarith
  have hspos : 0 < s := by linarith
  have hD0 : 0 ≤ 16 * Real.exp 2 / ε ^ 4 := by positivity
  have hsD : 16 * Real.exp 2 / ε ^ 4 ≤ s :=
    (pow_le_pow_iff_left₀ hD0 hs0 two_ne_zero).mp (by rw [hss]; exact hrD)
  have hsD' : 16 * Real.exp 2 ≤ ε ^ 4 * s := by
    rw [div_le_iff₀ (by positivity)] at hsD; linarith
  have hc : ((s ^ 3) ^ ((r - 1) / 2)) ^ 2 ≤ (r : ℝ) ^ r * s ^ r := by
    rw [← pow_mul, ← pow_mul]
    have h3 : 3 * ((r - 1) / 2 * 2) ≤ 3 * r := by omega
    calc s ^ (3 * ((r - 1) / 2 * 2)) ≤ s ^ (3 * r) := pow_le_pow_right₀ hs1 h3
      _ = (r : ℝ) ^ r * s ^ r := by rw [← hss, ← pow_mul, ← pow_add]; congr 1; ring
  have hf : (0 : ℝ) < r.factorial := by positivity
  have hexp : (r : ℝ) ^ r ≤ Real.exp r * r.factorial := by
    have := Real.pow_div_factorial_le_exp (x := (r : ℝ)) hrpos.le r
    rwa [div_le_iff₀ hf] at this
  have h4 : a ^ 4 * (r.factorial : ℝ) ^ 2 ≤ (r : ℝ) ^ 4 * ((r : ℝ) ^ r * s ^ r) := by
    have h0 : 0 ≤ a ^ 2 * r.factorial := by positivity
    calc a ^ 4 * (r.factorial : ℝ) ^ 2 = (a ^ 2 * r.factorial) ^ 2 := by ring
      _ ≤ ((r : ℝ) ^ 2 * (s ^ 3) ^ ((r - 1) / 2)) ^ 2 := by gcongr
      _ = (r : ℝ) ^ 4 * ((s ^ 3) ^ ((r - 1) / 2)) ^ 2 := by ring
      _ ≤ _ := by gcongr
  have h5 : a ^ 4 * (r : ℝ) ^ r * (r : ℝ) ^ r ≤
      Real.exp r ^ 2 * ((r : ℝ) ^ 4 * ((r : ℝ) ^ r * s ^ r)) := by
    calc a ^ 4 * (r : ℝ) ^ r * (r : ℝ) ^ r = a ^ 4 * ((r : ℝ) ^ r) ^ 2 := by ring
      _ ≤ a ^ 4 * (Real.exp r * r.factorial) ^ 2 := by gcongr
      _ = Real.exp r ^ 2 * (a ^ 4 * (r.factorial : ℝ) ^ 2) := by ring
      _ ≤ _ := by gcongr
  have h6 : a ^ 4 * s ^ r ≤ Real.exp r ^ 2 * (r : ℝ) ^ 4 := by
    have hrr : (r : ℝ) ^ r = s ^ r * s ^ r := by rw [← mul_pow, ← sq, hss]
    have hpos : (0 : ℝ) < (r : ℝ) ^ r * s ^ r := by positivity
    have : (a ^ 4 * s ^ r) * ((r : ℝ) ^ r * s ^ r) ≤
        (Real.exp r ^ 2 * (r : ℝ) ^ 4) * ((r : ℝ) ^ r * s ^ r) := by
      calc (a ^ 4 * s ^ r) * ((r : ℝ) ^ r * s ^ r) = a ^ 4 * (r : ℝ) ^ r * (s ^ r * s ^ r) := by
            ring
        _ = a ^ 4 * (r : ℝ) ^ r * (r : ℝ) ^ r := by rw [← hrr]
        _ ≤ _ := h5
        _ = _ := by ring
    exact le_of_mul_le_mul_right this hpos
  have h7 : Real.exp r ^ 2 * (r : ℝ) ^ 4 ≤ (ε ^ 4 * s) ^ r := by
    have e1 : Real.exp r ^ 2 = (Real.exp 2) ^ r := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    have e2 : (r : ℝ) ^ 4 ≤ 16 ^ r := by
      have h2 : (r : ℝ) ≤ 2 ^ r := by exact_mod_cast (Nat.lt_two_pow_self (n := r)).le
      calc (r : ℝ) ^ 4 ≤ ((2 : ℝ) ^ r) ^ 4 := by gcongr
        _ = 16 ^ r := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    calc Real.exp r ^ 2 * (r : ℝ) ^ 4 ≤ (Real.exp 2) ^ r * 16 ^ r := by rw [e1]; gcongr
      _ = (16 * Real.exp 2) ^ r := by rw [mul_pow]; ring
      _ ≤ (ε ^ 4 * s) ^ r := by gcongr
  have h8 : a ^ 4 ≤ (ε ^ r) ^ 4 := by
    have : a ^ 4 * s ^ r ≤ (ε ^ r) ^ 4 * s ^ r := by
      calc a ^ 4 * s ^ r ≤ (ε ^ 4 * s) ^ r := h6.trans h7
        _ = (ε ^ r) ^ 4 * s ^ r := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 4 r]
    exact le_of_mul_le_mul_right this (by positivity)
  exact (pow_le_pow_iff_left₀ ha (by positivity) (by norm_num)).mp h8

end Fab3

theorem OMA.solution : type_of% @OMA.S_mo_38698.main := by
  intro ε hε
  refine ⟨⌈(16 * Real.exp 2 / ε ^ 4) ^ 2⌉₊ + 1, fun r hr n A hA => ?_⟩
  have hr1 : 1 ≤ r := by omega
  have hrD : (16 * Real.exp 2 / ε ^ 4) ^ 2 ≤ r := by
    have h1 := Nat.le_ceil ((16 * Real.exp 2 / ε ^ 4) ^ 2)
    have h2 : ((⌈(16 * Real.exp 2 / ε ^ 4) ^ 2⌉₊ : ℕ) : ℝ) ≤ r := by
      exact_mod_cast (by omega : ⌈(16 * Real.exp 2 / ε ^ 4) ^ 2⌉₊ ≤ r)
    linarith
  rcases Fab3.reduce A hA with h | ⟨B, hB, hAB⟩
  · rw [h, norm_zero]; positivity
  · exact hAB.trans (Fab3.final_bound hr1 ε hε hrD _ (norm_nonneg _)
      (Fab3.ortho_bound B hB hr1))
