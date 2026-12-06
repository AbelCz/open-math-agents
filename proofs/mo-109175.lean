import OMAStatements.S_mo_109175
import Mathlib

open Matrix OMA.S_mo_109175

theorem son18_schur_aux {d : ℕ} (B X : Block d) (n : ℕ) :
    (firstRow B n)ᵀ * X * firstRow B n =
      match n with
      | 0 => 0
      | _ + 1 => fromBlocks (Bᵀ * X * B) 0 0 0 := by
  cases n with
  | zero =>
    ext i; exact i.elim0
  | succ m =>
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [firstRow, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromCols, Matrix.transpose_apply,
        Matrix.fromBlocks]

theorem son18_complement {d : ℕ} (A B D : Block d) (n : ℕ) :
    tridiag A B n A - (firstRow B n)ᵀ * D * firstRow B n = tridiag A B n (A - Bᵀ * D * B) := by
  rw [son18_schur_aux]
  cases n with
  | zero => ext i; exact i.elim0
  | succ m =>
    simp only [tridiag]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.fromBlocks]

theorem son18_step {d : ℕ} (A B D : Block d) (n : ℕ) (hD : IsUnit D.det) :
    (tridiag A B (n + 1) D).det = D.det * (tridiag A B n (A - Bᵀ * D⁻¹ * B)).det := by
  letI := D.invertibleOfIsUnitDet hD
  simp only [tridiag]
  rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv, son18_complement]

def Son18Good {d : ℕ} (A B : Block d) : ℕ → Block d → Prop
  | 0, _ => True
  | n + 1, D => IsUnit D.det ∧ Son18Good A B n (A - Bᵀ * D⁻¹ * B)

theorem son18_det_eq {d : ℕ} (A B : Block d) (n : ℕ) :
    ∀ D, Son18Good A B n D → (tridiag A B n D).det = sweep A B n D := by
  induction n with
  | zero => intro D _; simp [tridiag, sweep]
  | succ n ih =>
    intro D ⟨hD, hq⟩
    rw [son18_step A B D n hD, ih _ hq]
    rfl

theorem son18_good_next {d : ℕ} (A B : Block d) (n : ℕ) :
    ∀ D, Son18Good A B n D → (tridiag A B (n + 1) D).det ≠ 0 → Son18Good A B (n + 1) D := by
  induction n with
  | zero =>
    intro D _ h
    refine ⟨?_, trivial⟩
    have : (tridiag A B 1 D).det = D.det := by
      simp [tridiag, firstRow, det_fromBlocks_zero₂₁]
    rw [this] at h
    exact isUnit_iff_ne_zero.2 h
  | succ n ih =>
    intro D ⟨hD, hq⟩ h
    refine ⟨hD, ih _ hq ?_⟩
    rw [son18_step A B D (n + 1) hD] at h
    exact right_ne_zero_of_mul h

theorem son18_scalar {d : ℕ} (A B : Block d) (t : ℝ) (n : ℕ) :
    ∀ D, scalar (Blocks d n) t - tridiag A B n D =
      tridiag (scalar (Fin d) t - A) (-B) n (scalar (Fin d) t - D) := by
  induction n with
  | zero => intro D; ext i; exact i.elim0
  | succ n ih =>
    intro D
    have hr : firstRow (-B) n = - firstRow B n := by
      cases n with
      | zero => ext i j; exact j.elim0
      | succ m => ext i j; rcases j with j | j <;> simp [firstRow, Matrix.fromCols]
    simp only [tridiag]
    rw [hr, ← ih A]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.fromBlocks, Matrix.scalar_apply, Matrix.diagonal_apply]

theorem son18_main (d n : ℕ) (A B : Block d) :
    ∃ S : Finset ℝ, ∀ t ∉ S,
      (tridiag A B n A).charpoly.eval t =
        sweep (scalar (Fin d) t - A) (-B) n (scalar (Fin d) t - A) := by
  refine ⟨(Finset.range (n + 1)).biUnion (fun j => (tridiag A B j A).charpoly.roots.toFinset), ?_⟩
  intro t ht
  have hne : ∀ j, j ≤ n → (tridiag A B j A).charpoly.eval t ≠ 0 := by
    intro j hj h0
    apply ht
    rw [Finset.mem_biUnion]
    refine ⟨j, Finset.mem_range.2 (Nat.lt_succ_of_le hj), ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero]
    exact h0
  have hgood : ∀ j, j ≤ n →
      Son18Good (scalar (Fin d) t - A) (-B) j (scalar (Fin d) t - A) := by
    intro j
    induction j with
    | zero => intro _; trivial
    | succ j ih =>
      intro hj
      refine son18_good_next _ _ j _ (ih (Nat.le_of_succ_le hj)) ?_
      have := hne (j + 1) hj
      rwa [Matrix.eval_charpoly, son18_scalar] at this
  rw [Matrix.eval_charpoly, son18_scalar, son18_det_eq _ _ n _ (hgood n le_rfl)]

theorem OMA.solution : type_of% @OMA.S_mo_109175.main := son18_main
