import OMAStatements.S_arxiv_1908_03714

namespace Fab4AW
open OMA.S_arxiv_1908_03714 Matrix

theorem proj_comm {V : Type*} [AddCommGroup V] [Module ℚ V] (p q : Submodule ℚ V)
    (h : IsCompl p q) (g : V →ₗ[ℚ] V) (hp : ∀ x ∈ p, g x ∈ p) (hq : ∀ x ∈ q, g x ∈ q)
    (v : V) : p.projection q h (g v) = g (p.projection q h v) := by
  have hmem : v - p.projection q h v ∈ q := by
    rw [← Submodule.projection_apply_eq_zero_iff h, map_sub,
      Submodule.projection_apply_of_mem_left h (Submodule.projection_apply_mem h v), sub_self]
  have e : g v = g (p.projection q h v) + g (v - p.projection q h v) := by
    rw [← map_add]
    congr 1
    abel
  rw [e, map_add,
    Submodule.projection_apply_of_mem_left h (hp _ (Submodule.projection_apply_mem h v)),
    Submodule.projection_apply_of_mem_right h (hq _ hmem), add_zero]

theorem pow_apply {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (m : ℕ) (v : Fin n → ℚ) :
    (B.vecMulLinear ^ m) v = v ᵥ* B ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, ih, pow_succ, ← Matrix.vecMul_vecMul]
    rfl

theorem range_inv {V : Type*} [AddCommGroup V] [Module ℚ V] (f : Module.End ℚ V) (m : ℕ)
    (x : V) (hx : x ∈ ⨅ j : ℕ, LinearMap.range (f ^ j)) :
    (f ^ m) x ∈ ⨅ j : ℕ, LinearMap.range (f ^ j) := by
  rw [Submodule.mem_iInf] at hx ⊢
  intro j
  obtain ⟨w, hw⟩ := hx j
  refine ⟨(f ^ m) w, ?_⟩
  rw [← hw, ← Module.End.mul_apply, ← Module.End.mul_apply, ← pow_add, ← pow_add, add_comm]

theorem ker_le {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (f : Module.End ℚ V) (m : ℕ) (hm : Module.finrank ℚ V ≤ m) :
    (⨆ j : ℕ, LinearMap.ker (f ^ j)) ≤ LinearMap.ker (f ^ m) := by
  refine iSup_le fun j => ?_
  have h1 : LinearMap.ker (f ^ j) ≤ LinearMap.ker (f ^ (j + m)) := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [add_comm, pow_add, Module.End.mul_apply, hx, map_zero]
  have h2 : LinearMap.ker (f ^ (j + m)) = LinearMap.ker (f ^ m) := by
    rw [Module.End.ker_pow_eq_ker_pow_finrank_of_le (le_trans hm (Nat.le_add_left m j)),
      Module.End.ker_pow_eq_ker_pow_finrank_of_le hm]
  exact h2 ▸ h1

theorem ker_inv {V : Type*} [AddCommGroup V] [Module ℚ V] (f : Module.End ℚ V) (m : ℕ)
    (x : V) (hx : x ∈ ⨆ j : ℕ, LinearMap.ker (f ^ j)) :
    (f ^ m) x ∈ ⨆ j : ℕ, LinearMap.ker (f ^ j) := by
  have hle : (⨆ j : ℕ, LinearMap.ker (f ^ j)) ≤
      (⨆ j : ℕ, LinearMap.ker (f ^ j)).comap (f ^ m) := by
    refine iSup_le fun j => ?_
    intro y hy
    rw [Submodule.mem_comap]
    refine (le_iSup (fun j : ℕ => LinearMap.ker (f ^ j)) j) ?_
    rw [LinearMap.mem_ker] at hy ⊢
    rw [← Module.End.mul_apply, ← pow_add, add_comm, pow_add, Module.End.mul_apply, hy,
      map_zero]
  exact hle hx

theorem pow_nonneg_entries {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : ∀ i j, 0 ≤ A i j)
    (m : ℕ) : ∀ i j, 0 ≤ (A ^ m) i j := by
  induction m with
  | zero =>
    intro i j
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ m ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (ih i k) (hA k j)

theorem int_vec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (m : ℕ) (z : Fin n → ℤ) :
    (fun i => (z i : ℚ)) ᵥ* rationalMatrix A ^ m = fun i => (((z ᵥ* A ^ m) i : ℤ) : ℚ) := by
  have e : rationalMatrix A ^ m = (A ^ m).map (Int.castRingHom ℚ) := by
    unfold rationalMatrix
    rw [← map_pow]
    rfl
  rw [e]
  funext i
  exact ((Int.castRingHom ℚ).map_vecMul (A ^ m) z i).symm

end Fab4AW

open Fab4AW OMA.S_arxiv_1908_03714 Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_1908_03714.main := by
  intro n A hA
  have hc : IsCompl (eventualRange A) (eventualKernel A) :=
    (rationalMatrix A).vecMulLinear.isCompl_iSup_ker_pow_iInf_range_pow.symm
  have key1 : ∀ (v : Row n) (m : ℕ),
      rangeProjection A (v ᵥ* rationalMatrix A ^ m) =
        rangeProjection A v ᵥ* rationalMatrix A ^ m := by
    intro v m
    rw [← pow_apply, ← pow_apply]
    exact proj_comm _ _ hc _ (fun x hx => range_inv _ m x hx) (fun x hx => ker_inv _ m x hx) v
  have key2 : ∀ (v : Row n) (m : ℕ), n ≤ m →
      v ᵥ* rationalMatrix A ^ m = rangeProjection A v ᵥ* rationalMatrix A ^ m := by
    intro v m hm
    have hmem : v - rangeProjection A v ∈ eventualKernel A := by
      show v - (eventualRange A).projection (eventualKernel A) hc v ∈ eventualKernel A
      rw [← Submodule.projection_apply_eq_zero_iff hc, map_sub,
        Submodule.projection_apply_of_mem_left hc (Submodule.projection_apply_mem hc v),
        sub_self]
    have hk := ker_le (rationalMatrix A).vecMulLinear m (by simpa using hm) hmem
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero, pow_apply, pow_apply] at hk
    exact hk
  refine ⟨fun v m => ⟨key1 v m, key2 v m⟩, fun z => ⟨?_, fun hz => ?_⟩⟩
  · refine ⟨Submodule.projection_apply_mem hc _, n, z ᵥ* A ^ n, ?_⟩
    rw [← key2 _ n le_rfl]
    exact int_vec A n z
  · refine ⟨Submodule.projection_apply_mem hc _, n, z ᵥ* A ^ n, ?_, ?_⟩
    · intro i
      simp only [Matrix.vecMul, dotProduct]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (hz k) (pow_nonneg_entries A hA n k i)
    · rw [← key2 _ n le_rfl]
      exact int_vec A n z
