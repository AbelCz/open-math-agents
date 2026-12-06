import OMAStatements.S_mo_453777
import Mathlib

namespace Son453777

lemma divisible_zero (f : (ℕ → ℤ) →ₗ[ℤ] ℤ) (hf : ∀ i, f (Pi.single i 1) = 0) (q : ℕ) (hq : 1 < q)
    (y : ℕ → ℤ) (hy : ∀ i, (q : ℤ) ^ i ∣ y i) : f y = 0 := by
  have key : ∀ m : ℕ, (q : ℤ) ^ m ∣ f y := by
    intro m
    let z : ℕ → ℤ := fun i => if i < m then 0 else y i / (q : ℤ) ^ m
    let h : ℕ → ℤ := fun i => if i < m then y i else 0
    have hyz : y = h + (q : ℤ) ^ m • z := by
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h, z]
      split_ifs with hi
      · simp
      · have : (q : ℤ) ^ m ∣ y i := (pow_dvd_pow _ (by omega)).trans (hy i)
        simp [Int.mul_ediv_cancel' this]
    have hh : f h = 0 := by
      have : h = ∑ i ∈ Finset.range m, y i • (Pi.single i 1 : ℕ → ℤ) := by
        funext j
        simp only [h, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
        by_cases hj : j < m
        · simp [hj, Finset.sum_ite_eq]
        · simp [hj]
      rw [this, map_sum]
      exact Finset.sum_eq_zero fun i _ => by rw [map_smul, hf i, smul_zero]
    rw [hyz, map_add, hh, zero_add, map_smul, smul_eq_mul]
    exact dvd_mul_right _ _
  by_contra hne
  have h1 := Int.eq_zero_of_abs_lt_dvd (key (f y).natAbs) (by
    rw [Int.abs_eq_natAbs]
    have := Nat.lt_pow_self (n := (f y).natAbs) hq
    exact_mod_cast this)
  exact hne h1

lemma specker (f : (ℕ → ℤ) →ₗ[ℤ] ℤ) (hf : ∀ i, f (Pi.single i 1) = 0) (x : ℕ → ℤ) : f x = 0 := by
  have hc : ∀ i : ℕ, IsCoprime ((2 : ℤ) ^ i) (3 ^ i) :=
    fun i => IsCoprime.pow (by norm_num : IsCoprime (2 : ℤ) 3)
  choose a b hab using hc
  have h2 : f (fun i => a i * 2 ^ i * x i) = 0 :=
    divisible_zero f hf 2 (by norm_num) _ (fun i => ⟨a i * x i, by push_cast; ring⟩)
  have h3 : f (fun i => b i * 3 ^ i * x i) = 0 :=
    divisible_zero f hf 3 (by norm_num) _ (fun i => ⟨b i * x i, by push_cast; ring⟩)
  have : x = (fun i => a i * 2 ^ i * x i) + (fun i => b i * 3 ^ i * x i) := by
    funext i
    simp only [Pi.add_apply]
    have := hab i
    linear_combination (-(x i)) * this
  rw [this, map_add, h2, h3, add_zero]

open OMA.S_mo_453777 in
lemma presp (R : Type) [CommRing R] (e : R ≃+* (ℕ → ℤ)) : Prespeckerian R := by
  intro μ hμ
  apply DFunLike.ext
  intro v
  apply e.injective
  funext k
  let c : R := e.symm (Pi.single k 1)
  let z : ℤ →+ R := (e.symm : (ℕ → ℤ) →+* R).toAddMonoidHom.comp
    (AddMonoidHom.single (fun _ : ℕ => ℤ) k)
  have hz : ∀ n : ℤ, z n = e.symm (Pi.single k n) := fun n => rfl
  let ν0 : (ℕ → ℤ) →+ ℤ := AddMonoidHom.mk' (fun w => e (μ (fun i => z (w i))) k) (by
    intro a b
    have : (fun i => z (a i + b i)) = (fun i => z (a i)) + (fun i => z (b i)) := by
      funext i; exact map_add z _ _
    show e (μ (fun i => z (a i + b i))) k = e (μ (fun i => z (a i))) k + e (μ (fun i => z (b i))) k
    rw [this, map_add, map_add]; rfl)
  let ν : (ℕ → ℤ) →ₗ[ℤ] ℤ := ν0.toIntLinearMap
  have hν : ∀ i, ν (Pi.single i 1) = 0 := by
    intro i
    have e1 : (fun j => z ((Pi.single i 1 : ℕ → ℤ) j)) = z 1 • (Pi.single i 1 : ℕ → R) := by
      funext j
      by_cases hj : j = i <;> simp [Pi.single_apply, hj]
    show e (μ (fun j => z ((Pi.single i 1 : ℕ → ℤ) j))) k = 0
    rw [e1, map_smul, hμ i]
    simp
  have h2 := Son453777.specker ν hν (fun i => e (v i) k)
  have e3 : (fun i => z (e (v i) k)) = c • v := by
    funext i
    apply e.injective
    rw [hz]
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, c, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
    funext l
    by_cases hl : l = k <;> simp [Pi.single_apply, hl]
  have h4 : e (μ (fun i => z (e (v i) k))) k = 0 := h2
  rw [e3, map_smul] at h4
  simpa [c, Pi.single_apply] using h4



open OMA.S_mo_453777 in
lemma nspec (R : Type) [CommRing R] (e : R ≃+* (ℕ → ℤ)) : ¬ Speckerian R := by
  intro H
  let μ : (ℕ → R) →ₗ[R] R :=
    { toFun := fun v => e.symm (fun k => e (v k) k)
      map_add' := by
        intro a b
        apply e.injective
        funext k
        simp
      map_smul' := by
        intro r v
        apply e.injective
        funext k
        simp }
  obtain ⟨x, hx⟩ := H μ
  obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset x.support
  have h0 : x.sum (fun j a => (Pi.single i (1 : R) : ℕ → R) j * a) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have : j ≠ i := fun h => hi (h ▸ hj)
    simp [Pi.single_apply, this]
  have h1 := hx (Pi.single i 1)
  rw [h0] at h1
  have h3 := congrArg (fun r => e r i) h1
  simp [μ] at h3

end Son453777

theorem OMA.solution : type_of% @OMA.S_mo_453777.main :=
  ⟨ℕ → ℤ, inferInstance, Son453777.presp _ (RingEquiv.refl _),
    Son453777.nspec _ (RingEquiv.refl _)⟩
