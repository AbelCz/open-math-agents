import OMAStatements.S_mo_309781
import Mathlib

theorem aut_form (τ : MulAut (Multiplicative ℤ)) (n : ℤ) :
    τ (Multiplicative.ofAdd n) =
      Multiplicative.ofAdd (n * Multiplicative.toAdd (τ (Multiplicative.ofAdd 1))) := by
  have h : (Multiplicative.ofAdd n : Multiplicative ℤ) = (Multiplicative.ofAdd (1 : ℤ)) ^ n := by
    rw [← ofAdd_zsmul, smul_eq_mul, mul_one]
  rw [h, map_zpow]
  generalize τ (Multiplicative.ofAdd 1) = y
  rw [show y = Multiplicative.ofAdd (Multiplicative.toAdd y) from rfl, ← ofAdd_zsmul, smul_eq_mul]
  rfl

theorem aut_sq (σ : MulAut (Multiplicative ℤ)) : σ * σ = 1 := by
  set k := Multiplicative.toAdd (σ (Multiplicative.ofAdd 1)) with hk
  set m := Multiplicative.toAdd (σ⁻¹ (Multiplicative.ofAdd 1)) with hm
  have h1 : m * k = 1 := by
    have h := aut_form σ m
    have e : σ (Multiplicative.ofAdd m) = Multiplicative.ofAdd 1 := by
      show σ (σ⁻¹ (Multiplicative.ofAdd 1)) = _
      simp
    rw [e] at h
    have := congrArg Multiplicative.toAdd h
    exact this.symm
  have hk1 : k * k = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one (by linarith : k * m = 1) with hk' | hk' <;>
      rw [hk'] <;> norm_num
  ext x
  obtain ⟨n, hn⟩ : ∃ n : ℤ, x = Multiplicative.ofAdd n := ⟨Multiplicative.toAdd x, rfl⟩
  rw [hn]
  show σ (σ (Multiplicative.ofAdd n)) = Multiplicative.ofAdd n
  rw [aut_form σ n, aut_form σ]
  show Multiplicative.ofAdd _ = _
  congr 1
  rw [← hk]
  calc n * k * k = n * (k * k) := by ring
    _ = n := by rw [hk1]; ring

theorem OMA.solution : type_of% @OMA.S_mo_309781.main := by
  intro N hN φ
  have key : ∀ g : Multiplicative (ZMod N), φ g = 1 := by
    intro g
    have hg : g ^ N = 1 := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow]
      simp
    have h1 : (φ g) ^ N = 1 := by rw [← map_pow, hg, map_one]
    have h2 : (φ g) ^ 2 = 1 := by rw [pow_two]; exact aut_sq _
    obtain ⟨j, hj⟩ := hN
    have h3 : (φ g) ^ N = (φ g) * ((φ g) ^ 2) ^ j := by
      have e : (φ g) ^ N = (φ g) ^ (2 * j + 1) := congrArg (fun t => (φ g) ^ t) hj
      rw [e, pow_succ', pow_mul]
    rw [h2, one_pow, mul_one] at h3
    exact h3.symm.trans h1
  exact MonoidHom.ext key
