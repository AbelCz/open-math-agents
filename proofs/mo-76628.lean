import OMAStatements.S_mo_76628
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_76628.main := by
  intro d hd h4 hdom hufd
  have hd5 : 5 ≤ d := by omega
  have hnorm : ∀ z : ℤ√(-(d : ℤ)), z.norm = z.re * z.re + (d : ℤ) * (z.im * z.im) := by
    intro z; simp [Zsqrtd.norm]; ring
  have hirr : Irreducible (2 : ℤ√(-(d : ℤ))) := by
    constructor
    · rw [Zsqrtd.isUnit_iff_norm_isUnit, hnorm]
      intro hu
      have : (2 : ℤ√(-(d : ℤ))).re = 2 := rfl
      have h0 : (2 : ℤ√(-(d : ℤ))).im = 0 := rfl
      rw [this, h0] at hu
      simp at hu
      rw [Int.isUnit_iff] at hu
      omega
    · intro x y hxy
      have hn := congrArg Zsqrtd.norm hxy
      rw [Zsqrtd.norm_mul] at hn
      have h2 : (2 : ℤ√(-(d : ℤ))).norm = 4 := by
        rw [hnorm]; show (2:ℤ) * 2 + (d:ℤ) * (0 * 0) = 4; norm_num
      rw [h2] at hn
      have hx := hnorm x
      have hy := hnorm y
      have hd' : (5 : ℤ) ≤ d := by exact_mod_cast hd5
      have hx0 : 0 ≤ x.norm := by rw [hx]; nlinarith [mul_self_nonneg x.re, mul_self_nonneg x.im]
      have hy0 : 0 ≤ y.norm := by rw [hy]; nlinarith [mul_self_nonneg y.re, mul_self_nonneg y.im]
      have hy1 : 1 ≤ y.norm := by
        rcases hy0.eq_or_lt with h | h
        · rw [← h] at hn; omega
        · omega
      have hxle : x.norm ≤ 4 := by nlinarith
      have hxcases : x.norm = 1 ∨ x.norm = 2 ∨ x.norm = 4 ∨ x.norm = 0 ∨ x.norm = 3 := by omega
      rcases hxcases with h | h | h | h | h
      · left; rw [Zsqrtd.isUnit_iff_norm_isUnit, h]; simp
      · exfalso
        rw [hx] at h
        have hb : x.im = 0 := by
          by_contra hb
          have : 0 < x.im * x.im := mul_self_pos.mpr hb
          nlinarith [mul_self_nonneg x.re]
        rw [hb] at h
        have : x.re * x.re = 2 := by linarith
        have h1 : x.re ≤ 1 ∨ 2 ≤ x.re := by omega
        have h1' : -1 ≤ x.re ∨ x.re ≤ -2 := by omega
        rcases h1 with h1 | h1 <;> rcases h1' with h1' | h1' <;> nlinarith
      · right; rw [Zsqrtd.isUnit_iff_norm_isUnit]
        rw [h] at hn
        have : y.norm = 1 := by omega
        rw [this]; simp
      · rw [h] at hn; omega
      · rw [h] at hn; omega
  have hprime := (UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr)
  have hdvd : (2 : ℤ√(-(d : ℤ))) ∣ (⟨1, 1⟩ : ℤ√(-(d : ℤ))) * ⟨1, -1⟩ := by
    have : (⟨1, 1⟩ : ℤ√(-(d : ℤ))) * ⟨1, -1⟩ = ⟨1 + d, 0⟩ := by
      ext <;> simp <;> ring
    rw [this]
    obtain ⟨k, hk⟩ : ∃ k : ℤ, (1 + (d : ℤ)) = 2 * k := ⟨(1 + (d:ℤ)) / 2, by omega⟩
    refine ⟨⟨k, 0⟩, ?_⟩
    ext <;> simp [hk]
  rcases hprime.dvd_or_dvd hdvd with ⟨c, hc⟩ | ⟨c, hc⟩
  · have := congrArg Zsqrtd.im hc
    simp at this; omega
  · have := congrArg Zsqrtd.im hc
    simp at this; omega
