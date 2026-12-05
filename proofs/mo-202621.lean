import OMAStatements.S_mo_202621
import Mathlib

open MvPolynomial OMA.S_mo_202621

lemma son18_ndvd (i j : Fin 2) (h : j ≠ i) : ¬ ((X i : R) ∣ X j) := by
  rintro ⟨r, hr⟩
  have := congrArg (MvPolynomial.eval (fun k : Fin 2 => if k = i then (0 : ℚ) else 1)) hr
  simp [h] at this

lemma son18_part2 (p q : R) (h : p * x ^ 2 + q * y ^ 2 = 0) :
    ∃ r : R, p = r * y ^ 2 ∧ q = -(r * x ^ 2) := by
  have hxp : Prime (x : R) := X_prime
  have hnd : ¬ (x : R) ∣ y ^ 2 := fun hd => son18_ndvd 0 1 (by decide) (hxp.dvd_of_dvd_pow hd)
  have hdv : x ^ 2 ∣ q * y ^ 2 := ⟨-p, by linear_combination h⟩
  have : x ^ 2 ∣ q := hxp.pow_dvd_of_dvd_mul_right 2 hnd hdv
  obtain ⟨s, hs⟩ := this
  refine ⟨-s, ?_, ?_⟩
  · have : (p + s * y ^ 2) * x ^ 2 = 0 := by rw [hs] at h; linear_combination h
    have hx2 : (x : R) ^ 2 ≠ 0 := pow_ne_zero 2 (X_ne_zero 0)
    have := (mul_eq_zero.mp this).resolve_right hx2
    linear_combination this
  · rw [hs]; ring

theorem OMA.solution : type_of% @OMA.S_mo_202621.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p q
    constructor
    · intro h
      have hyp : Prime (y : R) := X_prime
      have h1 : x * (p * x + q * y) = 0 := by linear_combination h
      have h2 : p * x + q * y = 0 := (mul_eq_zero.mp h1).resolve_left (X_ne_zero 0)
      have hdv : (y : R) ∣ p * x := ⟨-q, by linear_combination h2⟩
      have hp : (y : R) ∣ p := (hyp.dvd_or_dvd hdv).resolve_right (son18_ndvd 1 0 (by decide))
      obtain ⟨r, hr⟩ := hp
      refine ⟨r, by rw [hr]; ring, ?_⟩
      have h3 : y * (r * x + q) = 0 := by rw [hr] at h2; linear_combination h2
      have := (mul_eq_zero.mp h3).resolve_left (X_ne_zero 1)
      linear_combination this
    · rintro ⟨r, rfl, rfl⟩; ring
  · intro p q
    constructor
    · exact son18_part2 p q
    · rintro ⟨r, rfl, rfl⟩; ring
  · refine ⟨y, -x, X_ne_zero 1, ?_, ?_, ?_⟩
    · exact totalDegree_X 1
    · rw [totalDegree_neg]; exact totalDegree_X 0
    · ring
  · intro p q hp h
    obtain ⟨r, hr, -⟩ := son18_part2 p q h
    have hr0 : r ≠ 0 := by rintro rfl; apply hp; rw [hr]; simp
    have hy2 : (y : R) ^ 2 ≠ 0 := pow_ne_zero 2 (X_ne_zero 1)
    have hd : ((y : R) ^ 2).totalDegree = 2 := by
      have := totalDegree_X_pow (R := ℚ) (1 : Fin 2) 2
      simpa using this
    rw [hr, totalDegree_mul_of_isDomain hr0 hy2, hd]
    omega
