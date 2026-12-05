import OMAStatements.S_mo_486195
import Mathlib

lemma jac_idem_central {R : Type} [Ring R] (h : ∀ x : R, x ^ 3 = x) (e : R) (he : e * e = e)
    (y : R) : e * y = y * e := by
  have h1 : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he, sub_self]
  have h2 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he, sub_self]
  have nil : ∀ a : R, a * a = 0 → a = 0 := by
    intro a ha
    have := h a
    calc a = a ^ 3 := this.symm
      _ = a * (a * a) := by noncomm_ring
      _ = 0 := by rw [ha, mul_zero]
  have a1 : e * y * (1 - e) = 0 := by
    apply nil
    calc e * y * (1 - e) * (e * y * (1 - e)) = e * y * ((1 - e) * e) * y * (1 - e) := by
          simp only [mul_assoc]
      _ = 0 := by rw [h1]; simp
  have a2 : (1 - e) * y * e = 0 := by
    apply nil
    calc (1 - e) * y * e * ((1 - e) * y * e) = (1 - e) * y * (e * (1 - e)) * y * e := by
          simp only [mul_assoc]
      _ = 0 := by rw [h2]; simp
  have b1 : e * y = e * y * e := by
    have : e * y - e * y * e = 0 := by rw [← a1]; noncomm_ring
    exact sub_eq_zero.1 this
  have b2 : y * e = e * y * e := by
    have : y * e - e * y * e = 0 := by rw [← a2]; noncomm_ring
    exact sub_eq_zero.1 this
  rw [b1, b2]

lemma jac_sq_central {R : Type} [Ring R] (h : ∀ x : R, x ^ 3 = x) (x y : R) :
    x ^ 2 * y = y * x ^ 2 := by
  apply jac_idem_central h
  calc x ^ 2 * x ^ 2 = x * x ^ 3 := by noncomm_ring
    _ = x ^ 2 := by rw [h x]; noncomm_ring

theorem OMA.solution : type_of% @OMA.S_mo_486195.main := by
  intro R _ h x y
  have c2 : ∀ a b : R, (2 : R) * a * b = b * ((2 : R) * a) := by
    intro a b
    have h1 := jac_sq_central h (a + 1) b
    have h2 := jac_sq_central h a b
    apply sub_eq_zero.1
    calc (2 : R) * a * b - b * ((2 : R) * a)
        = ((a + 1) ^ 2 * b - b * (a + 1) ^ 2) - (a ^ 2 * b - b * a ^ 2) := by noncomm_ring
      _ = 0 := by rw [h1, h2]; simp
  have c3 : ∀ a b : R, (3 : R) * a * b = b * ((3 : R) * a) := by
    intro a b
    have h1 := h (a + 1)
    have h2 := jac_sq_central h a b
    have h5 : (3 : R) * a = -((3 : R) * a ^ 2) := by
      have : (a + 1) ^ 3 = a ^ 3 + 3 * a ^ 2 + 3 * a + 1 := by noncomm_ring
      rw [this, h a] at h1
      have h6 : (3 : R) * a ^ 2 + 3 * a = 0 := by
        calc (3 : R) * a ^ 2 + 3 * a = (a + 3 * a ^ 2 + 3 * a + 1) - (a + 1) := by noncomm_ring
          _ = 0 := by rw [h1]; simp
      exact eq_neg_of_add_eq_zero_right h6
    rw [h5]
    apply sub_eq_zero.1
    calc -((3 : R) * a ^ 2) * b - b * -((3 : R) * a ^ 2) = -((3 : R) * (a ^ 2 * b - b * a ^ 2)) := by
          noncomm_ring
      _ = 0 := by rw [h2]; simp
  have hx : x = (3 : R) * x - (2 : R) * x := by noncomm_ring
  calc x * y = ((3 : R) * x - (2 : R) * x) * y := by rw [← hx]
    _ = y * ((3 : R) * x - (2 : R) * x) := by rw [sub_mul, mul_sub, c3, c2]
    _ = y * x := by rw [← hx]
