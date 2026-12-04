import OMAStatements.S_mo_385743
import Mathlib

def scaleFun (m : ZMod 0) : DihedralGroup 0 → DihedralGroup 0
  | DihedralGroup.r z => DihedralGroup.r (m * z)
  | DihedralGroup.sr z => DihedralGroup.sr (m * z)

def scaleHom (m : ZMod 0) : DihedralGroup 0 →* DihedralGroup 0 where
  toFun := scaleFun m
  map_one' := by
    show DihedralGroup.r (m * 0) = DihedralGroup.r 0
    rw [mul_zero]
  map_mul' := by
    rintro (i | i) (j | j) <;> simp [scaleFun, mul_add, mul_sub]

theorem OMA.solution : type_of% @OMA.S_mo_385743.main := by
  intro m hm
  have hm' : (m : ℤ) ≠ 0 := hm
  refine ⟨scaleHom m, ?_, fun z => rfl, fun z => rfl⟩
  intro a b h
  rcases a with i | i <;> rcases b with j | j
  · have h' : DihedralGroup.r (m * i) = DihedralGroup.r (m * j) := h
    rw [DihedralGroup.r.injEq] at h'
    have h2 : (i : ℤ) = j := Int.eq_of_mul_eq_mul_left hm' h'
    rw [show i = j from h2]
  · have h' : DihedralGroup.r (m * i) = DihedralGroup.sr (m * j) := h
    exact absurd h' (by simp)
  · have h' : DihedralGroup.sr (m * i) = DihedralGroup.r (m * j) := h
    exact absurd h' (by simp)
  · have h' : DihedralGroup.sr (m * i) = DihedralGroup.sr (m * j) := h
    rw [DihedralGroup.sr.injEq] at h'
    have h2 : (i : ℤ) = j := Int.eq_of_mul_eq_mul_left hm' h'
    rw [show i = j from h2]
