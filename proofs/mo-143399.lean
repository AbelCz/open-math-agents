import OMAStatements.S_mo_143399
import Mathlib

-- Problem: Hermitian forms over quaternion algebra
-- Upstream: formal-conjectures statements/mo-143399.lean:0 (declaration OMA.S_mo_143399.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Explicit splitting: i ↦ [[0, a], [1, 0]], j ↦ [[α, -a t], [t, -α]]; injective, hence bijective
-- by dimension count.

theorem OMA.solution : type_of% @OMA.S_mo_143399.main := by
  intro K _ h2 a b t α ha hb hα
  have hii : (!![0, a; 1, 0] : Matrix (Fin 2) (Fin 2) K) * !![0, a; 1, 0]
      = a • (1 : Matrix (Fin 2) (Fin 2) K) + (0:K) • !![0, a; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  have hjj : (!![α, -(a*t); t, -α] : Matrix (Fin 2) (Fin 2) K) * !![α, -(a*t); t, -α]
      = b • (1 : Matrix (Fin 2) (Fin 2) K) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
      first | linear_combination hα | ring
  have hji : (!![α, -(a*t); t, -α] : Matrix (Fin 2) (Fin 2) K) * !![0, a; 1, 0]
      = (0:K) • !![α, -(a*t); t, -α]
        - (!![0, a; 1, 0] : Matrix (Fin 2) (Fin 2) K) * !![α, -(a*t); t, -α] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  let q : QuaternionAlgebra.Basis (Matrix (Fin 2) (Fin 2) K) a 0 b :=
    { i := !![0, a; 1, 0]
      j := !![α, -(a*t); t, -α]
      k := !![0, a; 1, 0] * !![α, -(a*t); t, -α]
      i_mul_i := hii
      j_mul_j := hjj
      i_mul_j := rfl
      j_mul_i := hji }
  have hf : ∀ x : QuaternionAlgebra K a 0 b, q.liftHom x
      = algebraMap K (Matrix (Fin 2) (Fin 2) K) x.re + x.imI • !![0, a; 1, 0]
        + x.imJ • !![α, -(a*t); t, -α]
        + x.imK • ((!![0, a; 1, 0] : Matrix (Fin 2) (Fin 2) K) * !![α, -(a*t); t, -α]) :=
    fun x => rfl
  have hinj : Function.Injective q.liftHom := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    rw [hf] at hx
    have h00 := congrFun (congrFun hx 0) 0
    have h01 := congrFun (congrFun hx 0) 1
    have h10 := congrFun (congrFun hx 1) 0
    have h11 := congrFun (congrFun hx 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.algebraMap_matrix_apply] at h00 h01 h10 h11
    have hre : x.re = 0 := by
      have : 2 * x.re = 0 := by linear_combination h00 + h11
      exact (mul_eq_zero.mp this).resolve_left h2
    have h2ab : 2 * a * b ≠ 0 := mul_ne_zero (mul_ne_zero h2 ha) hb
    have hJ : x.imJ = 0 := by
      have : 2 * a * b * x.imJ = 0 := by
        linear_combination a*α*(h00 - h11) + a*t*(h01 - a*h10) - 2*a*x.imJ*hα
      exact (mul_eq_zero.mp this).resolve_left h2ab
    have hK : x.imK = 0 := by
      have : 2 * a * b * x.imK = 0 := by
        linear_combination -α*(h01 - a*h10) - a*t*(h00 - h11) - 2*a*x.imK*hα
      exact (mul_eq_zero.mp this).resolve_left h2ab
    have hI : x.imI = 0 := by
      rw [hJ, hK] at h10; simpa using h10
    ext <;> first | exact hre | exact hI | exact hJ | exact hK
  have hfin : Module.finrank K (QuaternionAlgebra K a 0 b)
      = Module.finrank K (Matrix (Fin 2) (Fin 2) K) := by
    rw [QuaternionAlgebra.finrank_eq_four, Module.finrank_matrix]; simp [Module.finrank_self]
  have hsurj : Function.Surjective q.liftHom :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin
      (f := q.liftHom.toLinearMap)).mp hinj
  exact ⟨AlgEquiv.ofBijective q.liftHom ⟨hinj, hsurj⟩⟩
