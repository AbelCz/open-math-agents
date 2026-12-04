import OMAStatements.S_mo_386620
import Mathlib

-- Problem: Multiplication law in a central simple algebra of dimension 9 over a global field
-- Upstream: formal-conjectures statements/mo-386620.lean:0 (declaration OMA.S_mo_386620.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Cyclicity of the trace; witness A = E12, B = E21, C = diag(1/2, -1/2, 0).

open OMA.S_mo_386620

lemma OMA.fab_omega (A B C : Mat) : omega A B C = (A*B*C).trace - (B*A*C).trace := by
  simp [omega, Matrix.sub_mul, Matrix.trace_sub]

theorem OMA.solution : type_of% @OMA.S_mo_386620.main := by
  refine ⟨fun A B C => ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [OMA.fab_omega, OMA.fab_omega]
    have h1 : (A*B*C).trace = (B*C*A).trace := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
    have h2 : (B*A*C).trace = (C*B*A).trace := by
      rw [Matrix.trace_mul_comm (B*A) C, Matrix.mul_assoc]
    rw [h1, h2]
  · rw [OMA.fab_omega, sub_self]
  · rw [OMA.fab_omega]
    have h : (A*B*A).trace = (B*A*A).trace := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
    rw [h, sub_self]
  · refine ⟨!![0, 1, 0; 0, 0, 0; 0, 0, 0], !![0, 0, 0; 1, 0, 0; 0, 0, 0],
      !![1/2, 0, 0; 0, -1/2, 0; 0, 0, 0], ?_, ?_, ?_, ?_⟩
    · simp [Matrix.trace, Fin.sum_univ_three]
    · simp [Matrix.trace, Fin.sum_univ_three]
    · simp [Matrix.trace, Fin.sum_univ_three]; norm_num
    · simp [omega, Matrix.trace, Fin.sum_univ_three, Matrix.mul_apply]
      norm_num
