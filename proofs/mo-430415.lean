import OMAStatements.S_mo_430415
import Mathlib

open OMA.S_mo_430415

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_430415.main) := by
  intro H
  let q : Space := EuclideanSpace.single 0 1
  have hq : dist (0 : Space) q = 1 := by
    simp [q, dist_eq_norm]
  let a : (n : ℕ) → Fin n → Space := fun n i => if (i : ℕ) = 0 then 0 else q
  obtain ⟨Z, hZ0, hZ⟩ := H a
  let b1 : ContDiffBump (0 : Space) := ⟨1/4, 1/2, by norm_num, by norm_num⟩
  let b2 : ContDiffBump q := ⟨1/4, 1/2, by norm_num, by norm_num⟩
  have h1p : b1 0 = 1 := b1.one_of_mem_closedBall (by simp [b1])
  have h1q : b1 q = 0 := b1.zero_of_le_dist (by rw [dist_comm, hq]; simp [b1]; norm_num)
  have h2q : b2 q = 1 := b2.one_of_mem_closedBall (by simp [b2])
  have h2p : b2 0 = 0 := b2.zero_of_le_dist (by rw [hq]; simp [b2]; norm_num)
  let f : Fin 2 → Space → ℝ := ![fun x => b1 x, fun x => b2 x]
  have hf : ∀ j, Test (f j) := by
    intro j
    fin_cases j
    · exact ⟨b1.contDiff, b1.hasCompactSupport⟩
    · exact ⟨b2.contDiff, b2.hasCompactSupport⟩
  obtain ⟨hsm, hd⟩ := hZ 2 f hf
  have hsym := hsm.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
  let v : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]
  have e1 := hd 2 v
  have e2 := hd 2 ![v 1, v 0]
  rw [iteratedFDeriv_two_apply] at e1 e2
  have := hsym (v 0) (v 1)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e1 e2
  rw [this] at e1
  rw [e1] at e2
  simp [v, f, a, Fin.prod_univ_two, Fin.sum_univ_two, h1p, h1q, h2p, h2q] at e2
