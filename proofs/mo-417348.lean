import OMAStatements.S_mo_417348
import Mathlib

open MeasureTheory OMA.S_mo_417348

namespace Son417348

noncomputable def w (y : Space) : ℝ := ∏ i, Real.exp (-(y i) ^ 2)

lemma w_pos (y : Space) : 0 < w y := Finset.prod_pos fun i _ => Real.exp_pos _

lemma w_neg (y : Space) : w (-y) = w y := by simp [w]

lemma int_w (c : ℝ) : Integrable (fun y : Space => w y * Real.exp (c * y 0)) := by
  have : (fun y : Space => w y * Real.exp (c * y 0)) =
      fun y => ∏ i, (fun (i : Fin 3) (s : ℝ) => Real.exp (-s ^ 2) * (if i = 0 then Real.exp (c * s) else 1)) i (y i) := by
    ext y
    simp [w, Fin.prod_univ_three]; ring
  rw [this]
  refine Integrable.fintype_prod (f := fun (i : Fin 3) (s : ℝ) => Real.exp (-s ^ 2) * (if i = 0 then Real.exp (c * s) else 1)) (fun i => ?_)
  have hg : Integrable (fun s : ℝ => Real.exp (-1 * s ^ 2)) := integrable_exp_neg_mul_sq one_pos
  by_cases hi : i = 0
  · simp only [hi, if_true]
    have h2 : (fun s : ℝ => Real.exp (-s ^ 2) * Real.exp (c * s)) =
        fun s => Real.exp (c ^ 2 / 4) * Real.exp (-1 * (s - c / 2) ^ 2) := by
      ext s
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [h2]
    exact (hg.comp_sub_right (c / 2)).const_mul _
  · simp only [hi, if_false, mul_one]
    simpa using hg

lemma dir_f (c : ℝ) (y : Space) :
    direction (fun _ => (Pi.single 0 1 : Space)) (fun z : Space => Real.exp (c * z 0)) y =
      c * Real.exp (c * y 0) := by
  unfold direction
  have h1 : ∀ s : ℝ, (y + s • (Pi.single 0 1 : Space)) 0 = y 0 + s := by intro s; simp
  simp_rw [h1]
  have : HasDerivAt (fun s : ℝ => Real.exp (c * (y 0 + s))) (Real.exp (c * (y 0 + 0)) * (c * 1)) 0 :=
    (((hasDerivAt_id (0:ℝ)).const_add (y 0)).const_mul c).exp
  rw [this.deriv]; simp; ring

lemma smooth_f (c : ℝ) : ContDiff ℝ ⊤ (fun z : Space => Real.exp (c * z 0)) :=
  Real.contDiff_exp.comp (contDiff_const.mul (contDiff_apply ℝ ℝ 0))

lemma int_shift (c : ℝ) (x : Space) :
    Integrable (fun t : Space => w (x - t) * Real.exp (c * (x - t) 0)) :=
  (int_w c).comp_sub_left x

lemma T_eq (c : ℝ) (x : Space) :
    ∫ t : Space, w (x - t) * Real.exp (c * (x - t) 0) = ∫ y : Space, w y * Real.exp (c * y 0) :=
  integral_sub_left_eq_self (fun y : Space => w y * Real.exp (c * y 0)) volume x

lemma A_pos : 0 < ∫ y : Space, w y * Real.exp (1 * y 0) := by
  rw [integral_pos_iff_support_of_nonneg (fun y => (mul_pos (w_pos y) (Real.exp_pos _)).le) (int_w 1)]
  have : Function.support (fun y : Space => w y * Real.exp (1 * y 0)) = Set.univ := by
    ext y; simp [(w_pos y).ne']
  rw [this]; exact Measure.measure_univ_pos.2 (NeZero.ne _)

lemma A_sym : ∫ y : Space, w y * Real.exp (-1 * y 0) = ∫ y : Space, w y * Real.exp (1 * y 0) := by
  rw [← integral_neg_eq_self]
  congr 1; ext y; simp [w_neg]

end Son417348

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_417348.main) := by
  intro H
  obtain ⟨F, hF⟩ := H (fun x t => Son417348.w (x - t)) (fun _ => (Pi.single 0 1 : Space))
    (fun x t => Son417348.w_pos _)
  have h1 := hF (fun z : Space => Real.exp (1 * z 0)) (Son417348.smooth_f 1)
    (fun x => Real.exp_pos _) (Son417348.int_shift 1)
    (by
      intro x
      have := Son417348.int_shift 1 x
      simp only [Son417348.dir_f]
      simpa using this)
  have h2 := hF (fun z : Space => Real.exp (-1 * z 0)) (Son417348.smooth_f (-1))
    (fun x => Real.exp_pos _) (Son417348.int_shift (-1))
    (by
      intro x
      have := (Son417348.int_shift (-1) x).const_mul (-1)
      simp only [Son417348.dir_f]
      refine this.congr (Filter.Eventually.of_forall fun t => ?_)
      simp)
  have hT : transform (fun x t => Son417348.w (x - t)) (fun z : Space => Real.exp (1 * z 0)) =
      transform (fun x t => Son417348.w (x - t)) (fun z : Space => Real.exp (-1 * z 0)) := by
    ext x
    simp only [transform]
    rw [Son417348.T_eq 1 x, Son417348.T_eq (-1) x, Son417348.A_sym]
  rw [hT] at h1
  have h3 := h1.symm.trans h2
  have h4 := congrFun h3 0
  simp only [transform, Son417348.dir_f] at h4
  have e1 : ∫ t : Space, Son417348.w (0 - t) * (1 * Real.exp (1 * (0 - t) 0)) =
      ∫ y : Space, Son417348.w y * Real.exp (1 * y 0) := by
    rw [← Son417348.T_eq 1 0]; congr 1; ext t; simp
  have e2 : ∫ t : Space, Son417348.w (0 - t) * (-1 * Real.exp (-1 * (0 - t) 0)) =
      -∫ y : Space, Son417348.w y * Real.exp (1 * y 0) := by
    rw [← Son417348.A_sym, ← Son417348.T_eq (-1) 0, ← integral_neg]
    congr 1; ext t; ring
  rw [e1, e2] at h4
  have := Son417348.A_pos
  linarith
