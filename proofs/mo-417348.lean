import OMAStatements.S_mo_417348
import Mathlib

open MeasureTheory OMA.S_mo_417348

noncomputable def phi (u : Space) : ℝ := ∏ i : Fin 3, Real.exp (-1 * (u i) ^ 2)

lemma phi_pos (u : Space) : 0 < phi u := Finset.prod_pos fun i _ => Real.exp_pos _

lemma phi_integrable : Integrable phi :=
  Integrable.fintype_prod (ι := Fin 3) (f := fun _ (x : ℝ) => Real.exp (-1 * x ^ 2))
    (μ := fun _ => (volume : Measure ℝ)) (fun _ => integrable_exp_neg_mul_sq one_pos)

lemma phi_neg (u : Space) : phi (-u) = phi u := by simp [phi]

lemma phi_cont : Continuous phi := by unfold phi; fun_prop

lemma int_bdd (G : Space → ℝ) (hG : Continuous G) (C : ℝ) (hC : ∀ u, |G u| ≤ C) :
    Integrable (fun u => phi u * G u) := by
  refine Integrable.mono' (phi_integrable.const_mul C) (phi_cont.mul hG).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (phi_pos u), mul_comm C]
  exact mul_le_mul_of_nonneg_left (hC u) (phi_pos u).le

lemma tr (G : Space → ℝ) (x : Space) :
    transform (fun x t => phi (x - t)) G x = ∫ u, phi u * G u := by
  unfold transform
  exact integral_sub_left_eq_self (fun u => phi u * G u) volume x

noncomputable def f2 (x : Space) : ℝ := 2 + Real.arctan (x 0)

def vdir : Space → Space := fun _ => Pi.single 0 1

lemma arctan_abs (a : ℝ) : |Real.arctan a| ≤ 2 := by
  rw [abs_le]
  have h1 := Real.neg_pi_div_two_lt_arctan a
  have h2 := Real.arctan_lt_pi_div_two a
  have h3 := Real.pi_lt_four
  constructor <;> linarith

lemma d2 : direction vdir f2 = fun x => 1 / (1 + (x 0) ^ 2) := by
  funext x
  unfold direction
  have hf : (fun s : ℝ => f2 (x + s • vdir x)) = fun s => 2 + Real.arctan (x 0 + s) := by
    funext s; simp [f2, vdir]
  rw [hf]
  have h := (((hasDerivAt_id' (0 : ℝ)).const_add (x 0)).arctan).const_add 2
  rw [h.deriv]; simp

lemma d1 : direction vdir (fun _ : Space => (2 : ℝ)) = fun _ => 0 := by
  funext x; simp [direction]

lemma odd_int : ∫ u : Space, phi u * Real.arctan (u 0) = 0 := by
  have h := integral_neg_eq_self (fun u : Space => phi u * Real.arctan (u 0)) volume
  have h2 : (fun u : Space => phi (-u) * Real.arctan ((-u) 0))
      = fun u => -(phi u * Real.arctan (u 0)) := by
    funext u; rw [phi_neg]; simp [Real.arctan_neg]
  beta_reduce at h
  rw [h2, integral_neg] at h
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_417348.main) := by
  intro h
  obtain ⟨F, hF⟩ := h (fun x t => phi (x - t)) vdir (fun x t => phi_pos _)
  have hc0 : Continuous fun u : Space => Real.arctan (u 0) :=
    Real.continuous_arctan.comp (continuous_apply 0)
  have hc2 : Continuous f2 := continuous_const.add hc0
  have hc3 : Continuous fun u : Space => 1 / (1 + (u 0) ^ 2) :=
    Continuous.div continuous_const (by fun_prop) (fun u => by positivity)
  have i0 := int_bdd (fun u => Real.arctan (u 0)) hc0 2 (fun u => arctan_abs _)
  have i1 := int_bdd (fun _ => (2 : ℝ)) continuous_const 2 (fun u => by norm_num)
  have i2 := int_bdd f2 hc2 4 (fun u => by
    unfold f2
    have := abs_add_le (2 : ℝ) (Real.arctan (u 0))
    have := arctan_abs (u 0)
    have h2 : |(2 : ℝ)| = 2 := by norm_num
    linarith)
  have i3 := int_bdd (fun u => 1 / (1 + (u 0) ^ 2)) hc3 1 (fun u => by
    have hp : (0 : ℝ) < 1 + (u 0) ^ 2 := by positivity
    rw [abs_of_pos (by positivity), div_le_one hp]
    nlinarith [sq_nonneg (u 0)])
  have e1 := hF (fun _ => 2) contDiff_const (fun x => by norm_num)
    (fun x => i1.comp_sub_left x) (fun x => by rw [d1]; simp)
  have e2 := hF f2 (contDiff_const.add (Real.contDiff_arctan.comp (contDiff_apply ℝ ℝ 0)))
    (fun x => by
      unfold f2
      have := abs_le.mp (arctan_abs (x 0))
      have h1 := Real.neg_pi_div_two_lt_arctan (x 0)
      have h3 := Real.pi_lt_four
      linarith)
    (fun x => i2.comp_sub_left x) (fun x => by rw [d2]; exact i3.comp_sub_left x)
  have hT : transform (fun x t => phi (x - t)) (fun _ => 2)
      = transform (fun x t => phi (x - t)) f2 := by
    funext x
    rw [tr, tr]
    have : (fun u => phi u * f2 u) = fun u => phi u * 2 + phi u * Real.arctan (u 0) := by
      funext u; unfold f2; ring
    rw [this, integral_add i1 i0, odd_int, add_zero]
  rw [hT, e2, d1, d2] at e1
  have e3 := congrFun e1 0
  rw [tr, tr] at e3
  simp only [mul_zero, integral_zero] at e3
  have hpos : 0 < ∫ u : Space, phi u * (1 / (1 + (u 0) ^ 2)) := by
    rw [integral_pos_iff_support_of_nonneg (fun u => by have := phi_pos u; positivity) i3]
    have hs : Function.support (fun u : Space => phi u * (1 / (1 + (u 0) ^ 2))) = Set.univ := by
      ext u
      simp only [Function.mem_support, Set.mem_univ, iff_true]
      have := phi_pos u
      positivity
    rw [hs]
    exact isOpen_univ.measure_pos volume ⟨0, trivial⟩
  linarith
