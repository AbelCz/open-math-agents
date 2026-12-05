import OMAStatements.S_mo_495855
import Mathlib

open OMA.S_mo_495855

lemma son18_gron (g g' : ℝ → ℝ) (C : ℝ) (hd : ∀ t, HasDerivAt g (g' t) t)
    (hb : ∀ t, ‖g' t‖ ≤ C * ‖g t‖) (h0 : g 0 = 0) : ∀ t, 0 ≤ t → g t = 0 := by
  intro t ht
  have := norm_le_gronwallBound_of_norm_deriv_right_le (f := g) (f' := g') (a := 0) (b := t)
    (δ := 0) (K := C) (ε := 0)
    (fun s _ => (hd s).continuousAt.continuousWithinAt)
    (fun s _ => (hd s).hasDerivWithinAt) (by simp [h0])
    (fun s _ => by simpa using hb s) t ⟨ht, le_rfl⟩
  rw [gronwallBound_ε0_δ0] at this
  simpa using this

theorem OMA.solution : type_of% @OMA.S_mo_495855.main := by
  intro n F G x₀ hG hG0
  refine ⟨fun ⟨x, hx⟩ ⟨C, hC, hb⟩ => ⟨x, hx, ?_⟩, fun hne ⟨x, hx, hz⟩ => ?_⟩
  · have hd : ∀ t, HasDerivAt (fun t => G (x t)) (fderiv ℝ G (x t) (F (x t))) t := fun t =>
      (hG (x t)).hasFDerivAt.comp_hasDerivAt t (hx.2 t)
    have h0 : G (x 0) = 0 := by rw [hx.1]; exact hG0
    have hpos := son18_gron (fun t => G (x t)) _ C hd (fun t => hb (x t)) h0
    have hneg := son18_gron (fun t => G (x (-t))) (fun t => -(fderiv ℝ G (x (-t)) (F (x (-t)))))
      C (fun t => by
        have := (hd (-t)).scomp t (hasDerivAt_neg t)
        exact this.congr_deriv (by simp))
      (fun t => by simpa using hb (x (-t))) (by simpa using h0)
    intro t
    rcases le_total 0 t with h | h
    · exact hpos t h
    · have := hneg (-t) (by linarith)
      simpa using this
  · have hd : HasDerivAt (fun t => G (x t)) (fderiv ℝ G (x 0) (F (x 0))) 0 :=
      (hG (x 0)).hasFDerivAt.comp_hasDerivAt 0 (hx.2 0)
    have hconst : (fun t => G (x t)) = fun _ => (0 : ℝ) := funext hz
    rw [hconst] at hd
    have h2 := hd.unique (hasDerivAt_const 0 (0 : ℝ))
    rw [hx.1] at h2
    exact hne h2
