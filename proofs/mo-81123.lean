import OMAStatements.S_mo_81123
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_81123.main := by
  intro G _ _
  obtain ⟨n, d, hd, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ (MonoidAlgebra ℂ G)
  refine ⟨n, d, e, fun i => Nat.pos_of_ne_zero (hd i).out, fun a => ?_⟩
  constructor
  · intro h0
    by_contra hne
    push Not at hne
    have hu : IsUnit (e a) := by
      rw [Pi.isUnit_iff]; intro i
      rw [Matrix.isUnit_iff_isUnit_det]; exact (hne i).isUnit
    have ha : IsUnit a := by
      have := hu.map e.symm; simpa using this
    have hl : IsUnit (Algebra.lmul ℂ (MonoidAlgebra ℂ G) a) := ha.map _
    have := (LinearMap.isUnit_iff_isUnit_det _).mp hl
    exact this.ne_zero h0
  · rintro ⟨i, hi⟩
    by_contra hne
    have hl : IsUnit (Algebra.lmul ℂ (MonoidAlgebra ℂ G) a) :=
      (LinearMap.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hne)
    obtain ⟨b, hb⟩ : ∃ b, a * b = 1 := by
      have hs := ((Module.End.isUnit_iff _).mp hl).2 1
      obtain ⟨b, hb⟩ := hs
      exact ⟨b, by simpa using hb⟩
    have h1 : e a i * e b i = 1 := by
      have := congrArg (fun x => e x i) hb
      simpa using this
    have h2 := congrArg Matrix.det h1
    rw [Matrix.det_mul, hi, zero_mul, Matrix.det_one] at h2
    exact zero_ne_one h2
