import OMAStatements.S_mo_263861

open MeasureTheory
open scoped ENNReal
open OMA.S_mo_263861

lemma son56_cont : ∀ k : ℕ, Continuous (fun z : Plane × Plane × (Fin k → Plane) => pathLength k z.1 z.2.1 z.2.2)
  | 0 => by
    simp only [pathLength]
    exact continuous_fst.dist continuous_snd.fst
  | k + 1 => by
    simp only [pathLength]
    have h0 : Continuous (fun z : Plane × Plane × (Fin (k+1) → Plane) => z.2.2 0) :=
      (continuous_apply 0).comp (continuous_snd.comp continuous_snd)
    refine (continuous_fst.dist h0).add ?_
    have := (son56_cont k).comp (h0.prodMk (continuous_snd.fst.prodMk
      ((continuous_pi fun j : Fin k => (continuous_apply j.succ).comp (continuous_snd.comp continuous_snd)))))
    exact this

lemma son56_meas (k : ℕ) (p q : Plane) (L : ℝ) :
    MeasurableSet {xs : Fin k → Plane | pathLength k p q xs ≤ L} := by
  have : Continuous (fun xs : Fin k → Plane => pathLength k p q xs) :=
    (son56_cont k).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  exact (isClosed_le this continuous_const).measurableSet

theorem OMA.solution : type_of% @OMA.S_mo_263861.main := by
  constructor
  · intro p q L
    unfold hopVolume
    by_cases h : dist p q ≤ L
    · have : {xs : Fin 0 → Plane | pathLength 0 p q xs ≤ L} = Set.univ := by
        ext xs; simp [pathLength, h]
      rw [this, if_pos h]
      rw [volume_pi, Measure.pi_univ]; simp
    · have : {xs : Fin 0 → Plane | pathLength 0 p q xs ≤ L} = ∅ := by
        ext xs; simp [pathLength, h]
      rw [this, if_neg h]
      simp
  · intro k p q L
    unfold hopVolume
    have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) => Plane) 0
    set t : Set (Plane × (Fin k → Plane)) := {z | dist p z.1 + pathLength k z.1 q z.2 ≤ L} with ht
    have htm : MeasurableSet t := by
      have : Continuous (fun z : Plane × (Fin k → Plane) => dist p z.1 + pathLength k z.1 q z.2) :=
        (continuous_const.dist continuous_fst).add
          ((son56_cont k).comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))
      exact (isClosed_le this continuous_const).measurableSet
    have hpre : {xs : Fin (k+1) → Plane | pathLength (k+1) p q xs ≤ L} =
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => Plane) 0) ⁻¹' t := by
      ext xs
      simp [ht, pathLength, MeasurableEquiv.piFinSuccAbove]
      exact Iff.rfl
    rw [hpre, hmp.measure_preimage_equiv, Measure.volume_eq_prod, Measure.prod_apply htm]
    apply lintegral_congr
    intro x
    congr 1
    ext ys
    simp [ht]
    constructor <;> intro h <;> linarith
