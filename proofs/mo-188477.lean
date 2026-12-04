import OMAStatements.S_mo_188477
import Mathlib

-- Problem: error estimate of linear interpolation in high dimension
-- Upstream: formal-conjectures statements/mo-188477.lean:0 (declaration OMA.S_mo_188477.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- On the hull the two interpolants differ by at most B (compare weighted sums), the hull has
-- volume at most c2 (distribution hypothesis with K = hull), and the interpolants are convex,
-- hence continuous on the interior of the hull, whose frontier is a null set.

open Set MeasureTheory
open OMA.S_mo_188477

namespace OMA

lemma fab_bary {d n : ℕ} (p : Fin n → Space d) (w : Fin n → ℝ) :
    barycenter p w = ∑ i, w i • p i := by
  simp [barycenter, LinearMap.sum_apply]

lemma fab_bdd {d n : ℕ} (p : Fin n → Space d) (f : Space d → ℝ) (x : Space d) :
    BddBelow ((fun w : Fin n → ℝ => ∑ i, w i * f (p i)) ''
      (stdSimplex ℝ (Fin n) ∩ barycenter p ⁻¹' {x})) := by
  refine ⟨∑ i, -|f (p i)|, ?_⟩
  rintro _ ⟨w, ⟨hw, -⟩, rfl⟩
  refine Finset.sum_le_sum (fun i _ => ?_)
  have h0 : 0 ≤ w i := hw.1 i
  have h1 : w i ≤ 1 := by
    rw [← hw.2]; exact Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
  have h2 := neg_abs_le (f (p i))
  have h3 := abs_nonneg (f (p i))
  nlinarith

lemma fab_nonempty {d n : ℕ} (p : Fin n → Space d) (f : Space d → ℝ) (x : Space d)
    (hx : x ∈ sampleHull p) :
    ((fun w : Fin n → ℝ => ∑ i, w i * f (p i)) ''
      (stdSimplex ℝ (Fin n) ∩ barycenter p ⁻¹' {x})).Nonempty := by
  obtain ⟨w, hw, rfl⟩ := hx
  exact ⟨_, w, ⟨hw, rfl⟩, rfl⟩

lemma fab_one_side {d n : ℕ} (p : Fin n → Space d) (f g : Space d → ℝ) (B : ℝ) (x : Space d)
    (hx : x ∈ sampleHull p) (h : ∀ i, f (p i) ≤ g (p i) + B) :
    interpolant p f x ≤ interpolant p g x + B := by
  rw [← sub_le_iff_le_add]
  unfold interpolant
  refine le_csInf (fab_nonempty p g x hx) ?_
  rintro _ ⟨w, hw, rfl⟩
  rw [sub_le_iff_le_add]
  refine (csInf_le (fab_bdd p f x) ⟨w, hw, rfl⟩).trans ?_
  have hsum : ∑ i, w i * (g (p i) + B) = ∑ i, w i * g (p i) + B := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw.1.2, one_mul]
  show ∑ i, w i * f (p i) ≤ ∑ i, w i * g (p i) + B
  rw [← hsum]
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (hw.1.1 i))

lemma fab_abs {d n : ℕ} (p : Fin n → Space d) (f g : Space d → ℝ) (B : ℝ) (x : Space d)
    (hx : x ∈ sampleHull p) (h : ∀ i, |f (p i) - g (p i)| ≤ B) :
    |interpolant p f x - interpolant p g x| ≤ B := by
  rw [abs_le]
  have h1 := fab_one_side p f g B x hx (fun i => by have := (abs_le.mp (h i)).2; linarith)
  have h2 := fab_one_side p g f B x hx (fun i => by have := (abs_le.mp (h i)).1; linarith)
  constructor <;> linarith

lemma fab_hull_convex {d n : ℕ} (p : Fin n → Space d) : Convex ℝ (sampleHull p) :=
  (convex_stdSimplex ℝ (Fin n)).linear_image _

lemma fab_interp_convex {d n : ℕ} (p : Fin n → Space d) (f : Space d → ℝ) :
    ConvexOn ℝ (sampleHull p) (interpolant p f) := by
  refine ⟨fab_hull_convex p, fun x hx y hy a b ha hb hab => ?_⟩
  have key : ∀ s ∈ (fun w : Fin n → ℝ => ∑ i, w i * f (p i)) ''
        (stdSimplex ℝ (Fin n) ∩ barycenter p ⁻¹' {x}),
      ∀ t ∈ (fun w : Fin n → ℝ => ∑ i, w i * f (p i)) ''
        (stdSimplex ℝ (Fin n) ∩ barycenter p ⁻¹' {y}),
      interpolant p f (a • x + b • y) ≤ a * s + b * t := by
    rintro _ ⟨w, ⟨hw, hwx⟩, rfl⟩ _ ⟨w', ⟨hw', hwy⟩, rfl⟩
    have hmem : a • w + b • w' ∈ stdSimplex ℝ (Fin n) ∩ barycenter p ⁻¹' {a • x + b • y} := by
      refine ⟨convex_stdSimplex ℝ (Fin n) hw hw' ha hb hab, ?_⟩
      have h1 : barycenter p w = x := hwx
      have h2 : barycenter p w' = y := hwy
      show barycenter p (a • w + b • w') = a • x + b • y
      rw [map_add, map_smul, map_smul, h1, h2]
    refine (csInf_le (fab_bdd p f _) ⟨_, hmem, rfl⟩).trans (le_of_eq ?_)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum, mul_assoc]
  obtain ⟨s0, hs0⟩ := fab_nonempty p f x hx
  obtain ⟨t0, ht0⟩ := fab_nonempty p f y hy
  have step1 : ∀ t ∈ (fun w : Fin n → ℝ => ∑ i, w i * f (p i)) ''
        (stdSimplex ℝ (Fin n) ∩ barycenter p ⁻¹' {y}),
      interpolant p f (a • x + b • y) ≤ a * interpolant p f x + b * t := by
    intro t ht
    rcases eq_or_lt_of_le ha with ha0 | ha0
    · have := key s0 hs0 t ht
      rw [← ha0] at this ⊢; simpa using this
    · have h1 : (interpolant p f (a • x + b • y) - b * t) / a ≤ interpolant p f x := by
        refine le_csInf (fab_nonempty p f x hx) (fun s hs => ?_)
        rw [div_le_iff₀ ha0]; have := key s hs t ht; linarith
      rw [div_le_iff₀ ha0] at h1; linarith
  show interpolant p f (a • x + b • y) ≤ a * interpolant p f x + b * interpolant p f y
  rcases eq_or_lt_of_le hb with hb0 | hb0
  · have := step1 t0 ht0
    rw [← hb0] at this ⊢; simpa using this
  · have h1 : (interpolant p f (a • x + b • y) - a * interpolant p f x) / b
        ≤ interpolant p f y := by
      refine le_csInf (fab_nonempty p f y hy) (fun t ht => ?_)
      rw [div_le_iff₀ hb0]; have := step1 t ht; linarith
    rw [div_le_iff₀ hb0] at h1; linarith

lemma fab_hull_sub {d n : ℕ} (p : Fin n → Space d) (hp : ∀ i, p i ∈ Set.Icc (0 : Space d) 1) :
    sampleHull p ⊆ Set.Icc 0 1 := by
  rintro _ ⟨w, hw, rfl⟩
  rw [fab_bary]
  exact (convex_Icc (0 : Space d) 1).sum_mem (fun i _ => hw.1 i) hw.2 (fun i _ => hp i)

lemma fab_mem_hull {d n : ℕ} (p : Fin n → Space d) (i : Fin n) : p i ∈ sampleHull p := by
  classical
  refine ⟨Pi.single i 1, single_mem_stdSimplex ℝ i, ?_⟩
  rw [fab_bary]
  simp [Pi.single_apply]

lemma fab_hull_compact {d n : ℕ} (p : Fin n → Space d) : IsCompact (sampleHull p) :=
  (isCompact_stdSimplex ℝ (Fin n)).image (barycenter p).continuous_of_finiteDimensional

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_188477.main := by
  intro d n p f g c₁ c₂ B hn _ hp _ _ hdist hB hfg
  have hcompact := OMA.fab_hull_compact p
  have hmeas : MeasurableSet (sampleHull p) := hcompact.isClosed.measurableSet
  have hconv := OMA.fab_hull_convex p
  have hfin : volume (sampleHull p) ≠ ⊤ := hcompact.measure_lt_top.ne
  have hcount : sampleCount p (sampleHull p) = n := by
    unfold sampleCount
    have h : ∀ i ∈ (Finset.univ : Finset (Fin n)), p i ∈ sampleHull p :=
      fun i _ => OMA.fab_mem_hull p i
    classical
    simp [Finset.filter_true_of_mem h]
  have hn0 : (n:ℝ) ≠ 0 := by
    have : 0 < n := by omega
    exact_mod_cast this.ne'
  have hvol : volume.real (sampleHull p) ≤ c₂ := by
    have := (hdist (sampleHull p) hconv (OMA.fab_hull_sub p hp) (by rw [hcount]; exact hn)).2
    rw [hcount, mul_div_assoc, mul_comm, div_mul_cancel₀ _ hn0] at this
    exact this
  have hb : ∀ x ∈ sampleHull p, (interpolant p f x - interpolant p g x)^2 ≤ B^2 := by
    intro x hx
    have := OMA.fab_abs p f g B x hx hfg
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have hcont : ContinuousOn (fun x => (interpolant p f x - interpolant p g x)^2)
      (interior (sampleHull p)) :=
    ((OMA.fab_interp_convex p f).continuousOn_interior.sub
      (OMA.fab_interp_convex p g).continuousOn_interior).pow 2
  have haesm : AEStronglyMeasurable (fun x => (interpolant p f x - interpolant p g x)^2)
      (volume.restrict (sampleHull p)) := by
    rw [← Measure.restrict_congr_set (interior_ae_eq_of_null_frontier (μ := volume)
      (Convex.addHaar_frontier (μ := volume) hconv))]
    exact hcont.aestronglyMeasurable isOpen_interior.measurableSet
  have hint : IntegrableOn (fun x => (interpolant p f x - interpolant p g x)^2) (sampleHull p) :=
by
    have : IsFiniteMeasure (volume.restrict (sampleHull p)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hcompact.measure_lt_top⟩
    exact Integrable.of_bound haesm (B^2) ((ae_restrict_mem hmeas).mono (fun x hx => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hb x hx))
  refine ⟨hint, ?_⟩
  calc (∫ x in sampleHull p, (interpolant p f x - interpolant p g x)^2)
      ≤ ∫ _ in sampleHull p, B^2 :=
        setIntegral_mono_on hint (integrableOn_const hfin) hmeas hb
    _ = volume.real (sampleHull p) * B^2 := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ c₂ * B^2 := mul_le_mul_of_nonneg_right hvol (sq_nonneg B)
