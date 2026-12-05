import OMAStatements.S_mo_102080
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_102080.main := by
  intro G H _ _ _ _ _ _ _ _ _ _ _ B hB hBc _ _ hAff
  haveI : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  let F : B → C(G, H) := fun x => ⟨fun g => ((g⁻¹ • x : B) : H), by fun_prop⟩
  have hF : Continuous F := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    show Continuous (fun p : B × G => ((p.2⁻¹ • p.1 : B) : H))
    exact continuous_subtype_val.comp (continuous_smul.comp (continuous_snd.inv.prodMk continuous_fst))
  let e : B → Lp H 2 (Measure.haar : Measure G) :=
    fun x => ContinuousMap.toLp 2 (Measure.haar : Measure G) ℝ (F x)
  refine ⟨e, ?_, ?_, ?_, ?_⟩
  · exact (ContinuousMap.toLp 2 (Measure.haar : Measure G) ℝ).continuous.comp hF
  · intro x y hxy
    have h1 : F x = F y := ContinuousMap.toLp_injective _ hxy
    have h2 := congrArg (fun f : C(G, H) => f 1) h1
    simp [F] at h2
    exact Subtype.ext h2
  · intro x y z a b ha hb hab hz
    have : F z = a • F x + b • F y := by
      ext g
      simpa [F] using hAff g⁻¹ x y z a b ha hb hab hz
    show ContinuousMap.toLp 2 (Measure.haar : Measure G) ℝ (F z) = _
    rw [this, map_add, map_smul, map_smul]
  · intro g x y
    have hmp : MeasurePreserving (fun h : G => g⁻¹ * h) (Measure.haar : Measure G)
        (Measure.haar : Measure G) := measurePreserving_mul_left _ g⁻¹
    have hkey : ∀ x : B, e (g • x) =
        Lp.compMeasurePreserving (fun h : G => g⁻¹ * h) hmp (e x) := by
      intro x
      apply Lp.ext
      have h1 : (e (g • x) : G → H) =ᵐ[(Measure.haar : Measure G)] F (g • x) :=
        ContinuousMap.coeFn_toLp _ _
      have h2 : (Lp.compMeasurePreserving (fun h : G => g⁻¹ * h) hmp (e x) : G → H)
          =ᵐ[(Measure.haar : Measure G)] (e x : G → H) ∘ (fun h : G => g⁻¹ * h) :=
        Lp.coeFn_compMeasurePreserving _ _
      have h3 : (e x : G → H) =ᵐ[(Measure.haar : Measure G)] F x :=
        ContinuousMap.coeFn_toLp _ _
      have h4 : ((e x : G → H) ∘ (fun h : G => g⁻¹ * h)) =ᵐ[(Measure.haar : Measure G)]
          (F x : G → H) ∘ (fun h : G => g⁻¹ * h) :=
        hmp.quasiMeasurePreserving.ae_eq_comp h3
      have h5 : (F (g • x) : G → H) = (F x : G → H) ∘ (fun h : G => g⁻¹ * h) := by
        funext h
        simp [F, mul_smul]
      exact h1.trans ((Filter.EventuallyEq.of_eq h5).trans (h4.symm.trans h2.symm))
    rw [dist_eq_norm, dist_eq_norm, hkey, hkey, ← map_sub, Lp.norm_compMeasurePreserving]
