import OMAStatements.S_arxiv_2607_06688
import Mathlib

open OMA.S_arxiv_2607_06688 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2607_06688.main := by
  intro E K _ _ _ _ _ _ U _hU J hJ ω hω _htame μ p t hp df v hd hdual hflow
  have hcomp := hd.comp_hasDerivAt t hflow
  have hanti : ω (p t) (J v) v = - ω (p t) v (J v) := by
    have h := hω (p t) hp (v + J v)
    have h1 := hω (p t) hp v
    have h2 := hω (p t) hp (J v)
    simp only [map_add, ContinuousLinearMap.add_apply, h1, h2] at h
    linarith
  have hval : -metricSq J (ω (p t) v) (ω (p t) (J v)) v = df (-(J v)) := by
    unfold metricSq
    rw [hJ, ← hdual]
    simp only [map_neg, hanti]
    ring
  rw [hval]
  exact hcomp
