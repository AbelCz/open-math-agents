import OMAStatements.S_arxiv_2207_03642
import Mathlib

open OMA.S_arxiv_2207_03642 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2207_03642.main := by
  intro M J _ _ _ _ _ action σ τ hσ
  obtain ⟨hc, hm⟩ := hσ
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨hτc, hτ⟩
    refine ⟨hτc.mul hc, fun g h => ?_⟩
    have h1 := hτ g h
    have h2 := hm g h
    simp only [twist] at h1
    simp only at h2 ⊢
    rw [h1, h2, map_mul]
    group
  · rintro ⟨hτc, hτ⟩
    refine ⟨?_, fun g h => ?_⟩
    · have : τ = fun g => (τ g * σ g) * (σ g)⁻¹ := by
        funext g; group
      rw [this]
      exact hτc.mul hc.inv
    · have h1 := hτ g h
      have h2 := hm g h
      simp only [twist]
      simp only at h1 h2
      rw [h2, map_mul] at h1
      have h3 : τ (g * h) * σ g = τ g * σ g * (action g) (τ h) := by
        have := congrArg (fun z => z * ((action g) (σ h))⁻¹) h1
        beta_reduce at this
        rw [show τ (g * h) * (σ g * (action g) (σ h)) * ((action g) (σ h))⁻¹ = τ (g * h) * σ g by group,
          show τ g * σ g * ((action g) (τ h) * (action g) (σ h)) * ((action g) (σ h))⁻¹ =
            τ g * σ g * (action g) (τ h) by group] at this
        exact this
      have h4 : τ (g * h) = τ (g * h) * σ g * (σ g)⁻¹ := by group
      rw [h4, h3]
      group
  · funext g x
    simp only [twist]
    group
