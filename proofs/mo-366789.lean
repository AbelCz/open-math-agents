import OMAStatements.S_mo_366789

open OMA.S_mo_366789 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_366789.main := by
  intro h
  let J : Jet := ⟨(0, 0), ⟨0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩
  have hV : J ∈ {J | InV J} := ⟨rfl, rfl⟩
  have hS : J ∈ {J | InS J} := h ▸ hV
  obtain ⟨_, U, W, _, _, hev, hu, hv⟩ := hS
  have e : Dt U =ᶠ[𝓝 J.base] W := hev.mono (fun p hp => hp.1)
  have h1 : fderiv ℝ (Dt U) J.base = fderiv ℝ W J.base := e.fderiv_eq
  have h2 : (coordsAt U J.base).tt = (coordsAt W J.base).t := by
    simp only [coordsAt, Dt]
    rw [h1]
  have h3 := congrArg Coords.tt hu
  have h4 := congrArg Coords.t hv
  rw [h2, h4] at h3
  simp [J] at h3
