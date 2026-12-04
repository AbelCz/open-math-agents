import OMAStatements.S_mo_75730

-- Problem: Finding smallest ellipsoid that circumscribes over intersection of two ellipsoids
-- Upstream: formal-conjectures statements/mo-75730.lean:0 (declaration OMA.S_mo_75730.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- False as formalized: W = V = 0 gives the whole plane, which no bounded ellipsoid contains.

open Matrix OMA.S_mo_75730 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_75730.main) := by
  intro h
  have huniv : ∀ c : Fin 2 → ℝ, ellipsoid 0 c = Set.univ := by
    intro c
    ext x
    simp [ellipsoid, quadratic]
  obtain ⟨A, z, hA, hsub, -⟩ := h 0 0 0 (fun _ => 1) Matrix.PosSemidef.zero Matrix.PosSemidef.zero
    (by intro hc; have := congrFun hc 0; simp at this)
    (by rw [huniv]; simp) (by rw [huniv]; simp) (by rw [huniv, huniv]; simp)
  rw [huniv, huniv, Set.inter_self] at hsub
  let v : Fin 2 → ℝ := ![1, 0]
  have hv : v ≠ 0 := by
    intro hv0; have := congrFun hv0 0; simp [v] at this
  have hq : 0 < v ⬝ᵥ (A *ᵥ v) := by
    have := hA.dotProduct_mulVec_pos hv
    simpa using this
  set q := v ⬝ᵥ (A *ᵥ v) with hqdef
  let t : ℝ := 1 / q + 1
  have hx := hsub (Set.mem_univ (z + t • v))
  simp only [ellipsoid, quadratic, Set.mem_setOf_eq, add_sub_cancel_left] at hx
  rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    ← hqdef] at hx
  have ht : t * q = 1 + q := by
    simp only [t]; field_simp
  have ht1 : 1 < t := by
    simp only [t]; have : 0 < 1 / q := by positivity
    linarith
  nlinarith
