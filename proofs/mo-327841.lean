import OMAStatements.S_mo_327841

theorem OMA.solution : type_of% @OMA.S_mo_327841.main := by
  intro G V _ _ _ _ _ ρ _ H r hr
  classical
  letI : Fintype H := Fintype.ofFinite H
  letI : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  let P : Module.End ℂ V := (Nat.card H : ℂ)⁻¹ • ∑ h : H, ρ (h : G)
  let F : G → Module.End ℂ V := fun g => ρ g * P * ρ g⁻¹
  have hXeq : ρ.asAlgebraHom (OMA.S_mo_327841.cosetAverage H r) = ∑ q : G ⧸ H, F (r q) := by
    simp [OMA.S_mo_327841.cosetAverage, F, P, map_sum, Representation.asAlgebraHom_single,
      Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, mul_assoc]
  have hPl : ∀ g : G, g ∈ H → ρ g * P = P := by
    intro g hg
    simp only [P, mul_smul_comm, Finset.mul_sum, ← map_mul]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulLeft (⟨g, hg⟩ : H)) _ _ (fun h => by simp)
  have hPr : ∀ g : G, g ∈ H → P * ρ g = P := by
    intro g hg
    simp only [P, smul_mul_assoc, Finset.sum_mul, ← map_mul]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulRight (⟨g, hg⟩ : H)) _ _ (fun h => by simp)
  have hFt : ∀ a t : G, t ∈ H → F (a * t) = F a := by
    intro a t ht
    have e1 : F (a * t) = ρ a * (ρ t * P) * (ρ t⁻¹ * ρ a⁻¹) := by
      simp [F, map_mul, mul_inv_rev, mul_assoc]
    rw [e1, hPl t ht]
    have h2 := hPr t⁻¹ (inv_mem ht)
    simp only [F, mul_assoc]
    rw [← mul_assoc P (ρ t⁻¹), h2]
  have hF : ∀ a b : G, (a : G ⧸ H) = b → F a = F b := by
    intro a b hab
    have h1 : a⁻¹ * b ∈ H := QuotientGroup.eq.mp hab
    have : b = a * (a⁻¹ * b) := by simp
    rw [this, hFt a _ h1]
  have hconj : ∀ g a : G, ρ g * F a * ρ g⁻¹ = F (g * a) := by
    intro g a
    simp [F, map_mul, mul_inv_rev, mul_assoc]
  have hcomm : ∀ g : G, ρ g * (∑ q : G ⧸ H, F (r q)) = (∑ q : G ⧸ H, F (r q)) * ρ g := by
    intro g
    have h1 : ρ g * (∑ q : G ⧸ H, F (r q)) * ρ g⁻¹ = ∑ q : G ⧸ H, F (r q) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      simp only [hconj]
      rw [← Equiv.sum_comp (MulAction.toPerm g) (fun q => F (r q))]
      refine Finset.sum_congr rfl (fun q _ => hF _ _ ?_)
      rw [hr (MulAction.toPerm g q)]
      calc ((g * r q : G) : G ⧸ H) = g • ((r q : G) : G ⧸ H) := rfl
        _ = _ := by rw [hr]; rfl
    calc ρ g * (∑ q : G ⧸ H, F (r q)) = ρ g * (∑ q : G ⧸ H, F (r q)) * ρ g⁻¹ * ρ g := by
          rw [mul_assoc, ← map_mul]; simp
      _ = _ := by rw [h1]
  rw [hXeq]
  obtain ⟨c, hc⟩ := (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := ρ)).2 ⟨∑ q : G ⧸ H, F (r q), fun g => (hcomm g).symm⟩
  have hXc : (∑ q : G ⧸ H, F (r q)) = c • (1 : Module.End ℂ V) := by
    have := congrArg (fun f : Representation.IntertwiningMap ρ ρ => f.toLinearMap) hc
    exact this.symm
  have hinv : ∀ g : G, ρ g * ρ g⁻¹ = 1 := fun g => by rw [← map_mul]; simp
  have htF : ∀ a : G, LinearMap.trace ℂ V (F a) = LinearMap.trace ℂ V P := by
    intro a
    simp only [F]
    rw [LinearMap.trace_mul_comm, ← mul_assoc, ← map_mul]
    simp
  have hPproj : LinearMap.IsProj (Representation.invariants (ρ.comp H.subtype)) P := by
    refine ⟨fun x => ?_, fun x hx => ?_⟩
    · rw [Representation.mem_invariants]
      intro h
      have := congrArg (fun f : Module.End ℂ V => f x) (hPl (h : G) h.2)
      exact this
    · rw [Representation.mem_invariants] at hx
      have hx' : ∀ h : H, ρ (h : G) x = x := fun h => hx h
      have hne : (Fintype.card H : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      simp only [P, LinearMap.smul_apply, LinearMap.sum_apply, hx', Finset.sum_const,
        Finset.card_univ, Nat.card_eq_fintype_card]
      rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hne, one_smul]
  have htP : LinearMap.trace ℂ V P =
      (Module.finrank ℂ (Representation.invariants (ρ.comp H.subtype)) : ℂ) :=
    hPproj.trace
  have hcard : Fintype.card (G ⧸ H) = H.index := by
    rw [Subgroup.index, Nat.card_eq_fintype_card]
  have htr : LinearMap.trace ℂ V (∑ q : G ⧸ H, F (r q)) =
      (H.index : ℂ) * (Module.finrank ℂ (Representation.invariants (ρ.comp H.subtype)) : ℂ) := by
    rw [map_sum]
    simp only [htF, htP, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
  have hV : (Module.finrank ℂ V : ℂ) ≠ 0 := by
    have : Nontrivial V := by
      have h := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule
      exact h
    exact_mod_cast (Module.finrank_pos (R := ℂ) (M := V)).ne'
  rw [hXc] at htr ⊢
  rw [map_smul, LinearMap.trace_one] at htr
  rw [smul_eq_mul] at htr
  congr 1
  field_simp
  linear_combination htr
