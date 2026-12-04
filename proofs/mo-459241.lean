import OMAStatements.S_mo_459241

theorem OMA.solution : type_of% @OMA.S_mo_459241.main := by
  intro k _ _ p _ _
  refine ⟨Fin 3 → k, inferInstance, inferInstance, inferInstance, ?_⟩
  let σ : Fin 3 ≃ Fin 3 := Equiv.swap 1 2
  let g : (Fin 3 → k) ≃ₐ[k] (Fin 3 → k) :=
    { toFun := fun f i => f (σ i)
      invFun := fun f i => f (σ i)
      left_inv := fun f => by funext i; simp [σ]
      right_inv := fun f => by funext i; simp [σ]
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have hg : ∀ f i, g f i = f (σ i) := fun _ _ => rfl
  refine ⟨g, ?_, ?_, ?_⟩
  · intro h
    have h1 := congrFun (congrArg (fun e : (Fin 3 → k) ≃ₐ[k] (Fin 3 → k) => e (Pi.single 1 1)) h) 1
    simp [hg, σ] at h1
  · ext f i
    simp [hg, σ]
  · intro U hU hd
    let x : (Fin 3 → k) →ₐ[k] k := Pi.evalAlgHom k (fun _ => k) 0
    have hx : ∀ f, x f = f 0 := fun _ => rfl
    let e : Fin 3 → k := Pi.single 0 1
    let pt : PrimeSpectrum (Fin 3 → k) := PrimeSpectrum.comap x.toRingHom ⟨⊥, Ideal.isPrime_bot⟩
    have hmem : ∀ f, f ∈ pt.asIdeal ↔ f 0 = 0 := by
      intro f
      simp [pt, x, Ideal.mem_comap]
    refine ⟨x, ?_, ?_⟩
    · have hne : ((PrimeSpectrum.basicOpen e : Set (PrimeSpectrum (Fin 3 → k)))).Nonempty := by
        refine ⟨pt, ?_⟩
        simp [PrimeSpectrum.mem_basicOpen, hmem, e]
      obtain ⟨P, hPe, hPU⟩ := hd.inter_open_nonempty _ (PrimeSpectrum.basicOpen e).isOpen hne
      have hPe' : e ∉ P.asIdeal := by simpa [PrimeSpectrum.mem_basicOpen] using hPe
      have : P = pt := by
        apply PrimeSpectrum.ext
        ext f
        rw [hmem]
        constructor
        · intro hf
          by_contra h0
          apply hPe'
          have : e = Pi.single 0 (f 0)⁻¹ * f := by
            funext i
            fin_cases i <;> simp [e, h0]
          rw [this]
          exact P.asIdeal.mul_mem_left _ hf
        · intro h0
          have hz : f * e = 0 := by
            funext i
            fin_cases i <;> simp [e, h0]
          have := P.isPrime.mem_or_mem (hz ▸ P.asIdeal.zero_mem : f * e ∈ P.asIdeal)
          tauto
      have h2 : pt ∈ U := this ▸ hPU
      exact h2
    · ext f
      have h0 : σ 0 = 0 := by decide
      simp [hx, hg, h0]
