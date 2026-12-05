import OMAStatements.S_mo_372385

theorem OMA.solution : type_of% @OMA.S_mo_372385.main := by
  intro R _ I J
  have hc : (J.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) = I ⊔ J := by
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker, sup_comm]
  have hs : Function.Surjective (Ideal.Quotient.mk I) := Ideal.Quotient.mk_surjective
  have hm : (I ⊔ J).map (Ideal.Quotient.mk I) = J.map (Ideal.Quotient.mk I) := by
    rw [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq]
  have hle : RingHom.ker (Ideal.Quotient.mk I) ≤ I ⊔ J := by
    rw [Ideal.mk_ker]; exact le_sup_left
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [← hm]
    exact Ideal.map_isPrime_of_surjective hs hle
  · rw [← hc]
    exact Ideal.comap_isPrime _ _
  · intro x ⟨n, hx⟩
    obtain ⟨a, rfl⟩ := hs x
    have : a ∈ I ⊔ J := h ⟨n, by
      rw [← hc, Ideal.mem_comap, map_pow]
      exact hx⟩
    rw [← hm]
    exact Ideal.mem_map_of_mem _ this
  · rw [← hc]
    exact Ideal.IsRadical.comap _ h
