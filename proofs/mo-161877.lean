import OMAStatements.S_mo_161877

theorem OMA.solution : type_of% @OMA.S_mo_161877.main := by
  rintro ⟨f, hf⟩
  have key : ∀ a : alternatingGroup (Fin 5), a ^ 4 = 1 → a ^ 2 = 1 := by decide +kernel
  have h4 : (f (DihedralGroup.r 1)) ^ 4 = 1 := by
    rw [← map_pow]
    have : (DihedralGroup.r (1 : ZMod 4)) ^ 4 = 1 := by
      rw [DihedralGroup.r_one_pow]; rfl
    rw [this, map_one]
  have h2 : (f (DihedralGroup.r 1)) ^ 2 = 1 := by
    have hc : ∀ c : Multiplicative (ZMod 2), c ^ 2 = 1 := by decide
    have h4' := congrArg Prod.snd h4
    simp only [Prod.pow_snd, Prod.snd_one] at h4'
    have := key _ h4'
    refine Prod.ext ?_ ?_
    · simp only [Prod.pow_fst, Prod.fst_one]; exact hc _
    · simp only [Prod.pow_snd, Prod.snd_one]; exact this
  have : (DihedralGroup.r (1 : ZMod 4)) ^ 2 = 1 := by
    apply hf
    rw [map_pow, h2, map_one]
  rw [DihedralGroup.r_one_pow] at this
  exact absurd (DihedralGroup.r.injEq _ _ ▸ this) (by decide)
