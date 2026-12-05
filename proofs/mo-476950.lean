import OMAStatements.S_mo_476950

theorem OMA.solution : type_of% @OMA.S_mo_476950.main := by
  intro X _ f g hf hg hfg p
  have hfa : ∀ x, f (f x) = f x := fun x => DFunLike.congr_fun hf x
  have hga : ∀ x, g (g x) = g x := fun x => DFunLike.congr_fun hg x
  have hc : ∀ x, f (g x) = g (f x) := fun x => DFunLike.congr_fun hfg x
  have hp : ∀ x, p x = f (g x) := fun x => rfl
  have k1 : ∀ x, g (f (g x)) = f (g x) := fun x => by rw [← hc (g x), hga]
  have k2 : ∀ x, f (g (f x)) = f (g x) := fun x => by rw [← hc x, hfa]
  have pp : p.comp p = p := by
    ext x
    show f (g (f (g x))) = f (g x)
    rw [k1, hfa]
  have pf : p.comp f = p := by
    ext x
    show f (g (f x)) = f (g x)
    exact k2 x
  have pg : p.comp g = p := by
    ext x
    show f (g (g x)) = f (g x)
    rw [hga]
  refine ⟨pp, ?_, pf, pg, ?_⟩
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨?_, ?_⟩
      · show f (f (g y)) = f (g y)
        exact hfa _
      · show g (f (g y)) = f (g y)
        exact k1 y
    · rintro ⟨h1, h2⟩
      refine ⟨x, ?_⟩
      show f (g x) = x
      rw [h2, h1]
  · intro Y _ q
    constructor
    · rintro ⟨h1, h2⟩
      have : q.comp p = (q.comp f).comp g := by ext x; rfl
      rw [this, h1, h2]
    · intro h
      constructor
      · calc q.comp f = (q.comp p).comp f := by rw [h]
          _ = q.comp (p.comp f) := rfl
          _ = q.comp p := by rw [pf]
          _ = q := h
      · calc q.comp g = (q.comp p).comp g := by rw [h]
          _ = q.comp (p.comp g) := rfl
          _ = q.comp p := by rw [pg]
          _ = q := h
