import OMAStatements.S_mo_401843

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_401843.main := by
  intro C _ _ D _ _ P _ Q _ _ S _
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨φ, hφ⟩ := Localization.exists_rightFraction Q P.isoModSerre r
    refine ⟨φ.X', φ.s, φ.f, φ.hs, ?_⟩
    rw [← ObjectProperty.SerreClassLocalization.map_eq_zero_iff Q P]
    have h1 : Q.map φ.s ≫ r = Q.map φ.f := by
      rw [hφ]; exact MorphismProperty.RightFraction.map_s_comp_map φ Q (Localization.inverts Q _)
    have h2 : Q.map (φ.f ≫ S.g) = Q.map φ.s := by
      rw [Q.map_comp, ← h1, Category.assoc, hr, Category.comp_id]
    rw [Q.map_sub, h2, sub_self]
  · rintro ⟨X', s, f, hs, hi⟩
    have := Localization.inverts Q P.isoModSerre s hs
    have h0 : Q.map (f ≫ S.g - s) = 0 := (ObjectProperty.SerreClassLocalization.map_eq_zero_iff Q P _).2 hi
    rw [Q.map_sub, sub_eq_zero] at h0
    refine ⟨inv (Q.map s) ≫ Q.map f, ?_⟩
    rw [Category.assoc, ← Q.map_comp, h0]
    simp
