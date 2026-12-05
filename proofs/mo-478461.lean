import OMAStatements.S_mo_478461

open CategoryTheory CategoryTheory.Limits SimplexCategory OMA.S_mo_478461 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478461.main) := by
  intro H
  have hinj : Function.Injective (SimplexCategory.δ (2 : Fin 3) : (mk 1) ⟶ (mk 2)).toOrderHom :=
    mono_iff_injective.mp inferInstance
  obtain ⟨⟨U, V, X, S, T, e, f, i, j, g, h, p, q, u, v, s, t, he, hf, hi, hj, hg, hh, hp, hq,
    e1, f1, g1, h1, hpush, hpull, uv, vt⟩, _, _⟩ :=
    (H (mk 0) (mk 1) (mk 1) (mk 2) (SimplexCategory.const (mk 0) (mk 1) 0) (SimplexCategory.const (mk 0) (mk 1) 0)
      (SimplexCategory.δ 2) (SimplexCategory.δ 2) rfl).mp (by rfl)
  have hU : ∀ a b : Fin (U.len + 1), a = b := by
    intro a b
    obtain ⟨x, rfl⟩ := (epi_iff_surjective.mp he) a
    obtain ⟨y, rfl⟩ := (epi_iff_surjective.mp he) b
    rw [Subsingleton.elim (α := Fin 1) x y]
  have key : 𝟙 X = SimplexCategory.const X X (u.toOrderHom 0) := by
    apply hpush.hom_ext
    · apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext x
      simp only [Category.comp_id, comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
        const_apply]
      rw [hU x 0]
    · apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext x
      obtain ⟨y, rfl⟩ := (epi_iff_surjective.mp hf) x
      have h0 := congr_toOrderHom_apply hpush.w 0
      simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply, id_toOrderHom,
        OrderHom.id_coe, id_eq, const_apply] at h0 ⊢
      rw [Subsingleton.elim (α := Fin 1) y 0, ← h0, hU (e.toOrderHom 0) 0]
  have hg' : ∀ a b, g.toOrderHom a = g.toOrderHom b → a = b := by
    intro a b hab
    apply hinj
    have ha := congr_toOrderHom_apply g1 a
    have hb := congr_toOrderHom_apply g1 b
    simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply] at ha hb
    rw [← ha, ← hb, hab]
  have pt : ∀ a : Fin 2, g.toOrderHom a = s.toOrderHom (u.toOrderHom 0) := by
    intro a
    have w : SimplexCategory.const (mk 0) S (g.toOrderHom a) ≫ p =
        SimplexCategory.const (mk 0) T (h.toOrderHom a) ≫ q := by
      rw [const_comp, const_comp]
      have ha := congr_toOrderHom_apply g1 a
      have hb := congr_toOrderHom_apply h1 a
      simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply] at ha hb
      congr 1
      rw [ha, hb]
    have l1 := congr_toOrderHom_apply (hpull.lift_fst _ _ w) 0
    have l2 := congr_toOrderHom_apply key ((hpull.lift _ _ w).toOrderHom 0)
    simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply, const_apply] at l1 l2
    rw [← l1, ← l2]
    rfl
  have := hg' 0 1 (by rw [pt 0, pt 1])
  exact absurd this (by decide)
