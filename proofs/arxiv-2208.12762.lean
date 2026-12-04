import OMAStatements.S_arxiv_2208_12762
import Mathlib

open OMA.S_arxiv_2208_12762 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2208_12762.main := by
  intro S _ F T s φ hT hF
  have hΦ : ∀ K : Subgroup S, φ.mapSubgroup K = K.map φ.toMonoidHom := fun K => rfl
  have hΨ : ∀ K : Subgroup (S × S),
      (φ.prodCongr φ).mapSubgroup K = K.map (φ.prodCongr φ).toMonoidHom := fun K => rfl
  have ha : ∀ P Q : Subgroup S, (φ.prodCongr φ).mapSubgroup (P.prod Q) =
      (φ.mapSubgroup P).prod (φ.mapSubgroup Q) := by
    intro P Q
    rw [hΨ, hΦ, hΦ]
    ext ⟨x, y⟩
    simp only [Subgroup.mem_map, Subgroup.mem_prod]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, h⟩
      have h' : (φ a, φ b) = (x, y) := h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
      exact ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩
    · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩
      exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩
  have hb : ∀ (P : Subgroup S) (t : S), φ.mapSubgroup (P ⊔ Subgroup.closure {t}) =
      φ.mapSubgroup P ⊔ Subgroup.closure {φ t} := by
    intro P t
    rw [hΦ, hΦ, Subgroup.map_sup, MonoidHom.map_closure, Set.image_singleton]
    rfl
  have hc : ∀ (E : Subgroup (S × S)) (t : S),
      (φ t, φ t) ∈ (φ.prodCongr φ).mapSubgroup E ↔ (t, t) ∈ E := by
    intro E t
    rw [hΨ, Subgroup.mem_map]
    constructor
    · rintro ⟨⟨a, b⟩, hE, h⟩
      have h' : (φ a, φ b) = (φ t, φ t) := h
      obtain ⟨h1, h2⟩ := Prod.mk.inj h'
      have e1 : a = t := φ.injective h1
      have e2 : b = t := φ.injective h2
      subst e1
      subst e2
      exact hE
    · intro h
      exact ⟨(t, t), h, rfl⟩
  have he : ∀ R : Subgroup (S × S), ((φ.prodCongr φ).mapSubgroup R).map (MonoidHom.snd S S) =
      φ.mapSubgroup (R.map (MonoidHom.snd S S)) := by
    intro R
    rw [hΨ, hΦ, Subgroup.map_map, Subgroup.map_map]
    rfl
  refine ⟨?_, ?_⟩
  · intro P Q R
    constructor
    · rintro ⟨h1, E', hE', hs, hR⟩
      have hEE : (φ.prodCongr φ).mapSubgroup ((φ.prodCongr φ).mapSubgroup.symm E') = E' :=
        (φ.prodCongr φ).mapSubgroup.apply_symm_apply E'
      refine ⟨(hF P Q R).mp h1, (φ.prodCongr φ).mapSubgroup.symm E', ?_, ?_, ?_⟩
      · apply (hF _ _ _).mp
        rw [hEE, hb, hb]
        exact hE'
      · apply (hc _ _).mp
        rw [hEE]
        exact hs
      · apply (φ.prodCongr φ).mapSubgroup.injective
        rw [hR, map_inf, hEE, ha]
    · rintro ⟨h1, E, hE, hs, hR⟩
      refine ⟨(hF P Q R).mpr h1, (φ.prodCongr φ).mapSubgroup E, ?_, (hc _ _).mpr hs, ?_⟩
      · rw [← hb, ← hb]
        exact (hF _ _ E).mpr hE
      · rw [hR, map_inf, ha]
  · intro R
    unfold weylStabilizerGraph
    rw [hc, he]
    have h1 : (φ.prodCongr φ).mapSubgroup R ∈ F T T ↔ R ∈ F T T := by
      have := hF T T R
      rw [hT] at this
      exact this
    have h2 : φ.mapSubgroup (R.map (MonoidHom.snd S S)) = T ↔ R.map (MonoidHom.snd S S) = T := by
      constructor
      · intro h
        apply φ.mapSubgroup.injective
        rw [h, hT]
      · intro h
        rw [h, hT]
    rw [h1, h2]
