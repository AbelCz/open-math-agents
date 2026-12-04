import OMAStatements.S_arxiv_1807_02627
import Mathlib
-- Credit: @AbelCz
open OMA.S_arxiv_1807_02627 in
theorem gl_formula {A : Type*} [AddCommGroup A] (G : Globular A) (c : Composition G)
    (hc : Strict G c) (i : ℕ) (p : {p : A × A // Matching G i p.1 p.2}) :
    c i p = p.1.1 + p.1.2 - G.boundary true i p.1.1 := by
  obtain ⟨⟨x, y⟩, h⟩ := p
  unfold Matching at h
  have hz : G.boundary false i (y - G.boundary true i x) = 0 := by
    rw [map_sub, G.above false true le_rfl, ← h, sub_self]
  have hl := hc.leftUnit i (y - G.boundary true i x)
  rw [hz] at hl
  have hr := hc.rightUnit i x
  have ha := hc.add i x (G.boundary true i x) x 0 (y - G.boundary true i x) (y - G.boundary true i x)
    hr hl
  rw [add_zero, add_sub_cancel] at ha
  obtain ⟨h', e⟩ := ha
  have : c i ⟨(x, y), h⟩ = x + (y - G.boundary true i x) := e
  show c i ⟨(x, y), h⟩ = x + y - G.boundary true i x
  rw [this]; abel

open OMA.S_arxiv_1807_02627 in
theorem gl_composes {A : Type*} [AddCommGroup A] (G : Globular A) (c : Composition G)
    (hc : ∀ (i : ℕ) (p : {p : A × A // Matching G i p.1 p.2}),
      c i p = p.1.1 + p.1.2 - G.boundary true i p.1.1) (i : ℕ) (x y z : A) :
    Composes G c i x y z ↔ Matching G i x y ∧ z = x + y - G.boundary true i x := by
  constructor
  · rintro ⟨h, e⟩
    refine ⟨h, ?_⟩
    rw [← e]
    exact hc i ⟨(x, y), h⟩
  · rintro ⟨h, e⟩
    exact ⟨h, by rw [e]; exact hc i ⟨(x, y), h⟩⟩

open OMA.S_arxiv_1807_02627 in
theorem gl_strict {A : Type*} [AddCommGroup A] (G : Globular A) (c : Composition G)
    (hc : ∀ (i : ℕ) (p : {p : A × A // Matching G i p.1 p.2}),
      c i p = p.1.1 + p.1.2 - G.boundary true i p.1.1) : Strict G c := by
  have comp := gl_composes G c hc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x
    refine (comp i _ _ _).2 ⟨?_, ?_⟩
    · exact G.above true false le_rfl x
    · rw [G.above true false le_rfl x]; abel
  · intro i x
    refine (comp i _ _ _).2 ⟨?_, ?_⟩
    · exact (G.above false true le_rfl x).symm
    · abel
  · intro i x y z hz
    obtain ⟨h, e⟩ := (comp i _ _ _).1 hz
    unfold Matching at h
    rw [e, map_sub, map_add, G.above false true le_rfl, ← h]
    abel
  · intro i x y z hz
    obtain ⟨h, e⟩ := (comp i _ _ _).1 hz
    rw [e, map_sub, map_add, G.above true true le_rfl]
    abel
  · intro ε i j x y z hij hz
    obtain ⟨h, e⟩ := (comp i _ _ _).1 hz
    unfold Matching at h
    refine (comp i _ _ _).2 ⟨?_, ?_⟩
    · unfold Matching
      rw [G.below true ε hij, G.below false ε hij]; exact h
    · rw [e, map_sub, map_add, G.below true ε hij, G.above ε true hij.le]
  · intro i x y z u v hyz hxu
    obtain ⟨hyz', hu⟩ := (comp i _ _ _).1 hyz
    obtain ⟨hxu', hv⟩ := (comp i _ _ _).1 hxu
    unfold Matching at hyz' hxu'
    have hsu : G.boundary false i u = G.boundary false i y := by
      rw [hu, map_sub, map_add, G.above false true le_rfl, ← hyz']; abel
    have hxy : Matching G i x y := by
      unfold Matching; exact hxu'.trans hsu
    refine ⟨x + y - G.boundary true i x, (comp i _ _ _).2 ⟨hxy, rfl⟩, (comp i _ _ _).2 ⟨?_, ?_⟩⟩
    · unfold Matching
      rw [map_sub, map_add, G.above true true le_rfl]
      rw [hyz']; abel
    · rw [hv, hu, map_sub, map_add, G.above true true le_rfl]
      abel
  · intro i j x y z w a b d hij hj1 hj2 hi
    obtain ⟨hxy, ha⟩ := (comp j _ _ _).1 hj1
    obtain ⟨hzw, hb⟩ := (comp j _ _ _).1 hj2
    obtain ⟨hab, hd⟩ := (comp i _ _ _).1 hi
    unfold Matching at hxy hzw hab
    have hta : G.boundary true i a = G.boundary true i y := by
      rw [ha, map_sub, map_add, G.below true true hij]; abel
    have hsb : G.boundary false i b = G.boundary false i w := by
      rw [hb, map_sub, map_add, G.below false true hij]; abel
    have e0 : G.boundary true i y = G.boundary false i w := by rw [← hta, ← hsb]; exact hab
    have e1 : G.boundary true i x = G.boundary true i y := by
      have := congrArg (G.boundary true i) hxy
      rwa [G.below true true hij, G.below true false hij] at this
    have e2 : G.boundary false i z = G.boundary false i w := by
      have := congrArg (G.boundary false i) hzw
      rwa [G.below false true hij, G.below false false hij] at this
    have mxz : Matching G i x z := by
      unfold Matching; exact e1.trans (e0.trans e2.symm)
    have myw : Matching G i y w := e0
    refine ⟨x + z - G.boundary true i x, y + w - G.boundary true i y,
      (comp i _ _ _).2 ⟨mxz, rfl⟩, (comp i _ _ _).2 ⟨myw, rfl⟩, (comp j _ _ _).2 ⟨?_, ?_⟩⟩
    · unfold Matching
      rw [map_sub, map_sub, map_add, map_add, G.above true true hij.le, G.above false true hij.le,
        hxy, hzw, e1]
    · rw [hd, hta, ha, hb]
      rw [map_sub, map_add, G.above true true hij.le]
      abel
  · intro i x y z x' y' z' h1 h2
    obtain ⟨hm, e⟩ := (comp i _ _ _).1 h1
    obtain ⟨hm', e'⟩ := (comp i _ _ _).1 h2
    unfold Matching at hm hm'
    refine (comp i _ _ _).2 ⟨?_, ?_⟩
    · unfold Matching
      rw [map_add, map_add, hm, hm']
    · rw [e, e', map_add]; abel

open OMA.S_arxiv_1807_02627 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1807_02627.main := by
  intro A B _ _ G H
  refine ⟨?_, fun c hc i p => gl_formula G c hc i p, ?_⟩
  · refine ⟨fun i p => p.1.1 + p.1.2 - G.boundary true i p.1.1,
      gl_strict G _ (fun _ _ => rfl), ?_⟩
    intro c hc
    funext i p
    exact gl_formula G c hc i p
  · intro c d hc hd f hf i x y z hz
    obtain ⟨h, e⟩ := (gl_composes G c (gl_formula G c hc) i x y z).1 hz
    refine (gl_composes H d (gl_formula H d hd) i _ _ _).2 ⟨?_, ?_⟩
    · unfold Matching at h ⊢
      rw [← hf, ← hf, h]
    · rw [e, map_sub, map_add, hf]
