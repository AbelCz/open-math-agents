import OMAStatements.S_arxiv_2111_05782
import Mathlib
-- Credit: @AbelCz
open OMA.S_arxiv_2111_05782 in
theorem pp_comp {V : Type} [Quiver V] (ε : ∀ {u v : V}, Quiver.Hom u v → ZMod 2)
    {a b c : V} (p : Quiver.Path a b) (q : Quiver.Path b c) :
    pathParity ε (p.comp q) = pathParity ε p + pathParity ε q := by
  induction q with
  | nil => simp [pathParity]
  | cons q e ih =>
    simp only [Quiver.Path.comp_cons, pathParity, ih]
    ring

theorem zmod2_dbl (x : ZMod 2) : x + x = 0 := by revert x; decide

open OMA.S_arxiv_2111_05782 in
theorem pp_cob {V : Type} [Quiver V] (ε₁ ε₂ : ∀ {u v : V}, Quiver.Hom u v → ZMod 2)
    (η : V → ZMod 2) (hη : ∀ (u v : V) (e : Quiver.Hom u v), ε₂ e = ε₁ e + η u + η v)
    {a b : V} (p : Quiver.Path a b) :
    pathParity ε₂ p = pathParity ε₁ p + η a + η b := by
  induction p with
  | nil => simp only [pathParity]; rw [add_assoc, zmod2_dbl, add_zero]
  | @cons b c p e ih =>
    simp only [pathParity, ih, hη b c e]
    have key : ∀ x e a b c : ZMod 2, (x + a + b) + (e + b + c) = (x + e) + a + c := by decide
    exact key _ _ _ _ _

open OMA.S_arxiv_2111_05782 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2111_05782.main := by
  intro V _ source sink ε₁ ε₂ hyp
  constructor
  · rintro ⟨η, hη0, hη⟩
    refine ⟨?_, ?_⟩
    · intro s t hs ht p
      have := pp_cob ε₁ ε₂ η hη p
      rw [hη0 s (Or.inl hs), hη0 t (Or.inr ht)] at this
      simpa using this.symm
    · intro v p
      have := pp_cob ε₁ ε₂ η hη p
      rw [add_assoc, zmod2_dbl, add_zero] at this
      exact this.symm
  · rintro ⟨h1, h2⟩
    let pd : ∀ {a b : V}, Quiver.Path a b → ZMod 2 :=
      fun p => pathParity ε₁ p + pathParity ε₂ p
    have hss : ∀ s t, source s → sink t → ∀ p : Quiver.Path s t, pd p = 0 := by
      intro s t hs ht p
      show pathParity ε₁ p + pathParity ε₂ p = 0
      rw [← h1 s t hs ht p]; exact zmod2_dbl _
    have pdcomp : ∀ {a b c : V} (p : Quiver.Path a b) (q : Quiver.Path b c),
        pd (p.comp q) = pd p + pd q := by
      intro a b c p q
      show pathParity ε₁ (p.comp q) + pathParity ε₂ (p.comp q) = _
      rw [pp_comp, pp_comp]
      show _ = pathParity ε₁ p + pathParity ε₂ p + (pathParity ε₁ q + pathParity ε₂ q)
      ring
    have pdcons : ∀ {a b c : V} (p : Quiver.Path a b) (e : Quiver.Hom b c),
        pd (p.cons e) = pd p + (ε₁ e + ε₂ e) := by
      intro a b c p e
      show pathParity ε₁ (p.cons e) + pathParity ε₂ (p.cons e) = _
      simp only [pathParity]
      show _ = pathParity ε₁ p + pathParity ε₂ p + (ε₁ e + ε₂ e)
      ring
    let hB : V → Prop := fun v => (∃ s, source s ∧ Nonempty (Quiver.Path s v)) ∧
      (∃ t, sink t ∧ Nonempty (Quiver.Path v t))
    have ex : ∀ v, ∃ x : ZMod 2, (hB v → ∀ s, source s → ∀ P : Quiver.Path s v, pd P = x) ∧
        (¬ hB v → x = 0) := by
      intro v
      by_cases hv : hB v
      · obtain ⟨⟨s0, hs0, ⟨P0⟩⟩, ⟨t, ht, ⟨Q⟩⟩⟩ := hv
        refine ⟨pd P0, fun _ s hs P => ?_, fun h => absurd ⟨⟨s0, hs0, ⟨P0⟩⟩, ⟨t, ht, ⟨Q⟩⟩⟩ h⟩
        have a1 := hss s t hs ht (P.comp Q)
        have a2 := hss s0 t hs0 ht (P0.comp Q)
        rw [pdcomp] at a1 a2
        have key : ∀ a b c : ZMod 2, a + c = 0 → b + c = 0 → a = b := by decide
        exact key _ _ _ a1 a2
      · exact ⟨0, fun h => absurd h hv, fun _ => rfl⟩
    choose η hη using ex
    refine ⟨η, ?_, ?_⟩
    · intro v hv
      by_cases hb : hB v
      · obtain ⟨⟨s0, hs0, ⟨P0⟩⟩, _⟩ := id hb
        rcases hv with hs | ht
        · rw [← (hη v).1 hb v hs Quiver.Path.nil]
          show pathParity ε₁ Quiver.Path.nil + pathParity ε₂ Quiver.Path.nil = 0
          simp [pathParity]
        · rw [← (hη v).1 hb s0 hs0 P0]
          exact hss s0 v hs0 ht P0
      · exact (hη v).2 hb
    · intro u v e
      obtain ⟨s, t, hs, ht, ⟨P⟩, ⟨Q⟩⟩ := hyp u v e
      have hbu : hB u := ⟨⟨s, hs, ⟨P⟩⟩, ⟨t, ht, ⟨e.toPath.comp Q⟩⟩⟩
      have hbv : hB v := ⟨⟨s, hs, ⟨P.cons e⟩⟩, ⟨t, ht, ⟨Q⟩⟩⟩
      have a1 := (hη u).1 hbu s hs P
      have a2 := (hη v).1 hbv s hs (P.cons e)
      rw [pdcons, a1] at a2
      have key : ∀ x y a b : ZMod 2, y = x + (a + b) → b = a + x + y := by decide
      exact key _ _ _ _ a2.symm
