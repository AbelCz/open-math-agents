import OMAStatements.S_mo_334446
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_334446.main := by
  intro f₁ f₂ hf₂
  constructor
  · rintro ⟨g, h0, h1, hm, he⟩
    intro S
    exact ⟨g, h0, h1, hm.monotoneOn _, fun x _ => he x⟩
  · intro H
    let A : Finset unitInterval → Set (unitInterval → unitInterval) := fun S =>
      {g | g 0 = 0 ∧ g 1 = 1 ∧ MonotoneOn g (S : Set unitInterval) ∧ ∀ x ∈ S, f₂ (g x) = f₁ x}
    have hA : ∀ S, IsClosed (A S) := by
      intro S
      have e1 : IsClosed {g : unitInterval → unitInterval | g 0 = 0} :=
        isClosed_eq (continuous_apply 0) continuous_const
      have e2 : IsClosed {g : unitInterval → unitInterval | g 1 = 1} :=
        isClosed_eq (continuous_apply 1) continuous_const
      have e3 : IsClosed {g : unitInterval → unitInterval | MonotoneOn g (S : Set unitInterval)} := by
        have : {g : unitInterval → unitInterval | MonotoneOn g (S : Set unitInterval)} =
            ⋂ x ∈ (S : Set unitInterval), ⋂ y ∈ (S : Set unitInterval), ⋂ (_ : x ≤ y), {g | g x ≤ g y} := by
          ext g; simp only [Set.mem_setOf_eq, Set.mem_iInter, MonotoneOn]
        rw [this]
        refine isClosed_biInter fun x _ => isClosed_biInter fun y _ => isClosed_iInter fun _ => ?_
        exact isClosed_le (continuous_apply x) (continuous_apply y)
      have e4 : IsClosed {g : unitInterval → unitInterval | ∀ x ∈ S, f₂ (g x) = f₁ x} := by
        have : {g : unitInterval → unitInterval | ∀ x ∈ S, f₂ (g x) = f₁ x} =
            ⋂ x ∈ (S : Set unitInterval), {g | f₂ (g x) = f₁ x} := by
          ext g; simp
        rw [this]
        exact isClosed_biInter fun x _ => isClosed_eq (hf₂.comp (continuous_apply x)) continuous_const
      exact e1.inter (e2.inter (e3.inter e4))
    have hne := isCompact_univ.inter_iInter_nonempty A hA (fun u => by
      obtain ⟨g, h0, h1, hm, he⟩ := H (u.biUnion id)
      refine ⟨g, Set.mem_univ _, ?_⟩
      simp only [Set.mem_iInter]
      intro S hS
      refine ⟨h0, h1, hm.mono ?_, fun x hx => he x (Finset.mem_biUnion.mpr ⟨S, hS, hx⟩)⟩
      intro x hx
      exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨S, hS, hx⟩))
    obtain ⟨g, -, hg⟩ := hne
    simp only [Set.mem_iInter] at hg
    have hs := hg ∅
    refine ⟨g, hs.1, hs.2.1, ?_, fun x => ?_⟩
    · intro x y hxy
      have := (hg {x, y}).2.2.1 (by simp) (by simp) hxy
      exact this
    · exact (hg {x}).2.2.2 x (by simp)
