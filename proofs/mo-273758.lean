import OMAStatements.S_mo_273758
import Mathlib

open OMA.S_mo_273758

theorem OMA.solution : type_of% @OMA.S_mo_273758.main := by
  intro A H _ _ _ _ π
  constructor
  · rintro ⟨ξ, hξ, huniq⟩
    have hneg : CyclicSeparating π.toAlgHom (-ξ) := by
      refine ⟨?_, ?_⟩
      · have e : (fun a : A => π.toAlgHom a (-ξ)) =
            (fun v : H => -v) ∘ (fun a : A => π.toAlgHom a ξ) := by
          funext a; simp
        have hd : DenseRange (fun a : A => π.toAlgHom a ξ) := hξ.1
        have : DenseRange (fun a : A => π.toAlgHom a (-ξ)) := by
          rw [e]
          exact (Homeomorph.neg H).surjective.denseRange.comp hd (Homeomorph.neg H).continuous
        exact this
      · intro a ha
        apply hξ.2 a
        simpa using ha
    have h1 : -ξ = ξ := huniq _ hneg
    have h2 : ξ + ξ = 0 := by
      nth_rewrite 1 [← h1]; exact neg_add_cancel ξ
    have hξ0 : ξ = 0 := by
      have h3 : (2 : ℂ) • ξ = 0 := by rw [two_smul]; exact h2
      exact (smul_eq_zero.mp h3).resolve_left two_ne_zero
    have hA0 : ∀ a : A, a = 0 := fun a => hξ.2 a (by rw [hξ0]; simp)
    refine ⟨⟨fun a b => by rw [hA0 a, hA0 b]⟩, ⟨fun v w => ?_⟩⟩
    have hsub : (Set.range fun a : A => π.toAlgHom a ξ) ⊆ {0} := by
      rintro _ ⟨a, rfl⟩
      rw [hA0 a]; simp
    have hv : ∀ u : H, u = 0 := by
      intro u
      have hu : u ∈ closure (Set.range fun a : A => π.toAlgHom a ξ) := hξ.1 u
      have := closure_minimal hsub isClosed_singleton hu
      simpa using this
    rw [hv v, hv w]
  · rintro ⟨hA, hH⟩
    refine ⟨0, ⟨?_, fun a _ => Subsingleton.elim _ _⟩, fun ξ _ => Subsingleton.elim _ _⟩
    intro x
    apply subset_closure
    exact ⟨0, Subsingleton.elim _ _⟩
