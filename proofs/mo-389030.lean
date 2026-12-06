import OMAStatements.S_mo_389030
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_389030.main := by
  refine ⟨?_, ⟨fun x _ => x, fun x => contDiff_const, ?_⟩⟩
  · intro X Y _ _ n m φ ψ hφ hψ f hf
    constructor
    · rintro ⟨F, -, hF⟩
      refine ⟨F, ?_, ?_, ?_⟩
      · intro x t ht
        have h := hF x t ht
        rw [← h.2]; exact (ψ (F x)).map_source h.1
      · intro x
        exact (hF x x (hφ x)).2
      · intro x y t hx hy
        have h1 := hF x t hx
        have h2 := hF y t hy
        rw [← h1.2, ← h2.2, (ψ (F x)).left_inv h1.1, (ψ (F y)).left_inv h2.1]
    · rintro ⟨c, h1, h2, h3⟩
      obtain ⟨F, hFdef⟩ : ∃ F : X → Y, ∀ t, F t = (ψ (c t)).symm (f t (φ t t)) :=
        ⟨_, fun _ => rfl⟩
      have hFx : ∀ x t, t ∈ (φ x).source → F t = (ψ (c x)).symm (f x (φ x t)) := by
        intro x t ht
        rw [hFdef t]; exact h3 t x t (hφ t) ht
      have hFc : ∀ x, F x = c x := by
        intro x
        rw [hFx x x (hφ x), ← h2 x]
        exact (ψ (c x)).left_inv (hψ (c x))
      refine ⟨F, ?_, fun x t ht => ?_⟩
      · rw [continuous_iff_continuousAt]
        intro x0
        have hc : ContinuousOn (fun s => (ψ (c x0)).symm (f x0 (φ x0 s))) (φ x0).source := by
          have hcomp : ContinuousOn (f x0 ∘ φ x0) (φ x0).source :=
            (hf x0).comp (φ x0).continuousOn (fun s hs => (φ x0).map_source hs)
          exact (ψ (c x0)).continuousOn_symm.comp hcomp (fun s hs => h1 x0 s hs)
        have hc2 : ContinuousOn F (φ x0).source := hc.congr (fun s hs => hFx x0 s hs)
        exact hc2.continuousAt ((φ x0).open_source.mem_nhds (hφ x0))
      · rw [hFc x, hFx x t ht]
        exact ⟨(ψ (c x)).map_target (h1 x t ht), (ψ (c x)).right_inv (h1 x t ht)⟩
  · rintro ⟨F, hF⟩
    have a := hF (fun _ => 0) (fun _ => 0)
    have b := hF (fun _ => 1) (fun _ => 0)
    rw [a] at b
    have := congrFun b 0
    simp at this
