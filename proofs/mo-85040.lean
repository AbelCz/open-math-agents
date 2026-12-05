import OMAStatements.S_mo_85040
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_85040.main := by
  refine ⟨?_, ?_⟩
  · intro G _ _ _ f
    refine and_congr_right fun _ => ?_
    constructor
    · intro hf S
      have hc : Continuous (fun g : G → G => fun x : S => g x) :=
        continuous_pi fun x => continuous_apply _
      have := map_mem_closure hc hf (by
        rintro _ ⟨n, rfl⟩
        exact ⟨n, rfl⟩ : Set.MapsTo _ (Set.range fun n : ℤ => fun x : G => x ^ n)
          (Set.range fun n : ℤ => fun x : S => (x : G) ^ n))
      exact this
    · intro h
      rw [mem_closure_iff]
      intro U hU hfU
      obtain ⟨I, u, hu, hIU⟩ := isOpen_pi_iff.1 hU f hfU
      have hS := h I
      have ho : IsOpen {g : I → G | ∀ i : I, g i ∈ u i} := by
        have : {g : I → G | ∀ i : I, g i ∈ u i} = Set.pi Set.univ (fun i : I => u i) := by
          ext g; simp
        rw [this]
        exact isOpen_set_pi Set.finite_univ (fun i _ => (hu i i.2).1)
      obtain ⟨_, hmem, n, rfl⟩ := mem_closure_iff.1 hS _ ho (fun i => (hu i i.2).2)
      exact ⟨fun x => x ^ n, hIU fun i hi => hmem ⟨i, hi⟩, n, rfl⟩
  · intro G _ _ _ Y _ k
    constructor
    · intro hk x
      exact (continuous_apply x).comp (continuous_subtype_val.comp hk)
    · intro h
      refine Continuous.subtype_mk (continuous_pi h) _
