import OMAStatements.S_mo_393746
import Mathlib

open CategoryTheory

-- Problem: Conditions for exact projective limits for some Mittag-Leffler systems?
-- Upstream: formal-conjectures statements/mo-393746.lean:0 (declaration OMA.S_mo_393746.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_393746.main := by
  intro J R _ _ _ M N h _ _ hcont hsurj hcomp y hy
  have hnat : ∀ {j k : J} (f : j ⟶ k) (x : M.obj j), h.app k (M.map f x) = N.map f (h.app j x) := by
    intro j k f x
    have := congrArg (fun φ => φ x) (h.naturality f)
    simpa using this.symm
  let F : J ⥤ TopCat :=
    { obj := fun j => TopCat.of {x : M.obj j // h.app j x = y j}
      map := fun {j k} f => TopCat.ofHom ⟨fun x => ⟨M.map f x.1, by
          rw [hnat, x.2, hy]⟩, by
          exact (hcont f).comp continuous_subtype_val |>.subtype_mk _⟩
      map_id := by
        intro j; ext x; simp
      map_comp := by
        intro i j k f g; ext x; simp }
  haveI : ∀ j, Nonempty (F.obj j) := fun j => by
    obtain ⟨x, hx⟩ := hsurj j (y j)
    exact ⟨⟨x, hx⟩⟩
  haveI : ∀ j, CompactSpace (F.obj j) := fun j => isCompact_iff_compactSpace.mp (hcomp j (y j))
  haveI : ∀ j, T2Space (F.obj j) := fun j => inferInstanceAs (T2Space {x : M.obj j // h.app j x = y j})
  obtain ⟨u⟩ := TopCat.nonempty_limitCone_of_compact_t2_cofiltered_system F
  refine ⟨fun j => (u.1 j).1, fun {j k} f => ?_, fun j => (u.1 j).2⟩
  have := u.2 f
  exact congrArg Subtype.val this

