import OMAStatements.S_mo_448440
import Mathlib

open OMA.S_mo_448440 in
theorem OMA.solution : type_of% @OMA.S_mo_448440.main := by
  intro G _ _ hbdd H hH r hr
  have hne : (retractChainLengths H).Nonempty := by
    refine ⟨1, by omega, fun _ => H, rfl, fun i hi => by omega⟩
  have key : ∀ k ∈ retractChainLengths H, k + 1 ∈ retractChainLengths (⊤ : Subgroup G) := by
    rintro k ⟨hk, L, hL0, hL⟩
    refine ⟨by omega, fun i => Nat.casesOn i ⊤ (fun j => L j), rfl, ?_⟩
    intro i hi
    cases i with
    | zero =>
      show IsProperRetract (L 0) ⊤
      rw [hL0]
      refine ⟨hH, ?_⟩
      refine ⟨r.comp (Subgroup.topEquiv (G := G)).toMonoidHom, ?_⟩
      intro x
      simpa using hr x
    | succ j =>
      exact hL j (by omega)
  have hbddH : BddAbove (retractChainLengths H) := by
    refine ⟨sSup (retractChainLengths (⊤ : Subgroup G)), fun k hk => ?_⟩
    have := le_csSup hbdd (key k hk)
    omega
  have hmem := Nat.sSup_mem hne hbddH
  have := le_csSup hbdd (key _ hmem)
  show sSup (retractChainLengths H) < sSup (retractChainLengths (⊤ : Subgroup G))
  omega
