import OMAStatements.S_mo_200550
import Mathlib

open Finset OMA.S_mo_200550

theorem OMA.pad : ∀ (b : ℕ) (l : List Bool), l.length ≤ b →
    ∃ w : Fin b → Option Bool, (List.ofFn w).reduceOption = l := by
  intro b
  induction b with
  | zero =>
    intro l hl
    have : l = [] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨Fin.elim0, by simp [this]⟩
  | succ b ih =>
    intro l hl
    cases l with
    | nil =>
      obtain ⟨w, hw⟩ := ih [] (by simp)
      refine ⟨Fin.cons none w, ?_⟩
      rw [List.ofFn_cons, List.reduceOption_cons_of_none, hw]
    | cons a t =>
      obtain ⟨w, hw⟩ := ih t (by simpa using hl)
      refine ⟨Fin.cons (some a) w, ?_⟩
      rw [List.ofFn_cons, List.reduceOption_cons_of_some, hw]

theorem OMA.solution : type_of% @OMA.S_mo_200550.main := by
  intro data h
  constructor
  · intro b c hc x hx
    have h2 := (Finset.mem_filter.mp hc).2 hx
    obtain ⟨w, -, hw⟩ := Finset.mem_image.mp h2
    exact ⟨_, hw⟩
  · obtain ⟨c0, hc0⟩ := h
    choose! w hw using hc0
    have hB1 : ∀ r j, (c0 r j).natAbs ≤ (Finset.univ : Finset (Fin 7 × Fin 3)).sup
        (fun p => (c0 p.1 p.2).natAbs) := fun r j =>
      Finset.le_sup (f := fun p : Fin 7 × Fin 3 => (c0 p.1 p.2).natAbs) (Finset.mem_univ (r, j))
    have hB2 : ∀ x ∈ data, (w x).length ≤ data.sup (fun x => (w x).length) := fun x hx =>
      Finset.le_sup (f := fun x => (w x).length) hx
    generalize (Finset.univ : Finset (Fin 7 × Fin 3)).sup (fun p => (c0 p.1 p.2).natAbs) = B1 at hB1
    generalize data.sup (fun x => (w x).length) = B2 at hB2
    refine ⟨B1 + B2, c0, ?_⟩
    unfold search
    rw [Finset.mem_filter]
    constructor
    · rw [Fintype.mem_piFinset]
      intro r
      rw [Fintype.mem_piFinset]
      intro j
      rw [Finset.mem_image]
      have h1 := hB1 r j
      refine ⟨(c0 r j + (B1 + B2 : ℕ)).toNat, ?_, ?_⟩
      · rw [Finset.mem_range]
        omega
      · omega
    · intro x hx
      rw [Finset.mem_image]
      obtain ⟨w', hw'⟩ := OMA.pad (B1 + B2) (w x) (by have := hB2 x hx; omega)
      exact ⟨w', Finset.mem_univ _, by rw [hw', hw x hx]⟩
