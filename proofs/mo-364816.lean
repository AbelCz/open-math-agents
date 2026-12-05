import OMAStatements.S_mo_364816
import Mathlib

namespace OMA.S_mo_364816

theorem tuples_mem {α : Type} (values : List α) (h : ∀ x, x ∈ values) :
    ∀ (n : ℕ) (f : Fin n → α), f ∈ tuples values n := by
  intro n
  induction n with
  | zero => intro f; simp [tuples]; exact Subsingleton.elim _ _
  | succ n ih =>
    intro f
    simp only [tuples, List.mem_flatMap, List.mem_map]
    exact ⟨f 0, h _, Fin.tail f, ih _, Fin.cons_self_tail f⟩

theorem iso_refl {n : ℕ} (R : Relation n) (rd : Bool) (t : Table n) : Isomorphic R rd t t :=
  ⟨1, fun a b => rfl, fun _ => fun a b j m => Iff.rfl⟩

theorem iso_symm {n : ℕ} (R : Relation n) (rd : Bool) {t u : Table n}
    (h : Isomorphic R rd t u) : Isomorphic R rd u t := by
  obtain ⟨σ, h1, h2⟩ := h
  refine ⟨σ.symm, fun a b => ?_, fun hr a b j m => ?_⟩
  · have := h1 (σ.symm a) (σ.symm b); simpa using this.symm
  · have := h2 hr (σ.symm a) (σ.symm b) (σ.symm j) (σ.symm m)
    simpa using this.symm

theorem iso_trans {n : ℕ} (R : Relation n) (rd : Bool) {t u v : Table n}
    (h : Isomorphic R rd t u) (h' : Isomorphic R rd u v) : Isomorphic R rd t v := by
  obtain ⟨σ, h1, h2⟩ := h
  obtain ⟨τ, g1, g2⟩ := h'
  refine ⟨σ.trans τ, fun a b => ?_, fun hr a b j m => ?_⟩
  · simp [h1 a b, g1 (σ a) (σ b)]
  · exact (h2 hr a b j m).trans (g2 hr (σ a) (σ b) (σ j) (σ m))

theorem tbl_eq {n : ℕ} (R : Relation n) (rd : Bool) {t u : Table n}
    (h : Isomorphic R rd t u) :
    (fun v => decide (Isomorphic R rd u v)) = (fun v => decide (Isomorphic R rd t v)) := by
  funext v
  rw [decide_eq_decide]
  exact ⟨fun h' => iso_trans R rd h h', fun h' => iso_trans R rd (iso_symm R rd h) h'⟩

theorem mem_cand {n : ℕ} (R : Relation n) (t : Table n) :
    t ∈ candidates R ↔ Valid R t := by
  unfold candidates
  rw [List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨tuples_mem _ (by
    intro x; exact tuples_mem _ (by intro b; cases b <;> simp) n x) n t, h⟩⟩

theorem mem_reps {n : ℕ} (R : Relation n) (rd : Bool) (t : Table n) :
    t ∈ enumerate R rd ↔ Valid R t ∧
      (candidates R).find? (fun u => decide (Isomorphic R rd t u)) = some t := by
  unfold enumerate
  simp only [List.mem_dedup, List.mem_filter, decide_eq_true_eq, mem_cand]

end OMA.S_mo_364816

open OMA.S_mo_364816 in
theorem OMA.solution : type_of% @OMA.S_mo_364816.main := by
  intro n R rd
  intro reps
  refine ⟨List.nodup_dedup _, fun t ht => ((mem_reps R rd t).1 ht).1, ?_, ?_⟩
  · intro t ht
    have hm : t ∈ candidates R := (mem_cand R t).2 ht
    have hs : ((candidates R).find? (fun u => decide (Isomorphic R rd t u))).isSome = true := by
      rw [List.find?_isSome]; exact ⟨t, hm, by simpa using iso_refl R rd t⟩
    obtain ⟨u0, hu0⟩ := Option.isSome_iff_exists.1 hs
    have h1 := List.find?_some hu0
    have h2 := List.mem_of_find?_eq_some hu0
    simp only [decide_eq_true_eq] at h1
    refine ⟨u0, (mem_reps R rd u0).2 ⟨(mem_cand R u0).1 h2, ?_⟩, h1⟩
    rw [tbl_eq R rd h1]; exact hu0
  · intro t ht u hu h
    have a := ((mem_reps R rd t).1 ht).2
    have b := ((mem_reps R rd u).1 hu).2
    rw [tbl_eq R rd h] at b
    rw [a] at b
    exact Option.some.inj b

