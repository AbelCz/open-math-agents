import OMAStatements.S_mo_250809
import Mathlib

open OMA.S_mo_250809 ProfiniteGrp.ProfiniteCompletion

theorem son18_eval_hom {G H : Type*} [Group G] [Group H] (f : G →* H) (x : ℕ → G)
    (w : List (ℕ × Bool)) : f (evalWord x w) = evalWord (fun i => f (x i)) w := by
  induction w with
  | nil => simp [evalWord]
  | cons a t ih =>
    obtain ⟨i, b⟩ := a
    cases b <;> simp [evalWord, ih]

theorem son18_eval_cont {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (w : List (ℕ × Bool)) : Continuous fun x : ℕ → H => evalWord x w := by
  induction w with
  | nil => simpa [evalWord] using continuous_const
  | cons a t ih =>
    obtain ⟨i, b⟩ := a
    cases b
    · simp only [evalWord]
      exact ((continuous_apply i).mul ih)
    · simp only [evalWord]
      exact ((continuous_apply i).inv.mul ih)

theorem son18_stable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (words : Set (List (ℕ × Bool))) (e : H →* H) (he : Continuous e) :
    (Subgroup.closure (wordValues words : Set H)).topologicalClosure ≤
      ((Subgroup.closure (wordValues words : Set H)).topologicalClosure).comap e := by
  apply Subgroup.topologicalClosure_minimal
  · rw [Subgroup.closure_le]
    rintro g ⟨w, hw, x, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_comap, son18_eval_hom]
    exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨w, hw, _, rfl⟩)
  · exact (Subgroup.isClosed_topologicalClosure _).preimage he

theorem OMA.solution : type_of% @OMA.S_mo_250809.main := by
  intro G words
  have h1 : completedVerbal G words =
      (Subgroup.closure (wordValues words : Set (completion G))).topologicalClosure := by
    apply le_antisymm
    · apply Subgroup.topologicalClosure_minimal _ _ (Subgroup.isClosed_topologicalClosure _)
      · rw [Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
        rintro g ⟨w, hw, x, rfl⟩
        rw [SetLike.mem_coe, Subgroup.mem_comap, son18_eval_hom]
        exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨w, hw, _, rfl⟩)
    · apply Subgroup.topologicalClosure_minimal _ _ (Subgroup.isClosed_topologicalClosure _)
      · rw [Subgroup.closure_le]
        rintro g ⟨w, hw, x, rfl⟩
        have hd : DenseRange (Pi.map fun _ : ℕ => etaFn G) :=
          DenseRange.piMap (fun _ => denseRange G)
        have hcl : IsClosed {y : ℕ → completion G | evalWord y w ∈ completedVerbal G words} :=
          (Subgroup.isClosed_topologicalClosure _).preimage (son18_eval_cont w)
        have hsub : Set.range (Pi.map fun _ : ℕ => etaFn G) ⊆
            {y : ℕ → completion G | evalWord y w ∈ completedVerbal G words} := by
          rintro _ ⟨y, rfl⟩
          show evalWord (fun i => etaFn G (y i)) w ∈ completedVerbal G words
          have : evalWord (fun i => etaFn G (y i)) w = (eta G).hom (evalWord y w) :=
            (son18_eval_hom (eta G).hom y w).symm
          rw [this]
          exact Subgroup.le_topologicalClosure _
            (Subgroup.mem_map_of_mem _ (Subgroup.subset_closure ⟨w, hw, y, rfl⟩))
        have := hcl.closure_subset_iff.2 hsub
        have hx := this (hd.closure_range ▸ Set.mem_univ x)
        exact hx
  refine ⟨h1, ?_⟩
  intro e he he'
  rw [h1]
  apply le_antisymm
  · rw [Subgroup.map_le_iff_le_comap]
    exact son18_stable words e.toMonoidHom he
  · intro g hg
    refine ⟨e.symm g, ?_, by simp⟩
    exact son18_stable words e.symm.toMonoidHom he' hg
