import OMAStatements.S_mo_292971

open OMA.S_mo_292971 Finset Set

universe u

lemma split_sub_merged (m n r : ℕ) {ι : Type u} (P : Set (ι → ℂ)) :
    Split m n r P ⊆ Merged m n r P := by
  rintro T ⟨x, y, v, hv, hT⟩
  exact ⟨fun a i j => x a i * y a j, v, hv, hT⟩

lemma merged_sub_split_left (m n r : ℕ) {ι : Type u} (P : Set (ι → ℂ)) :
    Merged m n r P ⊆ Split m n (r * m) P := by
  rintro T ⟨M, v, hv, hT⟩
  let e : Fin r × Fin m ≃ Fin (r * m) := finProdFinEquiv
  refine ⟨fun b i => if (e.symm b).2 = i then 1 else 0,
    fun b j => M (e.symm b).1 (e.symm b).2 j, fun b => v (e.symm b).1, fun b => hv _, ?_⟩
  intro i j k
  rw [hT, ← Equiv.sum_comp e]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro i0 _ hi0; simp [hi0]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma merged_sub_split_right (m n r : ℕ) {ι : Type u} (P : Set (ι → ℂ)) :
    Merged m n r P ⊆ Split m n (r * n) P := by
  rintro T ⟨M, v, hv, hT⟩
  let e : Fin r × Fin n ≃ Fin (r * n) := finProdFinEquiv
  refine ⟨fun b i => M (e.symm b).1 i (e.symm b).2,
    fun b j => if (e.symm b).2 = j then 1 else 0, fun b => v (e.symm b).1, fun b => hv _, ?_⟩
  intro i j k
  rw [hT, ← Equiv.sum_comp e]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single j]
  · simp
  · intro j0 _ hj0; simp [hj0]
  · intro h; exact absurd (Finset.mem_univ j) h

lemma merged_sub_split (m n r : ℕ) {ι : Type u} (P : Set (ι → ℂ)) :
    Merged m n r P ⊆ Split m n (r * min m n) P := by
  rcases le_total m n with h | h
  · rw [min_eq_left h]; exact merged_sub_split_left m n r P
  · rw [min_eq_right h]; exact merged_sub_split_right m n r P

lemma det_lowrank (r : ℕ) (X : Matrix (Fin (r + 1)) (Fin r) ℂ) (Y : Matrix (Fin r) (Fin (r + 1)) ℂ) :
    (X * Y).det = 0 := by
  by_contra h
  have hu : IsUnit (X * Y) := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h)
  have h1 := Matrix.rank_of_isUnit (X * Y) hu
  have h2 : (X * Y).rank ≤ X.rank := Matrix.rank_mul_le_left X Y
  have h3 : X.rank ≤ Fintype.card (Fin r) := Matrix.rank_le_card_width X
  simp only [Fintype.card_fin] at h1 h3
  omega

theorem OMA.solution : type_of% @OMA.S_mo_292971.main := by
  intro m n s hm hn d hd
  have ones : (fun _ => (1 : ℂ)) ∈ atoms d := ⟨fun _ _ => 1, fun k => by simp⟩
  let k0 : (t : Fin s) → Fin (d t) := fun t => ⟨0, hd t⟩
  refine ⟨fun r => ⟨split_sub_merged m n r _, merged_sub_split m n r _,
    closure_mono (split_sub_merged m n r _), closure_mono (merged_sub_split m n r _)⟩, ?_, ?_⟩
  · refine ⟨fun _ _ _ => 1, ⟨fun _ _ => 1, fun _ _ => 1, fun _ _ => 1, fun _ => ones, ?_⟩, ?_⟩
    · intro i j k; simp
    · have h0 : Merged m n 0 (atoms d) = {0} := by
        ext T
        simp only [Merged, Set.mem_setOf_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨M, v, -, hT⟩
          funext i j k
          simp [hT]
        · rintro rfl
          exact ⟨fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, fun i j k => by simp⟩
      rw [h0, closure_singleton]
      intro h
      have := congrFun (congrFun (congrFun h ⟨0, hm⟩) ⟨0, hn⟩) k0
      simp at this
  · refine ⟨fun i j _ => if i.val = j.val then 1 else 0,
      ⟨fun _ i j => if i.val = j.val then 1 else 0, fun _ _ => 1, fun _ => ones, ?_⟩, ?_⟩
    · intro i j k; simp
    · intro r hr hmem
      have hrm : r + 1 ≤ m := by have := min_le_left m n; omega
      have hrn : r + 1 ≤ n := by have := min_le_right m n; omega
      let φ : (Fin m → Fin n → ((t : Fin s) → Fin (d t)) → ℂ) → ℂ := fun T =>
        Matrix.det (Matrix.of fun (i j : Fin (r + 1)) => T (Fin.castLE hrm i) (Fin.castLE hrn j) k0)
      have hφ : Continuous φ := by
        refine Continuous.matrix_det ?_
        refine continuous_matrix fun i j => ?_
        exact (continuous_apply k0).comp ((continuous_apply _).comp (continuous_apply _))
      have hclosed : IsClosed (φ ⁻¹' {0}) := isClosed_singleton.preimage hφ
      have hsub : Split m n r (atoms d) ⊆ φ ⁻¹' {0} := by
        rintro T ⟨x, y, v, -, hT⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff, φ]
        have : (Matrix.of fun (i j : Fin (r + 1)) => T (Fin.castLE hrm i) (Fin.castLE hrn j) k0) =
            (Matrix.of fun (i : Fin (r + 1)) (a : Fin r) => x a (Fin.castLE hrm i) * v a k0) *
            (Matrix.of fun (a : Fin r) (j : Fin (r + 1)) => y a (Fin.castLE hrn j)) := by
          ext i j
          simp only [Matrix.of_apply, Matrix.mul_apply, hT]
          exact Finset.sum_congr rfl fun a _ => by ring
        rw [this]
        exact det_lowrank r _ _
      have h0 := closure_minimal hsub hclosed hmem
      simp only [Set.mem_preimage, Set.mem_singleton_iff, φ] at h0
      have hone : (Matrix.of fun (i j : Fin (r + 1)) =>
          (if (Fin.castLE hrm i).val = (Fin.castLE hrn j).val then (1 : ℂ) else 0)) = 1 := by
        ext i j
        simp [Matrix.one_apply, Fin.ext_iff]
      rw [hone, Matrix.det_one] at h0
      exact one_ne_zero h0
