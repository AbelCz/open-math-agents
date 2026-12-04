import OMAStatements.S_arxiv_2312_16776
import Mathlib

-- Credit: @AbelCz

lemma iter_none {α : Type} (g : Option α → Option α) (hg : g none = none) (k : ℕ) :
    g^[k] none = none := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, hg, ih]

lemma igs {α : Type} (g : Option α → Option α) (hg : g none = none) (x y : Option α)
    (hxy : g x = y) (hx : x ≠ none) (m : ℕ) (hm : IsGreatest {k : ℕ | g^[k] y ≠ none} m) :
    IsGreatest {k : ℕ | g^[k] x ≠ none} (m + 1) := by
  refine ⟨?_, ?_⟩
  · show g^[m+1] x ≠ none
    rw [Function.iterate_succ_apply, hxy]; exact hm.1
  · intro k hk
    cases k with
    | zero => exact Nat.zero_le _
    | succ k =>
      have : g^[k] y ≠ none := by
        have : g^[k+1] x ≠ none := hk
        rwa [Function.iterate_succ_apply, hxy] at this
      exact Nat.succ_le_succ (hm.2 this)

lemma ig0 {α : Type} (g : Option α → Option α) (hg : g none = none) (x : Option α) (hx : x ≠ none)
    (h : g x = none) : IsGreatest {k : ℕ | g^[k] x ≠ none} 0 := by
  refine ⟨by simpa using hx, ?_⟩
  intro k hk
  cases k with
  | zero => exact le_rfl
  | succ k =>
    exfalso; apply hk
    show g^[k+1] x = none
    rw [Function.iterate_succ_apply, h, iter_none g hg]

open OMA.S_arxiv_2312_16776 in
lemma iff_gen {n : ℕ} (i j : Fin n) (hij : i ≠ j) (S C : Finset (Fin n)) :
    step i j (some S) = some C ↔ step j i (some C) = some S := by
  have hji : j ≠ i := hij.symm
  constructor
  · intro h
    by_cases hj : j ∈ S
    · by_cases hi : i ∈ S
      · have : C = S.erase j := by simp [step, hi, hj] at h; exact h.symm
        subst this
        simp [step, hij, hi, hj]
      · have : C = insert i S := by simp [step, hi, hj] at h; exact h.symm
        subst this
        simp [step, hi, hj, hij, hji]
    · simp [step, hj] at h
  · intro h
    by_cases hi : i ∈ C
    · by_cases hj : j ∈ C
      · have : S = C.erase i := by simp [step, hi, hj] at h; exact h.symm
        subst this
        simp [step, hji, hi, hj]
      · have : S = insert j C := by simp [step, hi, hj] at h; exact h.symm
        subst this
        simp [step, hi, hj, hij, hji]
    · simp [step, hi] at h

open OMA.S_arxiv_2312_16776 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2312_16776.main := by
  intro n i j h S hS
  have hij : i ≠ j := by intro e; rw [e] at h; omega
  have hji : j ≠ i := hij.symm
  have hnone : ∀ a b : Fin n, step a b none = none := fun _ _ => rfl
  dsimp only
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
  · -- both
    have e1 : step i j (some S) = some (S.erase j) := by simp [step, hi, hj]
    have e2 : step i j (some (S.erase j)) = none := by simp [step]
    have f1 : step j i (some S) = some (S.erase i) := by simp [step, hi, hj]
    have f2 : step j i (some (S.erase i)) = none := by simp [step]
    have hE : IsGreatest {k : ℕ | (step i j)^[k] (some S) ≠ none} 1 :=
      igs _ (hnone _ _) _ _ e1 (by simp) 0 (ig0 _ (hnone _ _) _ (by simp) e2)
    have hF : IsGreatest {k : ℕ | (step j i)^[k] (some S) ≠ none} 1 :=
      igs _ (hnone _ _) _ _ f1 (by simp) 0 (ig0 _ (hnone _ _) _ (by simp) f2)
    simp only [lengthUp, hi, hj, if_true]
    refine ⟨hE, hF, by decide, ?_, ?_, ?_⟩
    · simp [weight, hi, hj]
    · intro C hC
      rcases hC with hC | hC
      · rw [e1] at hC; cases hC
        exact ⟨i, by simp [hij, hi]⟩
      · rw [f1] at hC; cases hC
        exact ⟨j, by simp [hji, hj]⟩
    · intro C
      refine ⟨iff_gen i j hij S C |>.symm.symm, ?_⟩
      intro hC
      rw [e1] at hC; cases hC
      ext x
      by_cases hxj : x = j
      · subst hxj; simp [weight, Pi.single_apply, hj]
      · by_cases hxi : x = i
        · subst hxi; simp [weight, Pi.single_apply, hi, hxj]
        · simp [weight, Pi.single_apply, hxj, hxi, Finset.mem_erase]
  · -- i only
    have f1 : step j i (some S) = some (insert j S) := by simp [step, hi, hj]
    have f2 : step j i (some (insert j S)) = some ((insert j S).erase i) := by simp [step, hi, hj]
    have f3 : step j i (some ((insert j S).erase i)) = none := by simp [step]
    have e1 : step i j (some S) = none := by simp [step, hj]
    have hE : IsGreatest {k : ℕ | (step i j)^[k] (some S) ≠ none} 0 :=
      ig0 _ (hnone _ _) _ (by simp) e1
    have hF : IsGreatest {k : ℕ | (step j i)^[k] (some S) ≠ none} 2 :=
      igs _ (hnone _ _) _ _ f1 (by simp) 1
        (igs _ (hnone _ _) _ _ f2 (by simp) 0 (ig0 _ (hnone _ _) _ (by simp) f3))
    simp only [lengthUp, hi, hj, if_true, if_false]
    refine ⟨hE, hF, by decide, ?_, ?_, ?_⟩
    · simp [weight, hi, hj]
    · intro C hC
      rcases hC with hC | hC
      · rw [e1] at hC; cases hC
      · rw [f1] at hC; cases hC
        exact ⟨j, by simp⟩
    · intro C
      refine ⟨iff_gen i j hij S C, ?_⟩
      intro hC
      rw [e1] at hC; cases hC
  · -- j only
    have e1 : step i j (some S) = some (insert i S) := by simp [step, hi, hj]
    have e2 : step i j (some (insert i S)) = some ((insert i S).erase j) := by simp [step, hj]
    have e3 : step i j (some ((insert i S).erase j)) = none := by simp [step]
    have f1 : step j i (some S) = none := by simp [step, hi]
    have hF : IsGreatest {k : ℕ | (step j i)^[k] (some S) ≠ none} 0 :=
      ig0 _ (hnone _ _) _ (by simp) f1
    have hE : IsGreatest {k : ℕ | (step i j)^[k] (some S) ≠ none} 2 :=
      igs _ (hnone _ _) _ _ e1 (by simp) 1
        (igs _ (hnone _ _) _ _ e2 (by simp) 0 (ig0 _ (hnone _ _) _ (by simp) e3))
    simp only [lengthUp, hi, hj, if_true, if_false]
    refine ⟨hE, hF, by decide, ?_, ?_, ?_⟩
    · simp [weight, hi, hj]
    · intro C hC
      rcases hC with hC | hC
      · rw [e1] at hC; cases hC
        exact ⟨i, by simp⟩
      · rw [f1] at hC; cases hC
    · intro C
      refine ⟨iff_gen i j hij S C, ?_⟩
      intro hC
      rw [e1] at hC; cases hC
      ext x
      by_cases hxi : x = i
      · subst hxi; simp [weight, Pi.single_apply, hi]
      · by_cases hxj : x = j
        · subst hxj; simp [weight, Pi.single_apply, hxi, hj]
        · simp [weight, Pi.single_apply, hxj, hxi]
  · -- neither
    have e1 : step i j (some S) = none := by simp [step, hj]
    have f1 : step j i (some S) = none := by simp [step, hi]
    have hE : IsGreatest {k : ℕ | (step i j)^[k] (some S) ≠ none} 0 :=
      ig0 _ (hnone _ _) _ (by simp) e1
    have hF : IsGreatest {k : ℕ | (step j i)^[k] (some S) ≠ none} 0 :=
      ig0 _ (hnone _ _) _ (by simp) f1
    simp only [lengthUp, hi, hj, if_false]
    refine ⟨hE, hF, by decide, ?_, ?_, ?_⟩
    · simp [weight, hi, hj]
    · intro C hC
      rcases hC with hC | hC
      · rw [e1] at hC; cases hC
      · rw [f1] at hC; cases hC
    · intro C
      refine ⟨iff_gen i j hij S C, ?_⟩
      intro hC
      rw [e1] at hC; cases hC
