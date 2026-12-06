import OMAStatements.S_mo_138353
import Mathlib

open OMA.S_mo_138353

lemma span_mono' {D n : ℕ} (M : Fin n → Matrix (Fin D) (Fin D) ℂ) {N N' : ℕ} (h : N ≤ N') :
    span_upto M N ≤ span_upto M N' := by
  apply Submodule.span_mono
  rintro P ⟨l, h1, h2, rfl⟩
  exact ⟨l, h1, h2.trans h, rfl⟩

lemma mem_of_len {D n : ℕ} (M : Fin n → Matrix (Fin D) (Fin D) ℂ) (l : List (Fin n))
    (h1 : 1 ≤ l.length) : (l.map M).prod ∈ span_upto M l.length :=
  Submodule.subset_span ⟨l, h1, le_rfl, rfl⟩

lemma stab {D n : ℕ} (M : Fin n → Matrix (Fin D) (Fin D) ℂ) (N : ℕ) (hN : 1 ≤ N)
    (heq : span_upto M (N + 1) = span_upto M N) :
    ∀ l : List (Fin n), 1 ≤ l.length → (l.map M).prod ∈ span_upto M N := by
  have hclosed : ∀ i : Fin n, ∀ P ∈ span_upto M N, M i * P ∈ span_upto M N := by
    intro i P hP
    have hmap : (span_upto M N).map (LinearMap.mulLeft ℂ (M i)) ≤ span_upto M N := by
      unfold span_upto
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨Q, ⟨l, h1, h2, rfl⟩, rfl⟩
      have h3 : (LinearMap.mulLeft ℂ (M i)) ((l.map M).prod) = ((i :: l).map M).prod := by
        simp
      have h4 : ((i :: l).map M).prod ∈ span_upto M (N + 1) :=
        Submodule.subset_span ⟨i :: l, by simp, by simp; omega, rfl⟩
      rw [heq] at h4
      rw [h3]
      exact h4
    exact hmap ⟨P, hP, rfl⟩
  intro l
  induction l with
  | nil => intro h; simp at h
  | cons i l ih =>
    intro _
    rcases l with _ | ⟨j, l'⟩
    · have h5 := mem_of_len M [i] (by simp)
      have := span_mono' M (show 1 ≤ N from hN)
      exact this (by simpa using h5)
    · have := hclosed i _ (ih (by simp))
      simpa using this

theorem OMA.solution : type_of% @OMA.S_mo_138353.main := by
  intro D n M l hl
  by_cases hA : span_upto M 1 = ⊥
  · -- all generators are zero
    have hM : ∀ i, M i = 0 := by
      intro i
      have : M i ∈ span_upto M 1 := by
        have h5 := mem_of_len M [i] (by simp)
        simpa using h5
      rw [hA] at this
      simpa using this
    obtain ⟨i, l', rfl⟩ := List.exists_cons_of_ne_nil (List.length_pos_iff.1 hl)
    simp [hM i]
  · by_cases hD : D = 0
    · subst hD
      have : Subsingleton (Matrix (Fin 0) (Fin 0) ℂ) := inferInstance
      have h0 : (l.map M).prod = 0 := Subsingleton.elim _ _
      rw [h0]; exact Submodule.zero_mem _
    · have hDpos : 1 ≤ D ^ 2 := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero hD)
      have hex : ∃ N, 1 ≤ N ∧ N ≤ D ^ 2 ∧ span_upto M (N + 1) = span_upto M N := by
        by_contra hcon
        push Not at hcon
        have hfin : ∀ k, k ≤ D ^ 2 → k + 1 ≤ Module.finrank ℂ (span_upto M (k + 1)) := by
          intro k
          induction k with
          | zero =>
            intro _
            have h := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.2 hA)
            rw [finrank_bot] at h
            exact h
          | succ k ih =>
            intro hk
            have h1 := ih (by omega)
            have hlt : span_upto M (k + 1) < span_upto M (k + 1 + 1) :=
              lt_of_le_of_ne (span_mono' M (Nat.le_succ _)) (fun h => hcon (k + 1) (by omega) (by omega) h.symm)
            have := Submodule.finrank_lt_finrank_of_lt hlt
            omega
        have h2 := hfin (D ^ 2) le_rfl
        have h3 : Module.finrank ℂ (span_upto M (D ^ 2 + 1)) ≤ D * D := by
          have := Submodule.finrank_le (span_upto M (D ^ 2 + 1))
          simpa [Module.finrank_matrix, sq] using this
        have : D ^ 2 = D * D := sq D
        omega
      obtain ⟨N, hN1, hN2, hN3⟩ := hex
      exact span_mono' M hN2 (stab M N hN1 hN3 l hl)
