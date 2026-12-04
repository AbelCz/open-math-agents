import OMAStatements.S_arxiv_2006_08171
import Mathlib
-- Credit: @AbelCz
open OMA.S_arxiv_2006_08171 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2006_08171.main := by
  intro E _ _ a z N hN
  have key : ∀ i ∈ Finset.Icc 1 N,
      ∑ j ∈ Finset.Icc 1 i, ∑ k ∈ Finset.Icc 1 j, a j k • z k =
        ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 (i + 1 - n), a (n + k - 1) k • z k := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij' (fun p => (⟨p.1 - p.2 + 1, p.2⟩ : Σ _ : ℕ, ℕ))
      (fun q => (⟨q.1 + q.2 - 1, q.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨j, k⟩ h; simp only [Finset.mem_sigma, Finset.mem_Icc] at h ⊢; omega
    · rintro ⟨n, k⟩ h; simp only [Finset.mem_sigma, Finset.mem_Icc] at h ⊢; omega
    · rintro ⟨j, k⟩ h; simp only [Finset.mem_sigma, Finset.mem_Icc] at h
      have : j - k + 1 + k - 1 = j := by omega
      simp [this]
    · rintro ⟨n, k⟩ h; simp only [Finset.mem_sigma, Finset.mem_Icc] at h
      have : n + k - 1 - k + 1 = n := by omega
      simp [this]
    · rintro ⟨j, k⟩ h; simp only [Finset.mem_sigma, Finset.mem_Icc] at h
      have : j - k + 1 + k - 1 = j := by omega
      simp [this]
  refine ⟨key, ?_⟩
  apply Finset.sup_le
  intro i hi
  rw [key i hi]
  refine (nnnorm_sum_le _ _).trans ?_
  push_cast
  gcongr with n hn
  exact Finset.le_sup (f := fun i => ‖∑ k ∈ Finset.Icc 1 (i + 1 - n), a (n + k - 1) k • z k‖₊) hi
