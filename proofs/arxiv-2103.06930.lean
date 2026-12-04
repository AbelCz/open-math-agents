import OMAStatements.S_arxiv_2103_06930
import Mathlib

open scoped TensorProduct

open OMA.S_arxiv_2103_06930 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2103_06930.main := by
  intro G _ K U _ _
  apply le_antisymm
  · apply Submodule.span_mono
    apply Set.image_mono
    intro x hx
    exact hx.1
  · rw [Submodule.span_le]
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨n, hn, -, hmem⟩ :=
      Subgroup.exists_pow_mem_of_index_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := U)) k
    have hmem' : k ^ n ∈ K ⊓ U := ⟨K.pow_mem hk n, hmem⟩
    have h1 : classOf (k ^ n) ∈ Submodule.span ℚ (classOf '' (↑(K ⊓ U) : Set G)) :=
      Submodule.subset_span ⟨_, hmem', rfl⟩
    have h2 : classOf (k ^ n) = (n : ℚ) • classOf k := by
      unfold classOf
      rw [map_pow, ofMul_pow, ← natCast_zsmul, TensorProduct.tmul_smul,
        ← Int.cast_smul_eq_zsmul ℚ]
      simp
    have h3 : classOf k = (n : ℚ)⁻¹ • classOf (k ^ n) := by
      rw [h2, smul_smul, inv_mul_cancel₀, one_smul]
      exact_mod_cast hn.ne'
    show classOf k ∈ Submodule.span ℚ (classOf '' (↑(K ⊓ U) : Set G))
    rw [h3]
    exact Submodule.smul_mem _ _ h1
