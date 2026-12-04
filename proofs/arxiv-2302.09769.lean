import OMAStatements.S_arxiv_2302_09769
import Mathlib

-- Credit: @AbelCz
-- Disproof: IsSetTheoretical demands dim W >= 2; W = 0 over the trivial Hopf algebra k is a counterexample.

open scoped TensorProduct
open Coalgebra TensorProduct OMA.S_arxiv_2302_09769

noncomputable section

theorem abel_triv : IsAbelianExtension ℂ ℂ := by
  refine ⟨ℂ, ℂ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    BialgHom.id ℂ ℂ, BialgHom.id ℂ ℂ, ?_, ?_, ?_, ?_⟩
  · exact fun a b h => h
  · exact fun a => ⟨a, rfl⟩
  · ext a
    simp
    show (1:ℂ) ⊗ₜ[ℂ] a = a ⊗ₜ[ℂ] (1:ℂ)
    calc (1:ℂ) ⊗ₜ[ℂ] a = (1:ℂ) ⊗ₜ[ℂ] (a • (1:ℂ)) := by simp
      _ = a • ((1:ℂ) ⊗ₜ[ℂ] (1:ℂ)) := TensorProduct.tmul_smul _ _ _
      _ = a ⊗ₜ[ℂ] (1:ℂ) := by rw [TensorProduct.smul_tmul']; simp
  · ext a
    simp
    exact Iff.rfl

def Mtriv : YetterDrinfeld (k := ℂ) (A := ℂ) (V := PUnit) where
  action := Algebra.ofId ℂ _
  coaction := 0
  counital := fun v => Subsingleton.elim _ _
  coassociative := fun v => by simp
  compatibility := fun a v => by
    simp [compatibilityLeft, compatibilityRight]

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2302_09769.main) := by
  intro h
  obtain ⟨n, b, r, h2, -⟩ := h ℂ inferInstance inferInstance inferInstance ℂ inferInstance inferInstance
    inferInstance abel_triv PUnit inferInstance inferInstance inferInstance Mtriv
  have := b.injective (a₁ := ⟨0, by omega⟩) (a₂ := ⟨1, by omega⟩) (Subsingleton.elim _ _)
  simp at this
