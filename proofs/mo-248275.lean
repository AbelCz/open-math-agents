import OMAStatements.S_mo_248275
import Mathlib

def son18LT (K : Type) [Field K] : Subalgebra K (Matrix (Fin 2) (Fin 2) K) where
  carrier := {M | M 0 1 = 0}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    simp [ha, hb]
  algebraMap_mem' := by
    intro r
    simp [Algebra.algebraMap_eq_smul_one]
  one_mem' := by simp
  zero_mem' := by simp

def son18I (K : Type) [Field K] : Submodule K (son18LT K) where
  carrier := {x | x.1 1 1 = 0}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    simp [ha, hb]
  zero_mem' := by simp
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_ofPred_eq] at *
    simp [hx]

def son18J (K : Type) [Field K] : Submodule K (son18LT K) where
  carrier := {x | x.1 0 0 = 0}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    simp [ha, hb]
  zero_mem' := by simp
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_ofPred_eq] at *
    simp [hx]

theorem OMA.solution : type_of% @OMA.S_mo_248275.main := by
  intro K _
  refine ⟨son18LT K, inferInstance, inferInstance, son18I K, son18J K, ?_⟩
  have e11 : (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : K)) ∈ son18LT K := by
    show (Matrix.single _ _ (1:K) : Matrix (Fin 2) (Fin 2) K) 0 1 = 0
    simp [Matrix.single_apply]
  have e21 : (Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : K)) ∈ son18LT K := by
    show (Matrix.single _ _ (1:K) : Matrix (Fin 2) (Fin 2) K) 0 1 = 0
    simp [Matrix.single_apply]
  have e22 : (Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : K)) ∈ son18LT K := by
    show (Matrix.single _ _ (1:K) : Matrix (Fin 2) (Fin 2) K) 0 1 = 0
    simp [Matrix.single_apply]
  let E11 : son18LT K := ⟨_, e11⟩
  let E21 : son18LT K := ⟨_, e21⟩
  let E22 : son18LT K := ⟨_, e22⟩
  -- general element decomposition
  have dec : ∀ x : son18LT K, x = x.1 0 0 • E11 + x.1 1 0 • E21 + x.1 1 1 • E22 := by
    intro x
    apply Subtype.ext
    have h01 : x.1 0 1 = 0 := x.2
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E11, E21, E22, h01, Matrix.single_apply]
  have hE11I : E11 ∈ son18I K := by show (Matrix.single (0:Fin 2) (0:Fin 2) (1:K) : Matrix (Fin 2) (Fin 2) K) 1 1 = 0; simp [Matrix.single_apply]
  have hE21I : E21 ∈ son18I K := by show (Matrix.single (1:Fin 2) (0:Fin 2) (1:K) : Matrix (Fin 2) (Fin 2) K) 1 1 = 0; simp [Matrix.single_apply]
  have hE21J : E21 ∈ son18J K := by show (Matrix.single (1:Fin 2) (0:Fin 2) (1:K) : Matrix (Fin 2) (Fin 2) K) 0 0 = 0; simp [Matrix.single_apply]
  have hE22J : E22 ∈ son18J K := by show (Matrix.single (1:Fin 2) (1:Fin 2) (1:K) : Matrix (Fin 2) (Fin 2) K) 0 0 = 0; simp [Matrix.single_apply]
  have hE11E11 : E11 * E11 = E11 := by
    apply Subtype.ext; simp [E11, Matrix.single_mul_single_same]
  have hE21E11 : E21 * E11 = E21 := by
    apply Subtype.ext; simp [E21, E11, Matrix.single_mul_single_same]
  have hE22E22 : E22 * E22 = E22 := by
    apply Subtype.ext; simp [E22, Matrix.single_mul_single_same]
  have hE22E21 : E22 * E21 = E21 := by
    apply Subtype.ext; simp [E21, E22, Matrix.single_mul_single_same]
  have tI : ∀ a x : son18LT K, x ∈ son18I K → a * x ∈ son18I K ∧ x * a ∈ son18I K := by
    intro a x hx
    have hx' : x.1 1 1 = 0 := hx
    have h01 : a.1 0 1 = 0 := a.2
    have h01' : x.1 0 1 = 0 := x.2
    constructor
    · show (a.1 * x.1) 1 1 = 0
      simp [Matrix.mul_apply, Fin.sum_univ_two, hx', h01, h01']
    · show (x.1 * a.1) 1 1 = 0
      simp [Matrix.mul_apply, Fin.sum_univ_two, hx', h01, h01']
  have tJ : ∀ a x : son18LT K, x ∈ son18J K → a * x ∈ son18J K ∧ x * a ∈ son18J K := by
    intro a x hx
    have hx' : x.1 0 0 = 0 := hx
    have h01 : a.1 0 1 = 0 := a.2
    have h01' : x.1 0 1 = 0 := x.2
    constructor
    · show (a.1 * x.1) 0 0 = 0
      simp [Matrix.mul_apply, Fin.sum_univ_two, hx', h01, h01']
    · show (x.1 * a.1) 0 0 = 0
      simp [Matrix.mul_apply, Fin.sum_univ_two, hx', h01, h01']
  have mI : ∀ x ∈ son18I K, x = x.1 0 0 • E11 + x.1 1 0 • E21 := by
    intro x hx
    have : x.1 1 1 = 0 := hx
    conv_lhs => rw [dec x]
    simp [this]
  have mJ : ∀ x ∈ son18J K, x = x.1 1 0 • E21 + x.1 1 1 • E22 := by
    intro x hx
    have : x.1 0 0 = 0 := hx
    conv_lhs => rw [dec x]
    simp [this]
  have mIJ : ∀ x ∈ son18I K ⊓ son18J K, x = x.1 1 0 • E21 := by
    intro x hx
    have h1 : x.1 1 1 = 0 := hx.1
    have h2 : x.1 0 0 = 0 := hx.2
    conv_lhs => rw [dec x]
    simp [h1, h2]
  have hE21IJ : E21 ∈ son18I K ⊓ son18J K := ⟨hE21I, hE21J⟩
  refine ⟨tI, tJ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply le_antisymm
    · rw [Submodule.mul_le]
      intro a ha b hb
      exact (tI a b hb).1
    · intro x hx
      rw [mI x hx]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
      · rw [← hE11E11]; exact Submodule.mul_mem_mul hE11I hE11I
      · rw [← hE21E11]; exact Submodule.mul_mem_mul hE21I hE11I
  · apply le_antisymm
    · rw [Submodule.mul_le]
      intro a ha b hb
      exact (tJ a b hb).1
    · intro x hx
      rw [mJ x hx]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
      · rw [← hE22E21]; exact Submodule.mul_mem_mul hE22J hE21J
      · rw [← hE22E22]; exact Submodule.mul_mem_mul hE22J hE22J
  · rw [eq_bot_iff, Submodule.mul_le]
    intro a ha b hb
    have ha' : a.1 1 1 = 0 := ha
    have hb' : b.1 0 0 = 0 := hb
    have h01 : a.1 0 1 = 0 := a.2
    have h01' : b.1 0 1 = 0 := b.2
    show a * b ∈ (⊥ : Submodule K (son18LT K))
    rw [Submodule.mem_bot]
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ha', hb', h01, h01']
  · apply le_antisymm
    · rw [Submodule.mul_le]
      intro a ha b hb
      exact ⟨(tI a b hb).1, (tJ b a ha).2⟩
    · intro x hx
      rw [mIJ x hx]
      refine Submodule.smul_mem _ _ ?_
      rw [← hE22E21]; exact Submodule.mul_mem_mul hE22J hE21I
  · intro h
    have : E21 ∈ (⊥ : Submodule K (son18LT K)) := h ▸ hE21IJ
    rw [Submodule.mem_bot] at this
    have := congrArg (fun z : son18LT K => z.1 1 0) this
    simp [E21] at this
  · rw [eq_bot_iff, Submodule.mul_le]
    intro a ha b hb
    rw [mIJ a ha, mIJ b hb, Submodule.mem_bot]
    have : E21 * E21 = 0 := by
      apply Subtype.ext; simp [E21, Matrix.single_mul_single_of_ne]
    simp [smul_mul_smul_comm, this]
