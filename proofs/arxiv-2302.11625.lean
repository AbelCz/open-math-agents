import OMAStatements.S_arxiv_2302_11625

namespace Fab4AK
open OMA.S_arxiv_2302_11625

theorem normal_iff {K R : Type*} [Field K] [Ring R] [Algebra K R] (φ : R ≃ₐ[K] R) (x : R) :
    IsNormalElement (φ x) ↔ IsNormalElement x := by
  unfold IsNormalElement
  have e1 : Set.range (fun y => φ x * y) = φ '' Set.range (fun y => x * y) := by
    ext z
    simp only [Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨x * φ.symm y, ⟨φ.symm y, rfl⟩, by simp⟩
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨φ y, by simp⟩
  have e2 : Set.range (fun y => y * φ x) = φ '' Set.range (fun y => y * x) := by
    ext z
    simp only [Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨φ.symm y * x, ⟨φ.symm y, rfl⟩, by simp⟩
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨φ y, by simp⟩
  rw [e1, e2]
  exact φ.injective.image_injective.eq_iff

theorem adj_mem {K R : Type*} [Field K] [Ring R] [Algebra K R] (ψ : R ≃ₐ[K] R) (x : R)
    (hx : x ∈ Algebra.adjoin K {x : R | IsNormalElement x}) :
    ψ x ∈ Algebra.adjoin K {x : R | IsNormalElement x} := by
  have h1 : (ψ : R →ₐ[K] R) x ∈ (Algebra.adjoin K {x : R | IsNormalElement x}).map
      (ψ : R →ₐ[K] R) := Subalgebra.mem_map.mpr ⟨x, hx, rfl⟩
  rw [AlgHom.map_adjoin] at h1
  refine Algebra.adjoin_mono ?_ h1
  rintro _ ⟨y, hy, rfl⟩
  exact (normal_iff ψ y).mpr hy

theorem adj_iff {K R : Type*} [Field K] [Ring R] [Algebra K R] (φ : R ≃ₐ[K] R) (x : R) :
    φ x ∈ Algebra.adjoin K {x : R | IsNormalElement x} ↔
      x ∈ Algebra.adjoin K {x : R | IsNormalElement x} := by
  constructor
  · intro h
    have := adj_mem φ.symm _ h
    simpa using this
  · exact adj_mem φ x

theorem S_iff {K R : Type*} [Field K] [Ring R] [Algebra K R] (grade : ℕ → Submodule K R)
    (φ : R ≃ₐ[K] R) (hφ : ∀ d x, φ x ∈ grade d ↔ x ∈ grade d) (d : ℕ) (x : R) :
    φ x ∈ normalPiece grade d ↔ x ∈ normalPiece grade d := by
  unfold normalPiece
  simp only [Submodule.mem_inf, Subalgebra.mem_toSubmodule]
  rw [adj_iff, hφ]

theorem C_iff {K R : Type*} [Field K] [Ring R] [Algebra K R] (T S : Submodule K R)
    (φ : R ≃ₐ[K] R) (hT : ∀ x, φ x ∈ T ↔ x ∈ T) (hS : ∀ x, φ x ∈ S ↔ x ∈ S) (c : K) (x : R) :
    φ x ∈ commonCommuting T S c ↔ x ∈ commonCommuting T S c := by
  show (φ x ∈ T ∧ ∀ y ∈ S, φ x * y = c • (y * φ x)) ↔ (x ∈ T ∧ ∀ y ∈ S, x * y = c • (y * x))
  rw [hT]
  refine and_congr Iff.rfl ?_
  constructor
  · intro h y hy
    have := h (φ y) ((hS y).mpr hy)
    rw [← map_mul, ← map_mul, ← map_smul] at this
    exact φ.injective this
  · intro h y hy
    have hy' : φ.symm y ∈ S := by
      rw [← hS]; simpa using hy
    have := congrArg φ (h (φ.symm y) hy')
    simpa using this

theorem cw_map {K R : Type*} [Field K] [Ring R] [Algebra K R] (S : Submodule K R)
    (φ : R ≃ₐ[K] R) (hS : ∀ x, φ x ∈ S ↔ x ∈ S) (c : K) (x : R) :
    (commutingWith S c x).map φ.toLinearEquiv.toLinearMap = commutingWith S c (φ x) := by
  ext z
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨y, ⟨hy, e⟩, rfl⟩
    refine ⟨(hS y).mpr hy, ?_⟩
    show φ x * φ y = c • (φ y * φ x)
    rw [← map_mul, ← map_mul, ← map_smul, e]
  · rintro ⟨hz, e⟩
    refine ⟨φ.symm z, ⟨?_, ?_⟩, ?_⟩
    · rw [← hS]; simpa using hz
    · apply φ.injective
      simpa using e
    · show φ (φ.symm z) = z
      simp

theorem cw_rank {K R : Type*} [Field K] [Ring R] [Algebra K R] (S : Submodule K R)
    (φ : R ≃ₐ[K] R) (hS : ∀ x, φ x ∈ S ↔ x ∈ S) (c : K) (x : R) :
    Module.rank K (commutingWith S c (φ x)) = Module.rank K (commutingWith S c x) := by
  rw [← cw_map S φ hS c x]
  exact (φ.toLinearEquiv.submoduleMap (commutingWith S c x)).rank_eq.symm

end Fab4AK

open Fab4AK OMA.S_arxiv_2302_11625 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2302_11625.main := by
  intro K R _ _ _ grade _ φ hφ q d ℓ m
  intro S c C γ
  have hS : ∀ x, φ x ∈ S ↔ x ∈ S := S_iff grade φ hφ d
  have hC : ∀ x, φ x ∈ C ↔ x ∈ C := C_iff (grade 1) S φ (hφ 1) hS c
  have hγ : ∀ x, φ x ∈ γ ↔ x ∈ γ := by
    intro x
    show (φ x ∈ grade 1 ∧ Module.rank K (commutingWith S c (φ x)) = (ℓ : Cardinal)) ↔
      (x ∈ grade 1 ∧ Module.rank K (commutingWith S c x) = (ℓ : Cardinal))
    rw [hφ, cw_rank S φ hS c x]
  constructor
  · ext z
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (hC y).mpr hy
    · intro hz
      refine ⟨φ.symm z, ?_, ?_⟩
      · rw [← hC]; simpa using hz
      · show φ (φ.symm z) = z
        simp
  · ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (hγ y).mpr hy
    · intro hz
      refine ⟨φ.symm z, ?_, by simp⟩
      rw [← hγ]; simpa using hz
