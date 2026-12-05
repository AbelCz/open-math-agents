import OMAStatements.S_mo_392102

open Module
open scoped TensorProduct Matrix
open OMA.S_mo_392102

lemma son52_eval {S R : Type*} [CommRing S] [CommRing R] {d : ℕ}
    (b : Basis (Fin d) ℤ S) (σ : Fin d → S →+* R) (c : Fin d → R) :
    evaluateAll b σ (∑ j, c j • (1 : R) ⊗ₜ[ℤ] b j) = (embeddingMatrix b σ) *ᵥ c := by
  ext i
  simp [evaluateAll, embeddingMatrix, map_sum, Matrix.mulVec, dotProduct, mul_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  simp [Finsupp.single_apply]

lemma son52_range {S R : Type*} [CommRing S] [CommRing R] {d : ℕ}
    (b : Basis (Fin d) ℤ S) (σ : Fin d → S →+* R) (y : Fin d → R) :
    y ∈ Set.range (evaluateAll b σ) ↔ ∃ c : Fin d → R, (embeddingMatrix b σ) *ᵥ c = y := by
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨fun j => (b.baseChange R).repr z j, ?_⟩
    rw [← son52_eval]
    congr 1
    exact (((b.baseChange R).sum_repr z).symm.trans
      (Finset.sum_congr rfl fun j _ => by rw [Basis.baseChange_apply])).symm
  · rintro ⟨c, rfl⟩
    exact ⟨_, son52_eval b σ c⟩

theorem OMA.solution : type_of% @OMA.S_mo_392102.main := by
  intro S R _ _ d b σ A
  refine ⟨?_, ?_⟩
  · intro r s i
    have h : r ⊗ₜ[ℤ] s = ∑ j, (r * ((b.repr s j : ℤ) : R)) • (1 : R) ⊗ₜ[ℤ] b j := by
      conv_lhs => rw [← b.sum_repr s]
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      have e : r * ((b.repr s j : ℤ) : R) = (b.repr s j) • r := by simp [mul_comm]
      rw [e]
      exact (TensorProduct.smul_tmul (b.repr s j) r (b j)).symm
    rw [h, son52_eval]
    simp only [Matrix.mulVec, dotProduct, embeddingMatrix, Matrix.of_apply]
    conv_rhs => rw [← b.sum_repr s]
    simp [map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  · intro hinj y
    rw [son52_range]
    constructor
    · rintro ⟨c, rfl⟩ i
      have : A.adjugate *ᵥ (A *ᵥ c) = A.det • c := by
        rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      rw [this]
      simp
    · intro h
      choose c hc using h
      refine ⟨c, ?_⟩
      have hadj : A.adjugate *ᵥ y = A.det • c := funext hc
      have e : A.det • (A *ᵥ c) = A.det • y := by
        calc A.det • (A *ᵥ c) = A *ᵥ (A.det • c) := by rw [Matrix.mulVec_smul]
          _ = A *ᵥ (A.adjugate *ᵥ y) := by rw [hadj]
          _ = A.det • y := by
            rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
      funext i
      exact hinj (congrFun e i)
