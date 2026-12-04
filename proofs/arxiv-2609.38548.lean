import OMAStatements.S_arxiv_2609_38548
import Mathlib

namespace Sol
open OMA.S_arxiv_2609_38548
open scoped TensorProduct

theorem gen_inv {V : Type*} [AddCommGroup V] [Module ℂ V] (A : V →ₗ[ℂ] V) :
    ∃ B P : V →ₗ[ℂ] V, B ∘ₗ A = LinearMap.id - P ∧ A ∘ₗ P = 0 := by
  set K := LinearMap.ker A with hK
  set A' : (V ⧸ K) →ₗ[ℂ] V := K.liftQ A le_rfl with hA'
  have hinj : LinearMap.ker A' = ⊥ := Submodule.ker_liftQ_eq_bot _ _ _ le_rfl
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective A' hinj
  obtain ⟨s, hs⟩ := K.mkQ.exists_rightInverse_of_surjective (Submodule.range_mkQ K)
  have hA : A = A' ∘ₗ K.mkQ := (Submodule.liftQ_mkQ K A le_rfl).symm
  refine ⟨s ∘ₗ g, LinearMap.id - s ∘ₗ K.mkQ, ?_, ?_⟩
  · ext v
    have h1 : g (A' (K.mkQ v)) = K.mkQ v := congrArg (fun L => L (K.mkQ v)) hg
    have h2 : A v = A' (K.mkQ v) := by rw [hA]; rfl
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, sub_sub_cancel]
    rw [h2, h1]
  · ext v
    have h1 : K.mkQ (s (K.mkQ v)) = K.mkQ v := congrArg (fun L => L (K.mkQ v)) hs
    have h2 : ∀ w, A w = A' (K.mkQ w) := fun w => by rw [hA]; rfl
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, map_sub,
      LinearMap.zero_apply]
    rw [h2 v, h2 (s (K.mkQ v)), h1, sub_self]

theorem main_proof {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (A : ∀ i, V i →ₗ[ℂ] V i) :
    LinearMap.ker (LinearMap.pi (coordinate A)) =
      LinearMap.range (PiTensorProduct.mapIncl (fun i => LinearMap.ker (A i))) := by
  classical
  choose B P hBP hAP using fun i => gen_inv (A i)
  apply le_antisymm
  · intro x hx
    rw [LinearMap.mem_ker] at hx
    have hx' : ∀ i, coordinate A i x = 0 := fun i => congrFun hx i
    have hp : ∀ i, PiTensorProduct.map
        (Function.update (fun j => (LinearMap.id : V j →ₗ[ℂ] V j)) i (P i)) x = x := by
      intro i
      have h1 : PiTensorProduct.map
          (Function.update (fun j => (LinearMap.id : V j →ₗ[ℂ] V j)) i (B i)) ∘ₗ coordinate A i
          = LinearMap.id - PiTensorProduct.map
            (Function.update (fun j => (LinearMap.id : V j →ₗ[ℂ] V j)) i (P i)) := by
        unfold coordinate
        rw [← PiTensorProduct.map_comp]
        have h2 : (fun j => Function.update (fun j => (LinearMap.id : V j →ₗ[ℂ] V j)) i (B i) j ∘ₗ
            Function.update (fun j => (LinearMap.id : V j →ₗ[ℂ] V j)) i (A i) j)
            = Function.update (fun j => (LinearMap.id : V j →ₗ[ℂ] V j)) i (LinearMap.id - P i) := by
          funext j
          by_cases h : j = i
          · subst h; simp [hBP]
          · simp [h]
        rw [h2]
        have h3 := (PiTensorProduct.mapMultilinear ℂ V V).map_update_sub
          (fun j => (LinearMap.id : V j →ₗ[ℂ] V j)) i LinearMap.id (P i)
        simp only [PiTensorProduct.mapMultilinear_apply] at h3
        rw [h3, Function.update_eq_self, PiTensorProduct.map_id]
      have h4 := congrArg (fun L => L x) h1
      simp only [LinearMap.comp_apply, hx' i, map_zero, LinearMap.sub_apply,
        LinearMap.id_apply] at h4
      exact (sub_eq_zero.mp h4.symm).symm
    have key : ∀ s : Finset ι, x ∈ LinearMap.range (PiTensorProduct.map
        (fun i => if i ∈ s then P i else (LinearMap.id : V i →ₗ[ℂ] V i))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        obtain ⟨y, hy⟩ := ih
        refine ⟨y, ?_⟩
        have h5 : (fun j => if j ∈ insert i s then P j else (LinearMap.id : V j →ₗ[ℂ] V j))
            = fun j => Function.update (fun j => (LinearMap.id : V j →ₗ[ℂ] V j)) i (P i) j ∘ₗ
              (if j ∈ s then P j else LinearMap.id) := by
          funext j
          by_cases h : j = i
          · subst h; simp [hi]
          · simp [h]
        rw [h5, PiTensorProduct.map_comp, LinearMap.comp_apply, hy, hp i]
    obtain ⟨y, hy⟩ := key Finset.univ
    simp only [Finset.mem_univ, if_true] at hy
    have hmem : ∀ i, ∀ v, P i v ∈ LinearMap.ker (A i) := fun i v => by
      rw [LinearMap.mem_ker]; exact congrArg (fun L => L v) (hAP i)
    refine ⟨PiTensorProduct.map (fun i => (P i).codRestrict (LinearMap.ker (A i)) (hmem i)) y, ?_⟩
    rw [PiTensorProduct.mapIncl, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
    have h6 : (fun i => (LinearMap.ker (A i)).subtype ∘ₗ
        (P i).codRestrict (LinearMap.ker (A i)) (hmem i)) = P := by
      funext i; ext v; rfl
    rw [h6, hy]
  · rintro x ⟨y, rfl⟩
    rw [LinearMap.mem_ker]
    funext i
    show coordinate A i (PiTensorProduct.mapIncl (fun i => LinearMap.ker (A i)) y) = 0
    unfold coordinate
    rw [PiTensorProduct.mapIncl, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
    have h7 := (PiTensorProduct.mapMultilinear ℂ (fun j => LinearMap.ker (A j)) V).map_coord_zero
      (m := fun j => Function.update (fun j => (LinearMap.id : V j →ₗ[ℂ] V j)) i (A i) j ∘ₗ
        (LinearMap.ker (A j)).subtype) i (by
          ext v; simp)
    simp only [PiTensorProduct.mapMultilinear_apply] at h7
    rw [h7]; rfl

end Sol

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_38548.main := by
  intro ι _ V _ _ A
  exact Sol.main_proof A
