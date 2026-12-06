import OMAStatements.S_mo_132154
import Mathlib

open Module TensorProduct
open scoped TensorProduct
open OMA.S_mo_132154

lemma evaluate_tmul {K V W : Type} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (v : V) (w : W) (φ : Dual K V) (ψ : Dual K W) :
    evaluate (v ⊗ₜ[K] w) φ ψ = φ v * ψ w := by
  simp [evaluate, TensorProduct.dualDistrib_apply]

lemma lcurry_bij (K : Type) [Field K] (M N P : Type) [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] [AddCommGroup P] [Module K P] :
    Function.Bijective (TensorProduct.lcurry (RingHom.id K) M N P) := by
  constructor
  · intro f g h
    apply TensorProduct.ext'
    intro m n
    have := congrArg (fun F => F m n) h
    simpa using this
  · intro F
    exact ⟨TensorProduct.lift F, by ext m n; simp⟩

theorem OMA.solution : type_of% @OMA.S_mo_132154.main := by
  intro K V W _ _ _ _ _ _ _
  refine ⟨?_, fun v w φ ψ => evaluate_tmul v w φ ψ, ?_⟩
  · unfold evaluate
    have h1 : Function.Bijective (TensorProduct.map (Module.Dual.eval K V) (Module.Dual.eval K W)) := by
      have : TensorProduct.map (Module.Dual.eval K V) (Module.Dual.eval K W)
          = (TensorProduct.congr (Module.evalEquiv K V) (Module.evalEquiv K W)).toLinearMap := by
        apply TensorProduct.ext'
        intro v w
        simp
      rw [this]
      exact (TensorProduct.congr (Module.evalEquiv K V) (Module.evalEquiv K W)).bijective
    have h2 : Function.Bijective (TensorProduct.dualDistrib K (Dual K V) (Dual K W)) :=
      (TensorProduct.dualDistribEquiv K (Dual K V) (Dual K W)).bijective
    exact (lcurry_bij K (Dual K V) (Dual K W) K).comp (h2.comp h1)
  · intro V' W' _ _ _ _ a b t φ ψ
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul v w =>
      rw [TensorProduct.map_tmul, evaluate_tmul, evaluate_tmul]
      rfl
    | add x y hx hy =>
      simp only [map_add, LinearMap.add_apply, hx, hy]
