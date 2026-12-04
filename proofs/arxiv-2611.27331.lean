import OMAStatements.S_arxiv_2611_27331

namespace Fab4R
open OMA.S_arxiv_2611_27331

theorem key {E W V : Type*} [AddCommGroup W] [Module ℂ W]
    [AddCommGroup V] [Module ℂ V] (B : E → V →ₗ[ℂ] V) (A : W →ₗ[ℂ] V)
    (hspan : Submodule.span ℂ (Set.range fun wu : List E × W =>
      wordAction (fun e => B e) wu.1 (A wu.2)) = ⊤)
    (z z' : V →ₗ[ℂ] V) (hA : ∀ w, z (A w) = z' (A w))
    (hz : ∀ e v, z (B e v) = B e (z v)) (hz' : ∀ e v, z' (B e v) = B e (z' v)) : z = z' := by
  apply LinearMap.ext_on hspan
  rintro _ ⟨⟨l, w⟩, rfl⟩
  show z (wordAction (fun e => B e) l (A w)) = z' (wordAction (fun e => B e) l (A w))
  induction l with
  | nil => exact hA w
  | cons e l ih =>
    have h : wordAction (fun e => (B e : V → V)) (e :: l) (A w)
        = B e (wordAction (fun e => (B e : V → V)) l (A w)) := rfl
    rw [h, hz, hz', ih]

end Fab4R

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_27331.main := by
  intro E W V _ _ _ _ B A Adual hspan
  constructor
  · intro g hgA hgB _
    have h := Fab4R.key B A hspan g.toLinearMap LinearMap.id
      (fun w => by
        have := congrArg (fun f : W →ₗ[ℂ] V => f w) hgA
        simpa using this)
      (fun e v => by
        have := congrArg (fun f : V →ₗ[ℂ] V => f v) (hgB e)
        simpa using this)
      (fun e v => rfl)
    apply LinearEquiv.ext
    intro v
    have := congrArg (fun f : V →ₗ[ℂ] V => f v) h
    simpa using this
  · intro z hzA hzB _
    exact Fab4R.key B A hspan z 0
      (fun w => by
        have := congrArg (fun f : W →ₗ[ℂ] V => f w) hzA
        simpa using this)
      (fun e v => by
        have := congrArg (fun f : V →ₗ[ℂ] V => f v) (hzB e)
        simpa using this)
      (fun e v => by simp)
