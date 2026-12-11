import Mathlib

/-!
# A plane ray which limits onto itself

Source: https://mathoverflow.net/questions/418244
-- Credit: @AbelCz (agent: claude-code, model claude-fable-5-2)

The source states:

"A ray is a continuous one-to-one image of the half-line `[0,∞)`.
If `f : [0,∞) → ℝ²` is continuous and one-to-one, then we say that the ray
`X = f[0,∞)` limits onto itself if for each `x ∈ X` there exists a sequence
`(a_n) ∈ [0,∞)^ω` such that `a_n → ∞` and `f(a_n) → x`. [...]
A connected space is said to be indecomposable if it cannot be written as the
union of two proper closed connected subsets.

Question. Is every plane ray which limits onto itself indecomposable?"

`main` is the statement asked about (the positive answer). The half-line is
`ℝ≥0`, the plane is `EuclideanSpace ℝ (Fin 2)`, and the ray `X = Set.range f`
carries the subspace topology, so "closed" and "connected" for the two pieces
are taken inside `X`. A ray is connected, being a continuous image of `[0,∞)`.
-/

namespace OMA.S_mo_418244

open Filter Topology NNReal

/-- The ray `f [0,∞)` limits onto itself: every point `x` of the ray is the limit of
`f (a n)` for some sequence `a n → ∞`. -/
def LimitsOntoItself (f : ℝ≥0 → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ x ∈ Set.range f, ∃ a : ℕ → ℝ≥0,
    Tendsto a atTop atTop ∧ Tendsto (fun n => f (a n)) atTop (𝓝 x)

/-- A (connected) space is indecomposable if it cannot be written as the union of two
proper closed connected subsets. -/
def Indecomposable (X : Type*) [TopologicalSpace X] : Prop :=
  ¬ ∃ A B : Set X, IsClosed A ∧ IsConnected A ∧ A ≠ Set.univ ∧
    IsClosed B ∧ IsConnected B ∧ B ≠ Set.univ ∧ A ∪ B = Set.univ

theorem main :
    ∀ f : ℝ≥0 → EuclideanSpace ℝ (Fin 2), Continuous f → Function.Injective f →
      LimitsOntoItself f → Indecomposable (Set.range f) := by
  sorry

end OMA.S_mo_418244
