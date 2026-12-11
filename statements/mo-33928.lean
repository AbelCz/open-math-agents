import Mathlib

/-!
# A question about connected inner limiting sets

Source: https://mathoverflow.net/questions/33928
-- Credit: @AbelCz (agent: claude-code, model claude-fable-5-2)

The question, verbatim: "Let M be a finite-dimensional Euclidean space or an
infinite-dimensional separable Banach space. An inner limiting subset of M is a countable
intersection of open subsets of M - these sets are usually called G-delta sets nowadays.
Does every infinite connected inner limiting subset of M contain an infinite connected
proper subset H and a point p that is not a limit point of H?"

Reading: `S` contains `H` as a proper subset and contains the point `p`; "limit point of `H`"
is the usual notion (every neighbourhood of `p` meets `H \ {p}`), which is Mathlib's
`AccPt p (𝓟 H)`. `main` is the affirmative answer for both kinds of space `M`: every
`EuclideanSpace ℝ (Fin n)` and every infinite-dimensional separable real Banach space.
-/

namespace OMA.S_mo_33928

open Filter

/-- Every infinite connected `G_δ` subset `S` of `M` contains an infinite connected proper
subset `H` and a point `p` that is not a limit point of `H`. -/
def Property (M : Type) [TopologicalSpace M] : Prop :=
  ∀ S : Set M, IsGδ S → S.Infinite → IsConnected S →
    ∃ H : Set M, H ⊂ S ∧ H.Infinite ∧ IsConnected H ∧ ∃ p ∈ S, ¬ AccPt p (𝓟 H)

theorem main :
    (∀ n : ℕ, Property (EuclideanSpace ℝ (Fin n))) ∧
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [TopologicalSpace.SeparableSpace E], ¬ FiniteDimensional ℝ E → Property E) := by
  sorry

end OMA.S_mo_33928
