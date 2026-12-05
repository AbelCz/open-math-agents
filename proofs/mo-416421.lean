import OMAStatements.S_mo_416421
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_416421.main := by
  intro x y
  unfold OMA.S_mo_416421.h₁ OMA.S_mo_416421.h₂ OMA.S_mo_416421.h₃ OMA.S_mo_416421.p₁
    OMA.S_mo_416421.p₂ OMA.S_mo_416421.p₃
  refine ⟨rfl, by ring, by ring⟩
