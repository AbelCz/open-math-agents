import OMAStatements.S_mo_511601
import Mathlib

def OMA.E511 : Option ℕ → Option ℕ → Prop
  | none, some k => k = 2
  | some n, some k => k = n + 1
  | _, none => False

def OMA.rho511 : Option ℕ → ℕ
  | none => 0
  | some n => n

def OMA.mu511 : Option ℕ → ℕ
  | none => 0
  | some n => n + 1

theorem OMA.solution : type_of% @OMA.S_mo_511601.main := by
  refine ⟨Option ℕ, OMA.E511, OMA.rho511, ⟨none⟩, ?_, ?_, ?_, ?_⟩
  · intro v
    cases v with
    | none => exact ⟨some 2, rfl⟩
    | some n => exact ⟨some (n + 1), rfl⟩
  · refine Subrelation.wf (r := InvImage (· < ·) OMA.mu511) ?_ (InvImage.wf _ Nat.lt_wfRel.wf)
    intro u v h
    cases u <;> cases v <;> simp [OMA.E511, InvImage, OMA.mu511] at h ⊢ <;> omega
  · intro v
    cases v with
    | none =>
      constructor
      · rintro n ⟨u, hu, -⟩
        cases u <;> simp [OMA.E511] at hu
      · intro b _; exact Nat.zero_le _
    | some k =>
      constructor
      · rintro n ⟨u, hu, rfl⟩
        cases u <;> simp [OMA.E511, OMA.rho511] at hu ⊢
        · omega
        · omega
      · intro b hb
        cases k with
        | zero => exact Nat.zero_le _
        | succ m => exact hb ⟨some m, rfl, rfl⟩
  · rintro ⟨-, h⟩
    obtain ⟨w, hw, hne, -⟩ := h none (by simp [OMA.rho511])
    cases w <;> simp [OMA.E511, OMA.rho511] at hw hne
    subst hw
    exact absurd hne (by decide)
