import OMAStatements.S_mo_438478
import Mathlib

-- Problem: Characters of alternating groups
-- Upstream: formal-conjectures statements/mo-438478.lean:0 (declaration OMA.S_mo_438478.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)

namespace OMA.Aux438478

open OMA.S_mo_438478

/-- Enumerate nonincreasing lists of positive parts, each at most `m`, summing to `n`. -/
def partsAux : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, n, _ => if n = 0 then [[]] else []
  | f + 1, n, m =>
    if n = 0 then [[]] else
      (List.range (min m n)).flatMap
        (fun a => (partsAux f (n - (a + 1)) (a + 1)).map (fun t => (a + 1) :: t))

theorem complete : ∀ (f n m : ℕ) (l : List ℕ), n ≤ f → l.Pairwise (· ≥ ·) →
    (∀ x ∈ l, 0 < x) → l.sum = n → (∀ x ∈ l, x ≤ m) → l ∈ partsAux f n m := by
  intro f
  induction f with
  | zero =>
    intro n m l hn hp hpos hsum hm
    have hn0 : n = 0 := by omega
    subst hn0
    cases l with
    | nil => simp [partsAux]
    | cons a t =>
      have := hpos a (by simp)
      simp at hsum
      omega
  | succ f ih =>
    intro n m l hn hp hpos hsum hm
    cases l with
    | nil =>
      simp at hsum
      subst hsum
      simp [partsAux]
    | cons a t =>
      have ha := hpos a (by simp)
      have ham := hm a (by simp)
      simp only [List.sum_cons] at hsum
      have hn0 : n ≠ 0 := by omega
      rw [List.pairwise_cons] at hp
      have ht : t ∈ partsAux f (n - a) a :=
        ih (n - a) a t (by omega) hp.2 (fun x hx => hpos x (by simp [hx])) (by omega)
          (fun x hx => hp.1 x hx)
      simp only [partsAux, if_neg hn0, List.mem_flatMap, List.mem_range, List.mem_map]
      refine ⟨a - 1, by omega, t, ?_, ?_⟩
      · have : a - 1 + 1 = a := by omega
        rw [this]; exact ht
      · have : a - 1 + 1 = a := by omega
        rw [this]

def prodR (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => prodR f n * f n

theorem prodR_eq (f : ℕ → ℕ) (n : ℕ) : prodR f n = ∏ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [prodR]
  | succ n ih => rw [Finset.prod_range_succ, prodR, ih]

def hookDim2 (l : List ℕ) : ℕ :=
  (l.sum).factorial / prodR (fun i => prodR (fun j => hook l i j) (l.getD i 0)) l.length

theorem hookDim_eq (l : List ℕ) : hookDim l = hookDim2 l := by
  simp only [hookDim, hookDim2, hookProd, prodR_eq]

theorem mem_parts {n : ℕ} {l : List ℕ} (h : IsPartition n l) : l ∈ partsAux n n n := by
  obtain ⟨hp, hpos, hsum⟩ := h
  refine complete n n n l le_rfl hp hpos hsum ?_
  intro x hx
  rw [← hsum]
  exact List.single_le_sum (by simp) x hx

set_option maxRecDepth 100000 in
theorem c12 : ∀ l ∈ partsAux 12 12 12,
    ((hookDim2 l = 3696 ↔ l = [6, 3, 1, 1, 1] ∨ l = [5, 2, 2, 1, 1, 1]) ∧ hookDim2 l ≠ 7392) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c13 : ∀ l ∈ partsAux 13 13 13,
    ((hookDim2 l = 6864 ↔ l = [7, 4, 1, 1] ∨ l = [4, 2, 2, 2, 1, 1, 1]) ∧ hookDim2 l ≠ 13728) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c15 : ∀ l ∈ partsAux 15 15 15,
    ((hookDim2 l = 32032 ↔ l = [8, 5, 2] ∨ l = [3, 3, 2, 2, 2, 1, 1, 1]) ∧
      hookDim2 l ≠ 64064) := by
  decide +kernel

end OMA.Aux438478

theorem OMA.solution : type_of% @OMA.S_mo_438478.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro l hl
    rw [OMA.Aux438478.hookDim_eq]
    exact OMA.Aux438478.c12 l (OMA.Aux438478.mem_parts hl)
  · intro l hl
    rw [OMA.Aux438478.hookDim_eq]
    exact OMA.Aux438478.c13 l (OMA.Aux438478.mem_parts hl)
  · intro l hl
    rw [OMA.Aux438478.hookDim_eq]
    exact OMA.Aux438478.c15 l (OMA.Aux438478.mem_parts hl)
