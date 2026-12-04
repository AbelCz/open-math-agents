import OMAStatements.S_mo_166228
import Mathlib

-- Problem: Probability of 4 Points being in Convex Configuration
-- Upstream: formal-conjectures statements/mo-166228.lean:0 (declaration OMA.S_mo_166228.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Corners are separated from the other three points by a half-plane; the four middle points
-- are midpoints of two other points of the union.

open OMA.S_mo_166228

lemma OMA.fab_nc (S : Set (ℝ × ℝ)) (p : ℝ × ℝ) (a b c : ℝ)
    (hS : ∀ q ∈ S, c ≤ a * q.1 + b * q.2) (hp : a * p.1 + b * p.2 < c) :
    p ∉ convexHull ℝ S := by
  intro hmem
  have hconv : Convex ℝ {q : ℝ × ℝ | c ≤ a * q.1 + b * q.2} := by
    intro x hx y hy s t hs ht hst
    change c ≤ a * (s • x + t • y).1 + b * (s • x + t • y).2
    change c ≤ a * x.1 + b * x.2 at hx
    change c ≤ a * y.1 + b * y.2 at hy
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have hc : c = s * c + t * c := by rw [← add_mul, hst, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left hx hs, mul_le_mul_of_nonneg_left hy ht]
  have h : c ≤ a * p.1 + b * p.2 := convexHull_min (fun q hq => hS q hq) hconv hmem
  linarith

lemma OMA.fab_mid (S : Set (ℝ × ℝ)) (p x y : ℝ × ℝ) (hx : x ∈ S \ {p}) (hy : y ∈ S \ {p})
    (h1 : p.1 = (x.1 + y.1) / 2) (h2 : p.2 = (x.2 + y.2) / 2) : ¬ IsCorner S p := by
  rintro ⟨-, h⟩
  apply h
  have hm := (convex_convexHull ℝ (S \ {p})) (subset_convexHull ℝ _ hx) (subset_convexHull ℝ _ hy)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) + 1/2 = 1)
  have e : p = (1/2:ℝ) • x + (1/2:ℝ) • y := by
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; linarith
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; linarith
  rw [← e] at hm; exact hm

theorem OMA.solution : type_of% @OMA.S_mo_166228.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    simp only [G₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · refine ⟨by simp [G₁], OMA.fab_nc _ _ 1 1 1 ?_ (by norm_num)⟩
      rintro q ⟨hq, hne⟩
      simp only [G₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hq hne
      rcases hq with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | norm_num
    · refine ⟨by simp [G₁], OMA.fab_nc _ _ (-1) 1 0 ?_ (by norm_num)⟩
      rintro q ⟨hq, hne⟩
      simp only [G₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hq hne
      rcases hq with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | norm_num
    · refine ⟨by simp [G₁], OMA.fab_nc _ _ (-1) (-1) (-1) ?_ (by norm_num)⟩
      rintro q ⟨hq, hne⟩
      simp only [G₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hq hne
      rcases hq with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | norm_num
    · refine ⟨by simp [G₁], OMA.fab_nc _ _ 1 (-1) 0 ?_ (by norm_num)⟩
      rintro q ⟨hq, hne⟩
      simp only [G₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hq hne
      rcases hq with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | norm_num
  · intro p hp
    simp only [G₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · refine ⟨by simp [G₂], OMA.fab_nc _ _ 1 1 3 ?_ (by norm_num)⟩
      rintro q ⟨hq, hne⟩
      simp only [G₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hq hne
      rcases hq with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | norm_num
    · refine ⟨by simp [G₂], OMA.fab_nc _ _ (-1) 1 (-2) ?_ (by norm_num)⟩
      rintro q ⟨hq, hne⟩
      simp only [G₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hq hne
      rcases hq with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | norm_num
    · refine ⟨by simp [G₂], OMA.fab_nc _ _ (-1) (-1) (-3) ?_ (by norm_num)⟩
      rintro q ⟨hq, hne⟩
      simp only [G₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hq hne
      rcases hq with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | norm_num
    · refine ⟨by simp [G₂], OMA.fab_nc _ _ 1 (-1) 2 ?_ (by norm_num)⟩
      rintro q ⟨hq, hne⟩
      simp only [G₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hq hne
      rcases hq with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | norm_num
  · intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact OMA.fab_mid _ _ (0, 0) (2, 0) (by simp [G₁, G₂]) (by simp [G₁, G₂])
        (by norm_num) (by norm_num)
    · exact OMA.fab_mid _ _ (0, 1) (2, 1) (by simp [G₁, G₂]) (by simp [G₁, G₂])
        (by norm_num) (by norm_num)
    · exact OMA.fab_mid _ _ (1, 0) (3, 0) (by simp [G₁, G₂]) (by simp [G₁, G₂])
        (by norm_num) (by norm_num)
    · exact OMA.fab_mid _ _ (1, 1) (3, 1) (by simp [G₁, G₂]) (by simp [G₁, G₂])
        (by norm_num) (by norm_num)
