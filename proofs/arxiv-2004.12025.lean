import OMAStatements.S_arxiv_2004_12025
import Mathlib

namespace OMA.S_arxiv_2004_12025

private lemma bnd (χ : ℝ → ℝ) (hodd : Function.Odd χ) (hI : ∀ s, χ s ∈ Set.Icc (-1) 1)
    (hm : ∀ s ≤ -1, χ s = -1) (hp : ∀ s ≥ 1, χ s = 1)
    (hlo : ∀ s ∈ Set.Icc (-1) 0, χ s ≤ s) (hhi : ∀ s ∈ Set.Icc 0 1, s ≤ χ s)
    (a b : ℝ) (hab : a ≤ b) :
    a ≤ regularize χ a b ∧ regularize χ a b ≤ b ∧ (0 ≤ a → regularize χ a b = b) ∧
    (b ≤ 0 → regularize χ a b = a) ∧
    (a ≤ 0 → 0 ≤ b → a + b ≤ 0 → regularize χ a b ≤ a + b) ∧
    (a ≤ 0 → 0 ≤ b → 0 ≤ a + b → a + b ≤ regularize χ a b) := by
  by_cases hab' : a = b
  · subst hab'
    have hF : regularize χ a a = a := by unfold regularize; ring
    rw [hF]
    refine ⟨le_refl _, le_refl _, fun _ => rfl, fun _ => rfl, ?_, ?_⟩ <;> intros <;> linarith
  · have hlt : a < b := lt_of_le_of_ne hab hab'
    have hd : 0 < b - a := by linarith
    have hh : 0 < (b - a) / 2 := by linarith
    have ht : (b - a) / 2 * ((b + a) / (b - a)) = (b + a) / 2 := by field_simp
    have hc := hI ((b + a) / (b - a))
    obtain ⟨hc1, hc2⟩ := hc
    unfold regularize
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · nlinarith
    · nlinarith
    · intro ha
      have : 1 ≤ (b + a) / (b - a) := by rw [le_div_iff₀ hd]; linarith
      rw [hp _ this]; ring
    · intro hb
      have : (b + a) / (b - a) ≤ -1 := by rw [div_le_iff₀ hd]; linarith
      rw [hm _ this]; ring
    · intro ha hb hs
      have h1 : -1 ≤ (b + a) / (b - a) := by rw [le_div_iff₀ hd]; linarith
      have h2 : (b + a) / (b - a) ≤ 0 := by rw [div_le_iff₀ hd]; linarith
      have h3 := hlo _ ⟨h1, h2⟩
      have h4 := mul_le_mul_of_nonneg_left h3 hh.le
      rw [ht] at h4
      linarith
    · intro ha hb hs
      have h1 : 0 ≤ (b + a) / (b - a) := by rw [le_div_iff₀ hd]; linarith
      have h2 : (b + a) / (b - a) ≤ 1 := by rw [div_le_iff₀ hd]; linarith
      have h3 := hhi _ ⟨h1, h2⟩
      have h4 := mul_le_mul_of_nonneg_left h3 hh.le
      rw [ht] at h4
      linarith

private lemma fin1 (a b z F G : ℝ) (hab : a ≤ b) (hbz : b < z)
    (f1 : a ≤ F) (f2 : F ≤ b) (f3 : 0 ≤ a → F = b) (f4 : b ≤ 0 → F = a)
    (f5 : a ≤ 0 → 0 ≤ b → a + b ≤ 0 → F ≤ a + b) (f6 : a ≤ 0 → 0 ≤ b → 0 ≤ a + b → a + b ≤ F)
    (g1 : a ≤ G) (g2 : G ≤ z) (g3 : 0 ≤ a → G = z) (g4 : z ≤ 0 → G = a)
    (g5 : a ≤ 0 → 0 ≤ z → a + z ≤ 0 → G ≤ a + z) (g6 : a ≤ 0 → 0 ≤ z → 0 ≤ a + z → a + z ≤ G) :
    |G - F| ≤ 2 * |z| := by
  rcases le_or_gt z 0 with hz | hz
  · rw [g4 hz, f4 (by linarith)]
    simp
  · rw [abs_of_pos hz]
    rcases le_total 0 a with h1 | h1 <;> rcases le_total 0 b with h2 | h2 <;>
      rcases le_total 0 (a + b) with h3 | h3 <;> rcases le_total 0 (a + z) with h4 | h4 <;>
      (try have e1 := f3 (by linarith)) <;> (try have e2 := f4 (by linarith)) <;>
      (try have e3 := f5 (by linarith) (by linarith) (by linarith)) <;>
      (try have e4 := f6 (by linarith) (by linarith) (by linarith)) <;>
      (try have e5 := g3 (by linarith)) <;>
      (try have e7 := g5 (by linarith) (by linarith) (by linarith)) <;>
      (try have e8 := g6 (by linarith) (by linarith) (by linarith)) <;>
      (rw [abs_le]; constructor <;> linarith)

private lemma fin2 (a b z F G : ℝ) (hab : a ≤ b) (hza : z < a)
    (f1 : a ≤ F) (f2 : F ≤ b) (f3 : 0 ≤ a → F = b) (f4 : b ≤ 0 → F = a)
    (f5 : a ≤ 0 → 0 ≤ b → a + b ≤ 0 → F ≤ a + b) (f6 : a ≤ 0 → 0 ≤ b → 0 ≤ a + b → a + b ≤ F)
    (g1 : z ≤ G) (g2 : G ≤ b) (g3 : 0 ≤ z → G = b) (g4 : b ≤ 0 → G = z)
    (g5 : z ≤ 0 → 0 ≤ b → z + b ≤ 0 → G ≤ z + b) (g6 : z ≤ 0 → 0 ≤ b → 0 ≤ z + b → z + b ≤ G) :
    |G - F| ≤ 2 * |z| := by
  rcases le_or_gt 0 z with hz | hz
  · rw [g3 hz, f3 (by linarith)]
    simp
  · rw [abs_of_neg hz]
    rcases le_total 0 a with h1 | h1 <;> rcases le_total 0 b with h2 | h2 <;>
      rcases le_total 0 (a + b) with h3 | h3 <;> rcases le_total 0 (z + b) with h4 | h4 <;>
      (try have e1 := f3 (by linarith)) <;> (try have e2 := f4 (by linarith)) <;>
      (try have e3 := f5 (by linarith) (by linarith) (by linarith)) <;>
      (try have e4 := f6 (by linarith) (by linarith) (by linarith)) <;>
      (try have e5 := g4 (by linarith)) <;>
      (try have e7 := g5 (by linarith) (by linarith) (by linarith)) <;>
      (try have e8 := g6 (by linarith) (by linarith) (by linarith)) <;>
      (rw [abs_le]; constructor <;> linarith)

private lemma minmax : ∀ (xs : List ℝ) (a b : ℝ), xs.min? = some a → xs.max? = some b → a ≤ b := by
  intro xs
  induction xs with
  | nil => intro a b h; simp at h
  | cons y ys ih =>
    intro a b h1 h2
    rw [List.min?_cons] at h1
    rw [List.max?_cons] at h2
    cases hmin : ys.min? with
    | none =>
      have hnil : ys = [] := List.min?_eq_none_iff.mp hmin
      subst hnil
      simp at h1 h2
      rw [← h1, ← h2]
    | some a0 =>
      cases hmax : ys.max? with
      | none =>
        have hnil : ys = [] := List.max?_eq_none_iff.mp hmax
        subst hnil
        simp at hmin
      | some b0 =>
        have h0 := ih a0 b0 hmin hmax
        rw [hmin] at h1
        rw [hmax] at h2
        simp only [Option.elim, Option.some.injEq] at h1 h2
        rw [← h1, ← h2]
        exact (min_le_left _ _).trans (le_max_left _ _)

end OMA.S_arxiv_2004_12025

open OMA.S_arxiv_2004_12025 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2004_12025.main := by
  intro χ _ hodd hI hm hp _ hlo hhi z xs
  have B := bnd χ hodd hI hm hp hlo hhi
  cases xs with
  | nil =>
    have h1 : multiplier χ [z] = regularize χ z z := by
      unfold multiplier; simp
    have h2 : multiplier χ [] = 0 := by
      unfold multiplier; simp
    have h3 : regularize χ z z = z := by unfold regularize; ring
    rw [h1, h2, h3, sub_zero]
    linarith [abs_nonneg z]
  | cons y ys =>
    obtain ⟨a, ha⟩ : ∃ a, (y :: ys).min? = some a := ⟨_, List.min?_cons⟩
    obtain ⟨b, hb⟩ : ∃ b, (y :: ys).max? = some b := ⟨_, List.max?_cons⟩
    have hab := minmax _ a b ha hb
    have h1 : multiplier χ (y :: ys) = regularize χ a b := by
      unfold multiplier; rw [ha, hb]
    have h2 : multiplier χ (z :: y :: ys) = regularize χ (min z a) (max z b) := by
      unfold multiplier
      rw [List.min?_cons (xs := y :: ys), List.max?_cons (xs := y :: ys), ha, hb]
      rfl
    rw [h1, h2]
    obtain ⟨f1, f2, f3, f4, f5, f6⟩ := B a b hab
    rcases lt_or_ge z a with hza | hza
    · rw [min_eq_left hza.le, max_eq_right (by linarith)]
      obtain ⟨g1, g2, g3, g4, g5, g6⟩ := B z b (by linarith)
      exact fin2 a b z _ _ hab hza f1 f2 f3 f4 f5 f6 g1 g2 g3 g4 g5 g6
    · rcases le_or_gt z b with hzb | hzb
      · rw [min_eq_right hza, max_eq_right hzb, sub_self, abs_zero]
        positivity
      · rw [min_eq_right hza, max_eq_left hzb.le]
        obtain ⟨g1, g2, g3, g4, g5, g6⟩ := B a z (by linarith)
        exact fin1 a b z _ _ hab hzb f1 f2 f3 f4 f5 f6 g1 g2 g3 g4 g5 g6
