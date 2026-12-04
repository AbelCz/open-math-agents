import OMAStatements.S_mo_95156
import Mathlib

open Filter Function
open scoped Topology NNReal

theorem OMA.solution : type_of% @OMA.S_mo_95156.main := by
  intro P Q f g F G a b hab hf hF hg hG hfu hgu hP hQ
  have hba : b * a < 1 := by rwa [mul_comm]
  have hc : ContractingWith (b * a) (G ∘ F) := ⟨hba, hG.comp hF⟩
  have hcn : ∀ n, ContractingWith (b * a) (g n ∘ f n) := fun n => ⟨hba, (hg n).comp (hf n)⟩
  obtain ⟨ys, hys, hysu⟩ : ∃ ys, G (F ys) = ys ∧ ∀ y, G (F y) = y → y = ys :=
    ⟨ContractingWith.fixedPoint (G ∘ F) hc, hc.fixedPoint_isFixedPt,
      fun y hy => hc.fixedPoint_unique hy⟩
  have hex : ∀ n, ∃ y, g n (f n y) = y ∧ ∀ y', g n (f n y') = y' → y' = y := fun n =>
    ⟨ContractingWith.fixedPoint (g n ∘ f n) (hcn n), (hcn n).fixedPoint_isFixedPt,
      fun y hy => (hcn n).fixedPoint_unique hy⟩
  choose yn hyn hynu using hex
  have hAB : (b : ℝ) * (a : ℝ) < 1 := by exact_mod_cast hba
  have hA0 : (0 : ℝ) ≤ a := a.coe_nonneg
  have hB0 : (0 : ℝ) ≤ b := b.coe_nonneg
  have hfu' := Metric.tendstoUniformly_iff.mp hfu
  have hgu' := Metric.tendstoUniformly_iff.mp hgu
  have hy : Tendsto yn atTop (𝓝 ys) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hδ : 0 < ε * (1 - b * a) / (1 + b) := by
      apply div_pos (mul_pos hε (by linarith)) (by linarith)
    filter_upwards [hfu' _ hδ, hgu' _ hδ] with n h1 h2
    have e1 : dist (yn n) ys ≤ dist (g n (f n (yn n))) (G (f n (yn n)))
        + dist (G (f n (yn n))) (G (F (yn n))) + dist (G (F (yn n))) (G (F ys)) := by
      calc dist (yn n) ys = dist (g n (f n (yn n))) (G (F ys)) := by rw [hyn n, hys]
        _ ≤ _ := dist_triangle4 _ _ _ _
    have e2 : dist (g n (f n (yn n))) (G (f n (yn n))) < ε * (1 - b * a) / (1 + b) := by
      rw [dist_comm]; exact h2 _
    have e3 : dist (G (f n (yn n))) (G (F (yn n))) ≤ b * dist (f n (yn n)) (F (yn n)) :=
      hG.dist_le_mul _ _
    have e4 : dist (f n (yn n)) (F (yn n)) ≤ ε * (1 - b * a) / (1 + b) := by
      rw [dist_comm]; exact (h1 _).le
    have e5 : dist (G (F (yn n))) (G (F ys)) ≤ b * (a * dist (yn n) ys) :=
      (hG.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (hF.dist_le_mul _ _) hB0)
    have e6 : (b : ℝ) * dist (f n (yn n)) (F (yn n)) ≤ b * (ε * (1 - b * a) / (1 + b)) :=
      mul_le_mul_of_nonneg_left e4 hB0
    have e7 : ε * (1 - b * a) / (1 + b) + b * (ε * (1 - b * a) / (1 + b)) = ε * (1 - b * a) := by
      have : (1 : ℝ) + b ≠ 0 := by linarith
      field_simp
    have e8 : dist (yn n) ys * (1 - b * a) < ε * (1 - b * a) := by nlinarith
    exact lt_of_mul_lt_mul_right e8 (by linarith)
  have hx : Tendsto (fun n => f n (yn n)) atTop (𝓝 (F ys)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hε2 : 0 < ε / 2 := by linarith
    have hδ : 0 < ε / (2 * (a + 1)) := div_pos hε (by linarith)
    filter_upwards [hfu' _ hε2, (Metric.tendsto_nhds.mp hy) _ hδ] with n h1 h2
    have e1 : dist (f n (yn n)) (F ys) ≤ dist (f n (yn n)) (F (yn n)) + dist (F (yn n)) (F ys) :=
      dist_triangle _ _ _
    have e2 : dist (f n (yn n)) (F (yn n)) < ε / 2 := by rw [dist_comm]; exact h1 _
    have e3 : dist (F (yn n)) (F ys) ≤ a * dist (yn n) ys := hF.dist_le_mul _ _
    have e4 : (a : ℝ) * dist (yn n) ys ≤ a * (ε / (2 * (a + 1))) :=
      mul_le_mul_of_nonneg_left h2.le hA0
    have e5 : (a : ℝ) * (ε / (2 * (a + 1))) ≤ ε / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith
    linarith
  refine ⟨(F ys, ys), fun n => (f n (yn n), yn n), ?_, ?_, hx.prodMk_nhds hy⟩
  · rintro ⟨v1, v2⟩
    constructor
    · rintro ⟨h1, h2⟩
      simp only at h1 h2
      have : v2 = ys := hysu v2 (by rw [← h1, ← h2])
      rw [Prod.mk.injEq]
      exact ⟨by rw [h1, this], this⟩
    · intro h
      rw [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, hys.symm⟩
  · rintro n ⟨v1, v2⟩
    simp only
    rw [hP, hQ]
    constructor
    · rintro ⟨h1, h2⟩
      have : v2 = yn n := hynu n v2 (by rw [← h1, ← h2])
      rw [Prod.mk.injEq]
      exact ⟨by rw [h1, this], this⟩
    · intro h
      rw [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, (hyn n).symm⟩
