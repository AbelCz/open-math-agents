import OMAStatements.S_arxiv_2005_08831
import Mathlib

-- Credit: @AbelCz

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_arxiv_2005_08831.main := by
  intro d p q hq hqp b hb s t hst hfin
  have hsplit : OMA.S_arxiv_2005_08831.mixedPower p q b (Iio t) =
      OMA.S_arxiv_2005_08831.mixedPower p q b (Iio s) +
      OMA.S_arxiv_2005_08831.mixedPower p q b (Ioo s t) := by
    unfold OMA.S_arxiv_2005_08831.mixedPower
    have h1 : Iio t = Iio s ∪ Ico s t := by
      ext x; simp only [mem_Iio, mem_union, mem_Ico]
      constructor
      · intro hx; by_cases h : x < s
        · exact Or.inl h
        · exact Or.inr ⟨not_lt.1 h, hx⟩
      · rintro (h | h)
        · exact h.trans hst
        · exact h.2
    have h2 : Disjoint (Iio s) (Ico s t) := by
      rw [Set.disjoint_left]; intro x hx hx'; exact absurd hx (not_lt.2 hx'.1)
    rw [h1, lintegral_union measurableSet_Ico h2]
    congr 1
    exact (setLIntegral_congr Ioo_ae_eq_Ico).symm
  have hA : OMA.S_arxiv_2005_08831.mixedPower p q b (Iio s) ≠ ⊤ := by
    intro h; rw [hsplit, h] at hfin; simp at hfin
  have hB : OMA.S_arxiv_2005_08831.mixedPower p q b (Ioo s t) ≠ ⊤ := by
    intro h; rw [hsplit, h] at hfin; simp at hfin
  have key : (OMA.S_arxiv_2005_08831.mixedPower p q b (Ioo s t)).toReal =
      (OMA.S_arxiv_2005_08831.mixedPower p q b (Iio t)).toReal -
        (OMA.S_arxiv_2005_08831.mixedPower p q b (Iio s)).toReal := by
    rw [hsplit, ENNReal.toReal_add hA hB]; ring
  refine ⟨key, ?_⟩
  have h0 := ENNReal.toReal_nonneg (a := OMA.S_arxiv_2005_08831.mixedPower p q b (Iio s))
  have h1 := ENNReal.toReal_nonneg (a := OMA.S_arxiv_2005_08831.mixedPower p q b (Ioo s t))
  have : (OMA.S_arxiv_2005_08831.mixedPower p q b (Iio t)).toReal =
      (OMA.S_arxiv_2005_08831.mixedPower p q b (Iio s)).toReal +
      (OMA.S_arxiv_2005_08831.mixedPower p q b (Ioo s t)).toReal := by
    rw [hsplit, ENNReal.toReal_add hA hB]
  rw [this]
  nlinarith [mul_nonneg h0 h1]
