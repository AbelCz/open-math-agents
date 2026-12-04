import OMAStatements.S_mo_208019
import Mathlib

open scoped BigOperators in
open OMA.S_mo_208019 in
theorem OMA.solution : type_of% @OMA.S_mo_208019.main := by
  intro n a b
  have hle : ∀ (a : Fin (n + 1) → ℝ) (i : Fin (n + 1)), a i ≤ edge a := by
    intro a i
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem a (Finset.mem_univ i))
  have hex : ∀ (a : Fin (n + 1) → ℝ), ∃ i, a i = edge a := by
    intro a
    have := Finset.max'_mem (Finset.univ.image a)
      ⟨a 0, Finset.mem_image_of_mem a (Finset.mem_univ _)⟩
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 this
    exact ⟨i, hi⟩
  have hlow : ∀ (a : Fin (n + 1) → ℝ) (z : ℝ), edge a < z → 1 / (z - edge a) ≤ cauchy a z := by
    intro a z hz
    obtain ⟨i0, hi0⟩ := hex a
    have h := Finset.single_le_sum (f := fun i => 1 / (z - a i))
      (fun i _ => by
        have := hle a i
        have : 0 < z - a i := by linarith
        positivity) (Finset.mem_univ i0)
    simp only [hi0] at h
    exact h
  have hup : ∀ (a : Fin (n + 1) → ℝ) (z : ℝ), edge a < z →
      cauchy a z ≤ ((n : ℝ) + 1) / (z - edge a) := by
    intro a z hz
    have h : cauchy a z ≤ ∑ _i : Fin (n + 1), 1 / (z - edge a) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have := hle a i
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    calc cauchy a z ≤ ((n + 1 : ℕ) : ℝ) * (1 / (z - edge a)) := h
      _ = ((n : ℝ) + 1) / (z - edge a) := by push_cast; ring
  have hanti : ∀ (a : Fin (n + 1) → ℝ) (z1 z2 : ℝ), edge a < z1 → z1 < z2 →
      cauchy a z2 < cauchy a z1 := by
    intro a z1 z2 h1 h12
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => ?_
    have := hle a i
    exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
  have hcont : ∀ (a : Fin (n + 1) → ℝ), ContinuousOn (cauchy a) (Set.Ioi (edge a)) := by
    intro a
    unfold cauchy
    refine continuousOn_finset_sum _ fun i _ => ?_
    refine continuousOn_const.div (continuousOn_id.sub continuousOn_const) ?_
    intro z hz
    have := hle a i
    have hz' : edge a < z := hz
    show z - a i ≠ 0
    linarith
  have hrange : ∀ (a : Fin (n + 1) → ℝ) (e x : ℝ), 0 < e → IsLevel a e x →
      1 ≤ e * (x - edge a) ∧ e * (x - edge a) ≤ (n : ℝ) + 1 := by
    intro a e x he ⟨hx, hc⟩
    have hd : 0 < x - edge a := by linarith
    have h1 := hlow a x hx
    have h2 := hup a x hx
    rw [hc] at h1 h2
    constructor
    · rw [div_le_iff₀ hd] at h1
      exact h1
    · rw [le_div_iff₀ hd] at h2
      exact h2
  refine ⟨?_, ?_⟩
  · intro h
    by_contra hne
    have key : ∀ (a b : Fin (n + 1) → ℝ), edge a < edge b →
        (∀ z > max (edge a) (edge b), cauchy a z = cauchy b z) → False := by
      intro a b hab h
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      set d := (edge b - edge a) / (2 * ((n : ℝ) + 1)) with hd
      have hdpos : 0 < d := by
        have : 0 < edge b - edge a := by linarith
        positivity
      have hz : edge b < edge b + d := by linarith
      have hmax : max (edge a) (edge b) < edge b + d := by
        rw [max_eq_right hab.le]; exact hz
      have e1 := h _ hmax
      have h1 := hlow b _ hz
      have h2 := hup a (edge b + d) (by linarith)
      rw [← e1] at h1
      have h3 : ((n : ℝ) + 1) / (edge b + d - edge a) < 1 / (edge b + d - edge b) := by
        rw [div_lt_div_iff₀ (by linarith) (by linarith)]
        have : edge b + d - edge b = d := by ring
        rw [this]
        have hdd : d * (2 * ((n : ℝ) + 1)) = edge b - edge a := by
          rw [hd]; field_simp
        nlinarith
      linarith
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact key a b h' h
    · exact key b a h' (fun z hz => (h z (by rwa [max_comm])).symm)
  · intro e he
    refine ⟨?_, ?_⟩
    · have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hz1 : edge a < edge a + 1 / e := by
        have : 0 < 1 / e := by positivity
        linarith
      have hz12 : edge a + 1 / e ≤ edge a + ((n : ℝ) + 1) / e := by
        have : 1 / e ≤ ((n : ℝ) + 1) / e := by
          apply div_le_div_of_nonneg_right _ he.le
          linarith
        linarith
      have hsub : Set.Icc (edge a + 1 / e) (edge a + ((n : ℝ) + 1) / e) ⊆ Set.Ioi (edge a) :=
        fun z hz => lt_of_lt_of_le hz1 hz.1
      have hmem : e ∈ Set.Icc (cauchy a (edge a + ((n : ℝ) + 1) / e))
          (cauchy a (edge a + 1 / e)) := by
        constructor
        · have := hup a _ (lt_of_lt_of_le hz1 hz12)
          have e2 : edge a + ((n : ℝ) + 1) / e - edge a = ((n : ℝ) + 1) / e := by ring
          rw [e2] at this
          have e3 : ((n : ℝ) + 1) / (((n : ℝ) + 1) / e) = e := by field_simp
          rw [e3] at this
          exact this
        · have := hlow a _ hz1
          have e2 : edge a + 1 / e - edge a = 1 / e := by ring
          rw [e2] at this
          have e3 : 1 / (1 / e) = e := by field_simp
          rw [e3] at this
          exact this
      obtain ⟨z, hz, hze⟩ := intermediate_value_Icc' hz12 ((hcont a).mono hsub) hmem
      refine ⟨z, ⟨hsub hz, hze⟩, ?_⟩
      rintro y ⟨hy, hye⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with h' | h'
      · have := hanti a y z hy h'
        rw [hze, hye] at this
        exact lt_irrefl _ this
      · have := hanti a z y (hsub hz) h'
        rw [hze, hye] at this
        exact lt_irrefl _ this
    · intro x y hx hy
      obtain ⟨a1, a2⟩ := hrange a e x he hx
      obtain ⟨b1, b2⟩ := hrange b e y he hy
      rw [abs_le]
      constructor
      · rw [neg_le, div_eq_mul_inv]
        rw [← div_eq_mul_inv, le_div_iff₀ he]
        nlinarith
      · rw [le_div_iff₀ he]
        nlinarith
