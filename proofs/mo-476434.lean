import OMAStatements.S_mo_476434
import Mathlib

open scoped NNReal
open OMA.S_mo_476434

lemma seg_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : Set X} {f : X → ℝ}
    (hs : Convex ℝ s) {x y : X} (hx : x ∈ s) (hy : y ∈ s) (n : ℕ) (hn : 0 < n) (B δ : ℝ)
    (hδ : ‖x - y‖ / n ≤ δ) (hb : scaleBound s f δ B) : dist (f x) (f y) ≤ n * B := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hmem : ∀ i ≤ n, x + ((i : ℝ) / n) • (y - x) ∈ s := fun i hi =>
    hs.add_smul_sub_mem hx hy ⟨by positivity, by rw [div_le_one hn']; exact_mod_cast hi⟩
  have hstep : ∀ i : ℕ, dist (x + ((i : ℝ) / n) • (y - x))
      (x + (((i + 1 : ℕ) : ℝ) / n) • (y - x)) ≤ δ := by
    intro i
    have h1 : (x + ((i : ℝ) / n) • (y - x)) - (x + (((i + 1 : ℕ) : ℝ) / n) • (y - x))
        = (-(1 / (n : ℝ))) • (y - x) := by
      rw [add_sub_add_left_eq_sub, ← sub_smul]
      congr 1
      push_cast
      field_simp
      ring
    rw [dist_eq_norm, h1, norm_smul, norm_neg, norm_sub_rev y x,
      Real.norm_of_nonneg (by positivity)]
    calc 1 / (n : ℝ) * ‖x - y‖ = ‖x - y‖ / n := by ring
      _ ≤ δ := hδ
  have key : ∀ k ≤ n, dist (f x) (f (x + ((k : ℝ) / n) • (y - x))) ≤ k * B := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hb _ (hmem k (by omega)) _ (hmem (k + 1) hk) (hstep k)
      calc dist (f x) (f (x + (((k + 1 : ℕ) : ℝ) / n) • (y - x)))
          ≤ dist (f x) (f (x + ((k : ℝ) / n) • (y - x)))
            + dist (f (x + ((k : ℝ) / n) • (y - x)))
                (f (x + (((k + 1 : ℕ) : ℝ) / n) • (y - x))) := dist_triangle _ _ _
        _ ≤ k * B + B := add_le_add h1 h2
        _ = ((k + 1 : ℕ) : ℝ) * B := by push_cast; ring
  have hpn : x + ((n : ℝ) / n) • (y - x) = y := by
    rw [div_self hn'.ne', one_smul]; abel
  have h := key n le_rfl
  rwa [hpn] at h

theorem OMA.solution : type_of% @OMA.S_mo_476434.main := by
  intro X _ _ s f hs
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro h x hx y hy
    by_contra hne
    have hD : 0 < dist (f x) (f y) := dist_pos.mpr hne
    have hxy : x ≠ y := fun e => hne (by rw [e])
    have hd : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    obtain ⟨ε, hε, hb⟩ := h (dist (f x) (f y) / (2 * ‖x - y‖)) (by positivity)
    obtain ⟨n, hn⟩ := exists_nat_gt (‖x - y‖ / ε)
    have hn' : (0 : ℝ) < n := lt_trans (by positivity) hn
    have hn0 : 0 < n := by exact_mod_cast hn'
    have hδ : ‖x - y‖ / n < ε := by
      rw [div_lt_iff₀ hn']
      rw [div_lt_iff₀ hε] at hn
      linarith
    have h1 := seg_bound hs hx hy n hn0 _ _ le_rfl (hb (‖x - y‖ / n) (by positivity) hδ)
    have h2 : (n : ℝ) * (dist (f x) (f y) / (2 * ‖x - y‖) * (‖x - y‖ / n))
        = dist (f x) (f y) / 2 := by
      field_simp
    rw [h2] at h1
    linarith
  · intro h K hK
    refine ⟨1, one_pos, fun δ hδ _ x hx y hy _ => ?_⟩
    rw [h x hx y hy, dist_self]
    positivity
  · intro h ⟨K0, hL⟩
    obtain ⟨ε, hε, hb⟩ := h ((K0 : ℝ) + 1) (by positivity)
    apply hb (ε / 2) (by positivity) (by linarith)
    intro x hx y hy hxy
    have h1 := hL.dist_le_mul x hx y hy
    have h2 : (K0 : ℝ) * dist x y ≤ K0 * (ε / 2) :=
      mul_le_mul_of_nonneg_left hxy K0.coe_nonneg
    nlinarith
  · intro hnL K hK
    have hnot : ¬ LipschitzOnWith (Real.toNNReal (2 * K)) f s := fun hL => hnL ⟨_, hL⟩
    rw [lipschitzOnWith_iff_dist_le_mul] at hnot
    push Not at hnot
    obtain ⟨x, hx, y, hy, hxy⟩ := hnot
    have hcoe : ((Real.toNNReal (2 * K) : ℝ≥0) : ℝ) = 2 * K := Real.coe_toNNReal _ (by positivity)
    rw [hcoe] at hxy
    have hne : x ≠ y := by
      intro e
      rw [e, dist_self, dist_self, mul_zero] at hxy
      exact lt_irrefl _ hxy
    have hd : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    rw [dist_eq_norm x y] at hxy
    refine ⟨‖x - y‖, hd, fun δ hδ hδd hsb => ?_⟩
    have hq : 0 ≤ ‖x - y‖ / δ := by positivity
    have hq1 : 1 < ‖x - y‖ / δ := by rw [one_lt_div hδ]; exact hδd
    have hn1 : ‖x - y‖ / δ ≤ (⌈‖x - y‖ / δ⌉₊ : ℝ) := Nat.le_ceil _
    have hn2 : (⌈‖x - y‖ / δ⌉₊ : ℝ) < ‖x - y‖ / δ + 1 := Nat.ceil_lt_add_one hq
    have hnpos' : (0 : ℝ) < (⌈‖x - y‖ / δ⌉₊ : ℝ) := by linarith
    have hnpos : 0 < ⌈‖x - y‖ / δ⌉₊ := by exact_mod_cast hnpos'
    have hδ' : ‖x - y‖ / (⌈‖x - y‖ / δ⌉₊ : ℝ) ≤ δ := by
      rw [div_le_iff₀ hnpos']
      rw [div_le_iff₀ hδ] at hn1
      linarith
    have h1 := seg_bound hs hx hy _ hnpos _ _ hδ' hsb
    have h3 : (⌈‖x - y‖ / δ⌉₊ : ℝ) * (K * δ) < (‖x - y‖ / δ + 1) * (K * δ) :=
      mul_lt_mul_of_pos_right hn2 (by positivity)
    have h4 : (‖x - y‖ / δ + 1) * (K * δ) = K * ‖x - y‖ + K * δ := by
      field_simp
    have h5 : K * δ < K * ‖x - y‖ := mul_lt_mul_of_pos_left hδd hK
    linarith
