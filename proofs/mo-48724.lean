import OMAStatements.S_mo_48724
import Mathlib

namespace Fab3

open Real Set

noncomputable def φ (y : ℝ) : ℝ := -(π ^ 2 * y) - min |y| 1

noncomputable def f (y : ℝ) (_ : ℝ) : ℝ := φ y

lemma lipφ : LipschitzWith (Real.toNNReal (π ^ 2 + 1)) φ := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.dist_eq]
  have h1 : |min |a| 1 - min |b| 1| ≤ |a - b| := by
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    simp only [sub_self, abs_zero]
    exact max_le (abs_abs_sub_abs_le a b) (abs_nonneg _)
  have h2 : φ a - φ b = -(π ^ 2 * (a - b)) - (min |a| 1 - min |b| 1) := by
    unfold φ; ring
  rw [h2]
  calc |-(π ^ 2 * (a - b)) - (min |a| 1 - min |b| 1)|
      ≤ |-(π ^ 2 * (a - b))| + |min |a| 1 - min |b| 1| := abs_sub _ _
    _ ≤ π ^ 2 * |a - b| + |a - b| := by
        rw [abs_neg, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ π ^ 2)]
        linarith
    _ = (π ^ 2 + 1) * |a - b| := by ring

lemma lipf : ∃ L : NNReal, LipschitzOnWith L (fun p : ℝ × ℝ => f p.1 p.2)
    (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) :=
  ⟨_, (lipφ.comp LipschitzWith.prod_fst).lipschitzOnWith⟩

lemma sol0 : OMA.S_mo_48724.IsSolution f 0 0 (fun _ => 0) := by
  refine ⟨rfl, rfl, fun _ => 0, fun x _ => ⟨hasDerivWithinAt_const _ _ _, ?_⟩⟩
  have : f 0 x = 0 := by simp [f, φ]
  rw [this]
  exact hasDerivWithinAt_const _ _ _

theorem uniq (z : ℝ → ℝ) (hz : OMA.S_mo_48724.IsSolution f 0 0 z) :
    Set.EqOn z (fun _ => 0) (Set.Icc 0 1) := by
  obtain ⟨h0, h1, v, hv⟩ := hz
  have hW : ∀ x ∈ Icc (0:ℝ) 1,
      HasDerivWithinAt (fun x => v x * sin (π * x) - π * z x * cos (π * x))
        (-(min |z x| 1) * sin (π * x)) (Icc 0 1) x := by
    intro x hx
    obtain ⟨hz', hv'⟩ := hv x hx
    have hs : HasDerivAt (fun x => sin (π * x)) (cos (π * x) * π) x := by
      have h := ((hasDerivAt_id' x).const_mul π).sin
      simpa using h
    have hc : HasDerivAt (fun x => cos (π * x)) (-sin (π * x) * π) x := by
      have h := ((hasDerivAt_id' x).const_mul π).cos
      simpa using h
    have := (hv'.mul hs.hasDerivWithinAt).sub ((hz'.const_mul π).mul hc.hasDerivWithinAt)
    refine this.congr_deriv ?_
    simp only [f, φ]
    ring
  set W : ℝ → ℝ := fun x => v x * sin (π * x) - π * z x * cos (π * x) with hWdef
  have hanti : AntitoneOn W (Icc 0 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (fun x hx => (hW x hx).continuousWithinAt)
      (fun x hx => (hW x (interior_subset hx)).mono interior_subset)
    intro x hx
    have hx' := interior_subset hx
    have hsin : 0 ≤ sin (π * x) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le hx'.1)
        (by nlinarith [pi_pos, hx'.2])
    have hmin : 0 ≤ min |z x| 1 := le_min (abs_nonneg _) zero_le_one
    nlinarith
  have hW0 : W 0 = 0 := by simp [hWdef, h0]
  have hW1 : W 1 = 0 := by simp [hWdef, h1]
  have hWz : ∀ x ∈ Icc (0:ℝ) 1, W x = 0 := by
    intro x hx
    have ha := hanti (left_mem_Icc.mpr zero_le_one) hx hx.1
    have hb := hanti hx (right_mem_Icc.mpr zero_le_one) hx.2
    rw [hW0] at ha
    rw [hW1] at hb
    exact le_antisymm ha hb
  intro x hx
  show z x = 0
  rcases eq_or_lt_of_le hx.1 with h | hlt0
  · rw [← h]; exact h0
  rcases eq_or_lt_of_le hx.2 with h | hlt1
  · rw [h]; exact h1
  have hxo : x ∈ Ioo (0:ℝ) 1 := ⟨hlt0, hlt1⟩
  have d1 := (hW x hx).mono Ioo_subset_Icc_self
  have d2 : HasDerivWithinAt W 0 (Ioo 0 1) x :=
    (hasDerivWithinAt_const x (Ioo (0:ℝ) 1) (0:ℝ)).congr
      (fun y hy => hWz y (Ioo_subset_Icc_self hy)) (hWz x hx)
  have heq := (isOpen_Ioo.uniqueDiffWithinAt hxo).eq_deriv _ d1 d2
  have hsin : 0 < sin (π * x) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hlt0) (by nlinarith [pi_pos])
  have hmin : min |z x| 1 = 0 := by
    rcases mul_eq_zero.mp heq with h | h
    · exact neg_eq_zero.mp h
    · exact absurd h hsin.ne'
  have habs : |z x| = 0 := by
    rcases min_choice |z x| 1 with h | h
    · rw [h] at hmin; exact hmin
    · rw [h] at hmin; exact absurd hmin one_ne_zero
  exact abs_eq_zero.mp habs

/-! ### The discrete side -/

noncomputable def θ (N : ℝ) : ℝ := Real.arccos (1 - π ^ 2 / (2 * N ^ 2))

lemma cosθ {N : ℝ} (hN : 40 ≤ N) : cos (θ N) = 1 - π ^ 2 / (2 * N ^ 2) := by
  have hπ := pi_lt_d2
  have hπ0 := pi_pos
  have h1 : π ^ 2 / (2 * N ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have h0 : 0 ≤ π ^ 2 / (2 * N ^ 2) := by positivity
  exact Real.cos_arccos (by linarith) (by linarith)

lemma θ_lower {N : ℝ} (hN : 40 ≤ N) : π / N < θ N := by
  by_contra hcon
  push Not at hcon
  have hNpos : 0 < N := by linarith
  have h1 : cos (π / N) ≤ cos (θ N) :=
    cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _)
      (div_le_self pi_pos.le (by linarith)) hcon
  have h2 : 1 - (π / N) ^ 2 / 2 < cos (π / N) :=
    one_sub_sq_div_two_lt_cos (div_pos pi_pos hNpos).ne'
  rw [cosθ hN] at h1
  have h3 : (π / N) ^ 2 / 2 = π ^ 2 / (2 * N ^ 2) := by field_simp
  linarith

lemma θ_upper {N : ℝ} (hN : 40 ≤ N) : θ N ≤ π / N + 5 / N ^ 3 := by
  by_contra hcon
  push Not at hcon
  have hNpos : 0 < N := by linarith
  have hπ := pi_lt_d2
  have hπ3 := pi_gt_three
  set x1 := π / N + 5 / N ^ 3 with hx1
  have hx1pos : 0 < x1 := by positivity
  have hNsq : 1600 ≤ N ^ 2 := by nlinarith
  have hb : 5 / N ^ 3 ≤ (1 / 2) / N := by
    rw [div_le_div_iff₀ (by positivity) hNpos]
    nlinarith [mul_le_mul_of_nonneg_left hNsq hNpos.le]
  have hx1le : x1 ≤ 4 / N := by
    have : π / N ≤ 3.15 / N := by gcongr
    have h4 : (4:ℝ) / N = 3.15 / N + 0.85 / N := by ring
    have h5 : (1 / 2 : ℝ) / N ≤ 0.85 / N := by gcongr; norm_num
    linarith
  have h4N : 4 / N ≤ 1 := by
    rw [div_le_one hNpos]; linarith
  have hcb := Real.cos_bound (x := x1) (by rw [abs_of_pos hx1pos]; linarith)
  rw [abs_of_pos hx1pos] at hcb
  have hcos1 : cos x1 ≤ 1 - x1 ^ 2 / 2 + x1 ^ 4 * (5 / 96) := by
    have := (abs_le.mp hcb).2
    linarith
  have hq : 0 < 1 / N ^ 4 := by positivity
  have h4 : x1 ^ 4 ≤ 256 * (1 / N ^ 4) := by
    have := pow_le_pow_left₀ hx1pos.le hx1le 4
    have e : (4 / N) ^ 4 = 256 * (1 / N ^ 4) := by field_simp; norm_num
    linarith
  have hsq : x1 ^ 2 = π ^ 2 / N ^ 2 + 10 * (π * (1 / N ^ 4)) + 25 / N ^ 6 := by
    rw [hx1]; field_simp; ring
  have h25 : (0:ℝ) < 25 / N ^ 6 := by positivity
  have hπq : 3 * (1 / N ^ 4) < π * (1 / N ^ 4) := by nlinarith
  have h3 : π ^ 2 / (2 * N ^ 2) = π ^ 2 / N ^ 2 / 2 := by field_simp
  have hlt : cos x1 < 1 - π ^ 2 / (2 * N ^ 2) := by
    rw [h3]; linarith
  have hmono : cos (θ N) ≤ cos x1 :=
    cos_le_cos_of_nonneg_of_le_pi hx1pos.le (Real.arccos_le_pi _) hcon.le
  rw [cosθ hN] at hmono
  linarith

/-- The key bounds. -/
lemma keyAux (N T : ℝ) (hN : 40 ≤ N) (hlo : π / N < T) (hup : T ≤ π / N + 5 / N ^ 3) :
    cos (T * (N / 2)) < 0 ∧
    ∀ t : ℝ, 1 ≤ t → t ≤ N - 1 →
      -(π ^ 2 - 1) * cos (T * (N / 2)) ≤ cos (T * (t - N / 2)) := by
  have hNpos : 0 < N := by linarith
  have hπ := pi_lt_d2
  have hπ3 := pi_gt_three
  set e := (T - π / N) * (N / 2) with he
  have hepos : 0 < e := mul_pos (by linarith) (by positivity)
  have hele : e ≤ 5 / (2 * N ^ 2) := by
    have : e ≤ (5 / N ^ 3) * (N / 2) := by
      rw [he]; gcongr; linarith
    have e2 : (5 / N ^ 3) * (N / 2) = 5 / (2 * N ^ 2) := by field_simp
    linarith
  have hN2 : 5 / (2 * N ^ 2) ≤ (1 / 16) / N := by
    rw [div_le_div_iff₀ (by positivity) hNpos]
    nlinarith
  have hNinv : 1 / N ≤ 1 / 40 := by
    rw [div_le_div_iff₀ hNpos (by norm_num)]; linarith
  have he1 : e ≤ 1 := by
    have : (1 / 16 : ℝ) / N = (1 / 16) * (1 / N) := by ring
    nlinarith
  have hφ : T * (N / 2) = e + π / 2 := by
    rw [he]; field_simp; ring
  have hK : cos (T * (N / 2)) = -sin e := by
    rw [hφ, cos_add_pi_div_two]
  have hsinpos : 0 < sin e := sin_pos_of_pos_of_lt_pi hepos (by linarith)
  have hsinle : sin e ≤ e := (sin_lt hepos).le
  refine ⟨by rw [hK]; linarith, ?_⟩
  intro t ht1 ht2
  have hθpos : 0 < T := lt_trans (by positivity) hlo
  have habs : |T * (t - N / 2)| ≤ T * (N / 2 - 1) := by
    rw [abs_mul, abs_of_pos hθpos]
    gcongr
    rw [abs_le]; constructor <;> linarith
  set w := T - e with hw
  have hψ : T * (N / 2 - 1) = π / 2 - w := by
    rw [hw, mul_sub, hφ]; ring
  have hπN : 3 / N ≤ π / N := by gcongr
  have hwlo : 2 / N ≤ w := by
    have h1 : (3:ℝ) / N = 2 / N + 1 / N := by ring
    have h2 : (1 / 16 : ℝ) / N ≤ 1 / N := by gcongr; norm_num
    rw [hw]; linarith
  have hwpos : 0 ≤ w := le_trans (by positivity) hwlo
  have hwhi : w ≤ π / 2 := by
    have h1 : π / N ≤ π / 40 := by gcongr
    have h2 : 5 / N ^ 3 ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 40) hN 3]
    rw [hw]; linarith
  have hcos1 : cos (π / 2 - w) ≤ cos (T * (t - N / 2)) := by
    rw [← cos_abs (T * (t - N / 2))]
    apply cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith)
    rw [← hψ]; exact habs
  rw [cos_pi_div_two_sub] at hcos1
  have hsinw : 2 / π * w ≤ sin w := mul_le_sin hwpos hwhi
  have hsinw2 : 1 / N ≤ sin w := by
    have h1 : 2 / π * (2 / N) ≤ 2 / π * w := by gcongr
    have h2 : 1 / N ≤ 2 / π * (2 / N) := by
      rw [div_mul_div_comm, div_le_div_iff₀ hNpos (by positivity)]
      nlinarith
    linarith
  rw [hK]
  have hπsq : π ^ 2 - 1 ≤ 15 := by nlinarith
  have hπsq0 : 0 ≤ π ^ 2 - 1 := by nlinarith
  have h15 : (π ^ 2 - 1) * sin e ≤ 15 * ((1 / 16) / N) := by
    have : sin e ≤ (1 / 16) / N := by linarith
    have h0 : (0:ℝ) ≤ (1 / 16) / N := by positivity
    nlinarith
  have h16 : 15 * ((1 / 16 : ℝ) / N) ≤ 1 / N := by
    rw [show 15 * ((1 / 16 : ℝ) / N) = (15 / 16) / N by ring]
    gcongr; norm_num
  have : -(π ^ 2 - 1) * -sin e = (π ^ 2 - 1) * sin e := by ring
  rw [this]
  linarith

lemma keyK {N : ℝ} (hN : 40 ≤ N) :
    cos (θ N * (N / 2)) < 0 ∧
    ∀ t : ℝ, 1 ≤ t → t ≤ N - 1 →
      -(π ^ 2 - 1) * cos (θ N * (N / 2)) ≤ cos (θ N * (t - N / 2)) :=
  keyAux N (θ N) hN (θ_lower hN) (θ_upper hN)

noncomputable def uu (n i : ℕ) : ℝ :=
  if 39 ≤ n then
    (cos (θ ((n:ℝ) + 1) * ((i:ℝ) - ((n:ℝ) + 1) / 2)) /
      cos (θ ((n:ℝ) + 1) * (((n:ℝ) + 1) / 2)) - 1) / π ^ 2
  else 0

lemma uu_le {n : ℕ} (hn : 39 ≤ n) {i : ℕ} (hi0 : 0 < i) (hin : i < n + 1) : uu n i ≤ -1 := by
  have hN : (40:ℝ) ≤ (n:ℝ) + 1 := by
    have : (39:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  obtain ⟨hK, hc⟩ := keyK hN
  have h1 : (1:ℝ) ≤ i := by exact_mod_cast hi0
  have h2 : (i:ℝ) ≤ (n:ℝ) + 1 - 1 := by
    have : (i:ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp hin
    linarith
  have hci := hc i h1 h2
  simp only [uu, if_pos hn]
  set K := cos (θ ((n:ℝ) + 1) * (((n:ℝ) + 1) / 2)) with hKdef
  set c := cos (θ ((n:ℝ) + 1) * ((i:ℝ) - ((n:ℝ) + 1) / 2)) with hcdef
  have hdiv : c / K ≤ -(π ^ 2 - 1) := by
    rw [div_le_iff_of_neg hK]
    linarith
  have hπ2 : 0 < π ^ 2 := by positivity
  rw [div_le_iff₀ hπ2]
  linarith

lemma disc (n : ℕ) : OMA.S_mo_48724.IsDiscreteSolution f 0 0 n (uu n) := by
  by_cases hn : 39 ≤ n
  · have hN : (40:ℝ) ≤ (n:ℝ) + 1 := by
      have : (39:ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hNpos : (0:ℝ) < (n:ℝ) + 1 := by linarith
    obtain ⟨hK, -⟩ := keyK hN
    have hπ2 : π ^ 2 ≠ 0 := by positivity
    refine ⟨?_, ?_, ?_⟩
    · simp only [uu, if_pos hn]
      rw [show θ ((n:ℝ) + 1) * (((0:ℕ):ℝ) - ((n:ℝ) + 1) / 2)
          = -(θ ((n:ℝ) + 1) * (((n:ℝ) + 1) / 2)) by push_cast; ring, cos_neg, div_self hK.ne]
      simp
    · simp only [uu, if_pos hn]
      rw [show θ ((n:ℝ) + 1) * (((n + 1 : ℕ):ℝ) - ((n:ℝ) + 1) / 2)
          = θ ((n:ℝ) + 1) * (((n:ℝ) + 1) / 2) by push_cast; ring, div_self hK.ne]
      simp
    · intro i hi0 hin
      have hle := uu_le hn hi0 hin
      have hf : f (uu n i) ((i:ℝ) / ((n:ℝ) + 1)) = -(π ^ 2 * uu n i) - 1 := by
        have : (1:ℝ) ≤ |uu n i| := by
          rw [abs_of_nonpos (by linarith)]; linarith
        simp only [f, φ, min_eq_right this]
      rw [hf]
      simp only [uu, if_pos hn]
      have hc1 : ((i + 1 : ℕ) : ℝ) = (i:ℝ) + 1 := by push_cast; ring
      have hc2 : ((i - 1 : ℕ) : ℝ) = (i:ℝ) - 1 := by
        rw [Nat.cast_sub hi0]; simp
      rw [hc1, hc2]
      set T := θ ((n:ℝ) + 1) with hT
      set K := cos (T * (((n:ℝ) + 1) / 2)) with hKdef
      set c := cos (T * ((i:ℝ) - ((n:ℝ) + 1) / 2)) with hcdef
      have hsum : cos (T * ((i:ℝ) + 1 - ((n:ℝ) + 1) / 2))
          + cos (T * ((i:ℝ) - 1 - ((n:ℝ) + 1) / 2))
          = 2 * (1 - π ^ 2 / (2 * ((n:ℝ) + 1) ^ 2)) * c := by
        rw [← cosθ hN, ← hT, hcdef]
        rw [show T * ((i:ℝ) + 1 - ((n:ℝ) + 1) / 2) = T * ((i:ℝ) - ((n:ℝ) + 1) / 2) + T by ring,
          show T * ((i:ℝ) - 1 - ((n:ℝ) + 1) / 2) = T * ((i:ℝ) - ((n:ℝ) + 1) / 2) - T by ring,
          cos_add, cos_sub]
        ring
      rw [eq_sub_of_add_eq hsum]
      have hKne : K ≠ 0 := hK.ne
      field_simp
      ring
  · refine ⟨by simp [uu, hn], by simp [uu, hn], ?_⟩
    intro i _ _
    simp [uu, hn, f, φ]

end Fab3

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_48724.main) := by
  intro H
  have ht := H Fab3.f Fab3.lipf 0 0 (fun _ => 0) Fab3.sol0 (fun z hz => Fab3.uniq z hz)
    Fab3.uu Fab3.disc
  have hev := ht.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨n, hn, hn39⟩ := (hev.and (Filter.eventually_ge_atTop 39)).exists
  have hu := Fab3.uu_le hn39 (i := 1) (by norm_num) (by omega)
  have hmem : 1 ∈ Finset.range (n + 2) := by simp
  have hle := Finset.le_sup' (fun i : ℕ => |(fun _ : ℝ => (0:ℝ)) ((i : ℝ) / (n + 1 : ℝ)) - Fab3.uu n i|) hmem
  have h1 : (1:ℝ) ≤ |(fun _ : ℝ => (0:ℝ)) (((1:ℕ) : ℝ) / (n + 1 : ℝ)) - Fab3.uu n 1| := by
    simp only [zero_sub, abs_neg]
    rw [abs_of_nonpos (by linarith)]; linarith
  have h2 : (1:ℝ) ≤ OMA.S_mo_48724.maxError (fun _ => 0) n (Fab3.uu n) := le_trans h1 hle
  linarith
