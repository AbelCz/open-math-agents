import OMAStatements.S_mo_435603
import Mathlib

namespace OMA.S_mo_435603
open Filter Topology

noncomputable def D1 : Forest → ℝ → ℝ
  | .nil => fun _ => 0
  | .cons k s => fun z =>
      ((width k:ℝ)+1+(-1)*(z*branchSum k z))⁻¹
      + z * ((branchSum k z + z * D1 k z) / ((width k:ℝ)+1+(-1)*(z*branchSum k z))^2)
      + D1 s z

noncomputable def B1 : Forest → ℝ
  | .nil => 0
  | .cons k s => (1 + (width k:ℝ) + B1 k) + B1 s

noncomputable def B2 : Forest → ℝ
  | .nil => 0
  | .cons k s => (2*((width k:ℝ)+B1 k) + 2*((width k:ℝ)+B1 k)^2 + 2*B1 k + B2 k) + B2 s

noncomputable def SS : Forest → ℝ
  | .nil => 0
  | .cons k s => (1 + 2*(count k:ℝ))^2 + SS k + SS s

theorem jets (f : Forest) : branchSum f 1 = width f ∧
    (∀ᶠ z in 𝓝 (1:ℝ), HasDerivAt (branchSum f) (D1 f z) z) ∧ D1 f 1 = B1 f ∧
    HasDerivAt (D1 f) (B2 f) 1 := by
  induction f with
  | nil =>
    refine ⟨by simp [branchSum, width], ?_, by simp [D1, B1], ?_⟩
    · exact Eventually.of_forall fun z => by
        simpa [branchSum, D1] using hasDerivAt_const z (0:ℝ)
    · simpa [D1, B2] using hasDerivAt_const (1:ℝ) (0:ℝ)
  | cons k s ihk ihs =>
    obtain ⟨hk0, hk1, hk2, hk3⟩ := ihk
    obtain ⟨hs0, hs1, hs2, hs3⟩ := ihs
    have hB : HasDerivAt (branchSum k) (B1 k) 1 := by
      have := hk1.self_of_nhds
      rwa [hk2] at this
    have gen : ∀ z d, HasDerivAt (branchSum k) d z →
        HasDerivAt (fun z => (width k:ℝ)+1+(-1)*(z*branchSum k z))
          ((-1)*(1*branchSum k z + z*d)) z := by
      intro z d h
      exact (((hasDerivAt_id' z).mul h).const_mul (-1)).const_add ((width k:ℝ)+1)
    have hden := gen 1 _ hB
    have e1 : (width k:ℝ)+1+(-1)*(1*branchSum k 1) = 1 := by rw [hk0]; ring
    have hne : ∀ᶠ z in 𝓝 (1:ℝ), (width k:ℝ)+1+(-1)*(z*branchSum k z) ≠ 0 := by
      apply hden.continuousAt.eventually_ne
      rw [e1]; norm_num
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [branchSum, width, hk0, hs0]
      have : (width k:ℝ)+1+(-1)*(1*(width k:ℝ)) = 1 := by ring
      rw [this]; push_cast; ring
    · filter_upwards [hk1, hs1, hne] with z h1 h2 h3
      have hd := gen z _ h1
      have hh : HasDerivAt (fun y => y * ((width k:ℝ)+1+(-1)*(y*branchSum k y))⁻¹ + branchSum s y)
          (1 * ((width k:ℝ)+1+(-1)*(z*branchSum k z))⁻¹ +
            z * (-((-1)*(1*branchSum k z + z*D1 k z)) / ((width k:ℝ)+1+(-1)*(z*branchSum k z))^2)
            + D1 s z) z :=
        ((hasDerivAt_id' z).mul (hd.inv h3)).add h2
      have hfun : branchSum (k.cons s) =
          fun y => y * ((width k:ℝ)+1+(-1)*(y*branchSum k y))⁻¹ + branchSum s y := by
        funext y; simp only [branchSum]
      rw [hfun]
      exact hh.congr_deriv (by simp only [D1]; ring)
    · simp only [D1, B1, hk0, hk2, hs2]
      have : (width k:ℝ)+1+(-1)*(1*(width k:ℝ)) = 1 := by ring
      rw [this]; ring
    · have hU : HasDerivAt (fun z => branchSum k z + z * D1 k z)
          (B1 k + (1 * D1 k 1 + 1 * B2 k)) 1 := hB.add ((hasDerivAt_id' 1).mul hk3)
      have hpow : HasDerivAt (fun z => ((width k:ℝ)+1+(-1)*(z*branchSum k z))^2)
          (2 * ((width k:ℝ)+1+(-1)*(1*branchSum k 1))^1 * ((-1)*(1*branchSum k 1 + 1*B1 k))) 1 := by
        exact (hden.fun_pow 2).congr_deriv (by simp)
      have h1ne : (width k:ℝ)+1+(-1)*(1*branchSum k 1) ≠ 0 := by rw [e1]; norm_num
      have hdiv := hU.fun_div hpow (pow_ne_zero 2 h1ne)
      have tot : HasDerivAt (fun z => ((width k:ℝ)+1+(-1)*(z*branchSum k z))⁻¹
            + z * ((branchSum k z + z * D1 k z) / ((width k:ℝ)+1+(-1)*(z*branchSum k z))^2)
            + D1 s z) _ 1 :=
        ((hden.inv h1ne).add ((hasDerivAt_id' 1).mul hdiv)).add hs3
      have hfun : D1 (k.cons s) = fun z => ((width k:ℝ)+1+(-1)*(z*branchSum k z))⁻¹
            + z * ((branchSum k z + z * D1 k z) / ((width k:ℝ)+1+(-1)*(z*branchSum k z))^2)
            + D1 s z := by
        funext y; simp only [D1]
      rw [hfun]
      refine tot.congr_deriv ?_
      simp only [B2, e1, hk2]
      rw [hk0]
      ring

theorem B1_eq (f : Forest) : B1 f = 2*(count f:ℝ) - width f := by
  induction f with
  | nil => simp [B1, count, width]
  | cons k s ihk ihs => simp only [B1, count, width, ihk, ihs]; push_cast; ring

theorem B2_eq (f : Forest) : B2 f = 2*SS f - 4*(count f:ℝ) + 2*(width f:ℝ) := by
  induction f with
  | nil => simp [B2, SS, count, width]
  | cons k s ihk ihs => simp only [B2, SS, count, width, ihk, ihs, B1_eq]; push_cast; ring

theorem SS_le (f : Forest) : SS f ≤ (count f:ℝ)*(4*(count f:ℝ)^2-1)/3 := by
  induction f with
  | nil => simp [SS, count]
  | cons k s ihk ihs =>
    simp only [SS, count]
    push_cast
    have ha : (0:ℝ) ≤ count k := Nat.cast_nonneg _
    have hb : (0:ℝ) ≤ count s := Nat.cast_nonneg _
    nlinarith [mul_nonneg (mul_nonneg (add_nonneg ha zero_le_one) hb)
      (add_nonneg (add_nonneg ha zero_le_one) hb)]

theorem count_path (m : ℕ) : count (path m) = m := by
  induction m with
  | zero => simp [path, count]
  | succ n ih => simp [path, count, ih]

theorem SS_path (m : ℕ) : SS (path m) = (m:ℝ)*(4*(m:ℝ)^2-1)/3 := by
  induction m with
  | zero => simp [path, SS]
  | succ n ih => simp only [path, SS, ih, count_path]; push_cast; ring

theorem second (f : Forest) : secondMoment f =
    (1/(width f:ℝ))*(2*B1 f + B2 f) + (1/(width f:ℝ))*((width f:ℝ) + B1 f) := by
  obtain ⟨h0, h1, h2, h3⟩ := jets f
  have hB : HasDerivAt (branchSum f) (B1 f) 1 := by
    have := h1.self_of_nhds
    rwa [h2] at this
  have hfun : returnGen f = fun z => (1/(width f:ℝ))*(z*branchSum f z) := by
    funext z; rfl
  have hev : deriv (returnGen f) =ᶠ[𝓝 (1:ℝ)]
      fun z => (1/(width f:ℝ))*(branchSum f z + z*D1 f z) := by
    filter_upwards [h1] with z hz
    rw [hfun]
    have : HasDerivAt (fun z => (1/(width f:ℝ))*(z*branchSum f z))
        (1 / (width f:ℝ) * (1 * branchSum f z + z * D1 f z)) z :=
      (((hasDerivAt_id' z).mul hz).const_mul (1/(width f:ℝ)))
    rw [this.deriv]; ring
  have hd2 : HasDerivAt (fun z => (1/(width f:ℝ))*(branchSum f z + z*D1 f z))
      ((1/(width f:ℝ))*(B1 f + (1 * D1 f 1 + 1 * B2 f))) 1 :=
    (hB.add ((hasDerivAt_id' 1).mul h3)).const_mul _
  unfold secondMoment
  rw [hev.deriv_eq, hd2.deriv, hev.self_of_nhds]
  simp only [h0, h2]
  ring

theorem main_proof :
    (∀ f : Forest, 0 < width f →
      (width f:ℝ)*secondMoment f ≤ (8*(count f:ℝ)^3+4*(count f:ℝ))/3) ∧
    (∀ m : ℕ, 0 < m → secondMoment (path m) = (8*(m:ℝ)^3+4*(m:ℝ))/3) := by
  constructor
  · intro f hw
    have hw' : (0:ℝ) < width f := by exact_mod_cast hw
    rw [second, B2_eq, B1_eq]
    have := SS_le f
    have e : (width f:ℝ) * (1 / (width f:ℝ) * (2 * (2 * (count f:ℝ) - width f) +
        (2 * SS f - 4 * (count f:ℝ) + 2 * (width f:ℝ))) +
        1 / (width f:ℝ) * ((width f:ℝ) + (2 * (count f:ℝ) - width f)))
        = 2 * (count f:ℝ) + 2 * SS f := by
      field_simp; ring
    rw [e]; linarith
  · intro m hm
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [second, B2_eq, B1_eq, SS_path, count_path]
    have : width (path (n+1)) = 1 := by simp [path, width]
    rw [this]; push_cast; ring

end OMA.S_mo_435603

theorem OMA.solution : type_of% @OMA.S_mo_435603.main := by
  exact OMA.S_mo_435603.main_proof
