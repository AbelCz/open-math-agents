import OMAStatements.S_arxiv_1901_08957

-- Problem: Minimizing lattice structures for Morse potential energy in two and three dimensions
-- Upstream: formal-conjectures statements/arxiv-1901.08957.lean:0 (declaration OMA.S_arxiv_1901_08957.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- The statement is false as formalized: with unrestricted covolume and r₀ = 1/2, 0 < α < 1,
-- the energy of the scaled cubic lattice is unbounded below, so no minimizer exists.

namespace OMA.Aux

open OMA.S_arxiv_1901_08957

/-- The l¹ size of an index. -/
noncomputable def l1 (n : Index) : ℝ := |(n.1 : ℝ)| + |(n.2.1 : ℝ)| + |(n.2.2 : ℝ)|

lemma l1_nonneg (n : Index) : 0 ≤ l1 n := by unfold l1; positivity

lemma norm_smul_eq (s : ℝ) (hs : 0 < s) (n : Index) :
    euclideanNorm (s • integerPoint n) =
      s * Real.sqrt ((n.1 : ℝ) ^ 2 + (n.2.1 : ℝ) ^ 2 + (n.2.2 : ℝ) ^ 2) := by
  unfold euclideanNorm integerPoint
  have h : (s • ![(n.1 : ℝ), (n.2.1 : ℝ), (n.2.2 : ℝ)]) 0 ^ 2 +
      (s • ![(n.1 : ℝ), (n.2.1 : ℝ), (n.2.2 : ℝ)]) 1 ^ 2 +
      (s • ![(n.1 : ℝ), (n.2.1 : ℝ), (n.2.2 : ℝ)]) 2 ^ 2 =
      s ^ 2 * ((n.1 : ℝ) ^ 2 + (n.2.1 : ℝ) ^ 2 + (n.2.2 : ℝ) ^ 2) := by
    simp [Pi.smul_apply]; ring
  rw [h, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]

lemma sqrt_le_l1 (n : Index) :
    Real.sqrt ((n.1 : ℝ) ^ 2 + (n.2.1 : ℝ) ^ 2 + (n.2.2 : ℝ) ^ 2) ≤ l1 n := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨l1_nonneg n, ?_⟩
  unfold l1
  nlinarith [abs_nonneg (n.1 : ℝ), abs_nonneg (n.2.1 : ℝ), abs_nonneg (n.2.2 : ℝ),
    sq_abs (n.1 : ℝ), sq_abs (n.2.1 : ℝ), sq_abs (n.2.2 : ℝ),
    mul_nonneg (abs_nonneg (n.1 : ℝ)) (abs_nonneg (n.2.1 : ℝ)),
    mul_nonneg (abs_nonneg (n.1 : ℝ)) (abs_nonneg (n.2.2 : ℝ)),
    mul_nonneg (abs_nonneg (n.2.1 : ℝ)) (abs_nonneg (n.2.2 : ℝ))]

lemma l1_le_two_sqrt (n : Index) :
    l1 n ≤ 2 * Real.sqrt ((n.1 : ℝ) ^ 2 + (n.2.1 : ℝ) ^ 2 + (n.2.2 : ℝ) ^ 2) := by
  have h : l1 n = Real.sqrt (l1 n ^ 2) := (Real.sqrt_sq (l1_nonneg n)).symm
  have h2 : (2 : ℝ) * Real.sqrt ((n.1 : ℝ) ^ 2 + (n.2.1 : ℝ) ^ 2 + (n.2.2 : ℝ) ^ 2) =
      Real.sqrt (4 * ((n.1 : ℝ) ^ 2 + (n.2.1 : ℝ) ^ 2 + (n.2.2 : ℝ) ^ 2)) := by
    rw [Real.sqrt_mul (by norm_num)]
    congr 1
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h2, h]
  apply Real.sqrt_le_sqrt
  unfold l1
  nlinarith [sq_abs (n.1 : ℝ), sq_abs (n.2.1 : ℝ), sq_abs (n.2.2 : ℝ),
    sq_nonneg (|(n.1 : ℝ)| - |(n.2.1 : ℝ)|), sq_nonneg (|(n.1 : ℝ)| - |(n.2.2 : ℝ)|),
    sq_nonneg (|(n.2.1 : ℝ)| - |(n.2.2 : ℝ)|)]

/-- The summand of the energy of the cubic lattice of spacing `s`. -/
noncomputable def term (α s : ℝ) (n : Index) : ℝ :=
  potential α (1 / 2) (euclideanNorm (s • integerPoint n))

lemma exp_half_lt (α : ℝ) (h1 : α < 1) : Real.exp (α * (1 / 2)) < 7 / 4 := by
  have h : Real.exp (α * (1 / 2)) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have h3 := Real.exp_one_lt_d9
  have h4 : 0 < Real.exp (1 / 2) := Real.exp_pos _
  nlinarith

lemma term_le (α s : ℝ) (h0 : 0 < α) (h1 : α < 1) (hs : 0 < s) (n : Index) :
    term α s n ≤ -(1 / 4) * Real.exp (-(α * s * l1 n)) := by
  unfold term potential
  rw [norm_smul_eq s hs n]
  set d := Real.sqrt ((n.1 : ℝ) ^ 2 + (n.2.1 : ℝ) ^ 2 + (n.2.2 : ℝ) ^ 2) with hd
  have hA := exp_half_lt α h1
  have hA0 : 0 < Real.exp (α * (1 / 2)) := Real.exp_pos _
  have hE : 0 < Real.exp (-(α * s * l1 n)) := Real.exp_pos _
  have e1 : Real.exp (-(2 * α * (s * d))) ≤ Real.exp (-(α * s * l1 n)) := by
    apply Real.exp_le_exp.mpr
    have := l1_le_two_sqrt n
    have hp : 0 < α * s := mul_pos h0 hs
    nlinarith
  have e2 : Real.exp (-(α * s * l1 n)) ≤ Real.exp (-(α * (s * d))) := by
    apply Real.exp_le_exp.mpr
    have := sqrt_le_l1 n
    have hp : 0 < α * s := mul_pos h0 hs
    nlinarith
  have e3 : 0 < Real.exp (-(2 * α * (s * d))) := Real.exp_pos _
  nlinarith

lemma term_nonpos (α s : ℝ) (h0 : 0 < α) (h1 : α < 1) (hs : 0 < s) (n : Index) :
    term α s n ≤ 0 := by
  have := term_le α s h0 h1 hs n
  have hE : 0 < Real.exp (-(α * s * l1 n)) := Real.exp_pos _
  linarith

lemma summable_int (c : ℝ) (hc : 0 < c) : Summable fun k : ℤ => Real.exp (-(c * |(k : ℝ)|)) := by
  have hg : Summable fun m : ℕ => Real.exp (-(c * (m : ℝ))) := by
    have := summable_geometric_of_lt_one (Real.exp_pos (-c)).le (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith))
    refine this.congr fun m => ?_
    rw [← Real.exp_nat_mul]
    congr 1; ring
  apply Summable.of_nat_of_neg
  · refine hg.congr fun m => ?_
    simp
  · refine hg.congr fun m => ?_
    simp

lemma summable_l1 (c : ℝ) (hc : 0 < c) : Summable fun n : Index => Real.exp (-(c * l1 n)) := by
  have h1 := summable_int c hc
  have h23 : Summable fun x : ℤ × ℤ =>
      Real.exp (-(c * |(x.1 : ℝ)|)) * Real.exp (-(c * |(x.2 : ℝ)|)) :=
    Summable.mul_of_nonneg h1 h1 (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  have h := Summable.mul_of_nonneg h1 h23 (fun _ => (Real.exp_pos _).le)
    (fun _ => (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le)
  refine h.congr fun n => ?_
  unfold l1
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1; ring

lemma summable_term (α s : ℝ) (h0 : 0 < α) (h1 : α < 1) (hs : 0 < s) :
    Summable (term α s) := by
  have hc : 0 < α * s / 2 := by positivity
  have hS := (summable_l1 (α * s / 2) hc).mul_left 4
  refine Summable.of_norm_bounded hS fun n => ?_
  have hnp := term_nonpos α s h0 h1 hs n
  rw [Real.norm_eq_abs, abs_of_nonpos hnp]
  unfold term potential
  rw [norm_smul_eq s hs n]
  set d := Real.sqrt ((n.1 : ℝ) ^ 2 + (n.2.1 : ℝ) ^ 2 + (n.2.2 : ℝ) ^ 2) with hd
  have e2 : Real.exp (-(α * (s * d))) ≤ Real.exp (-(α * s / 2 * l1 n)) := by
    apply Real.exp_le_exp.mpr
    have := l1_le_two_sqrt n
    have hp : 0 < α * s := mul_pos h0 hs
    nlinarith
  have e3 : 0 < Real.exp (-(2 * α * (s * d))) := Real.exp_pos _
  have hA0 : 0 < Real.exp (α * (1 / 2)) := Real.exp_pos _
  have e4 : 0 < Real.exp (-(α * s / 2 * l1 n)) := Real.exp_pos _
  have e5 := mul_pos hA0 e3
  linarith

/-- The cubic lattice of spacing `s` with one site. -/
noncomputable def cubic (s : ℝ) (hs : s ≠ 0) : Periodic where
  basis := LinearEquiv.smulOfNeZero ℝ Point s hs
  extraSites := 0
  site := fun _ => 0
  distinctCosets := fun i j _ => Fin.ext (by have := i.2; have := j.2; omega)

lemma energy_cubic (α s : ℝ) (hs : s ≠ 0) :
    energy α (1 / 2) (cubic s hs) = ∑' n : Index, term α s n := by
  unfold energy cubic term
  simp [LinearEquiv.smulOfNeZero_apply]

lemma unbounded (α : ℝ) (h0 : 0 < α) (h1 : α < 1) (K : ℕ) (hK : 0 < K) :
    ∃ D : Periodic, energy α (1 / 2) D ≤ -((K : ℝ) / 8) := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  set s : ℝ := 1 / (2 * α * K) with hsdef
  have hs : 0 < s := by positivity
  refine ⟨cubic s hs.ne', ?_⟩
  rw [energy_cubic]
  have hsum := summable_term α s h0 h1 hs
  let F : Finset Index := (Finset.range K).image fun k : ℕ => ((k : ℤ), ((0 : ℤ), (0 : ℤ)))
  have hle : ∑' n : Index, term α s n ≤ ∑ n ∈ F, term α s n := by
    have h := (hsum.neg).sum_le_tsum F (fun i _ => by
      have := term_nonpos α s h0 h1 hs i
      show 0 ≤ -term α s i
      linarith)
    rw [tsum_neg] at h
    simp only [Finset.sum_neg_distrib] at h
    linarith
  refine hle.trans ?_
  have hF : ∑ n ∈ F, term α s n =
      ∑ k ∈ Finset.range K, term α s ((k : ℤ), ((0 : ℤ), (0 : ℤ))) := by
    apply Finset.sum_image
    intro a _ b _ hab
    simpa using hab
  rw [hF]
  have hterm : ∀ k ∈ Finset.range K, term α s ((k : ℤ), ((0 : ℤ), (0 : ℤ))) ≤ -(1 / 8) := by
    intro k hk
    have hk' : (k : ℝ) < K := by exact_mod_cast Finset.mem_range.mp hk
    have h := term_le α s h0 h1 hs ((k : ℤ), ((0 : ℤ), (0 : ℤ)))
    have hl : l1 ((k : ℤ), ((0 : ℤ), (0 : ℤ))) = k := by
      unfold l1; simp
    rw [hl] at h
    have hx : α * s * k ≤ 1 / 2 := by
      have : α * s * k = k / (2 * K) := by
        rw [hsdef]; field_simp
      rw [this, div_le_iff₀ (by positivity)]
      nlinarith
    have hexp : (1 : ℝ) / 2 ≤ Real.exp (-(α * s * k)) := by
      have := Real.add_one_le_exp (-(α * s * k))
      linarith
    linarith
  calc ∑ k ∈ Finset.range K, term α s ((k : ℤ), ((0 : ℤ), (0 : ℤ)))
      ≤ ∑ _k ∈ Finset.range K, (-(1 / 8) : ℝ) := Finset.sum_le_sum hterm
    _ = -((K : ℝ) / 8) := by simp; ring

lemma noMin (α : ℝ) (h0 : 0 < α) (h1 : α < 1) : ¬ ∃ C : Periodic, MinPeriodic α (1 / 2) C := by
  rintro ⟨C, hC⟩
  obtain ⟨K, hK⟩ := exists_nat_gt (-(8 * energy α (1 / 2) C))
  obtain ⟨D, hD⟩ := unbounded α h0 h1 (K + 1) (Nat.succ_pos K)
  have := hC D
  push_cast at hD
  linarith

end OMA.Aux

open OMA.S_arxiv_1901_08957 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1901_08957.main) := by
  intro h
  obtain ⟨α₀, α₁, H⟩ := h (1 / 2) (by norm_num)
  have key : ∀ α : ℝ, 0 < α → α < 1 → (α₀ ≤ α ∧ α ≤ α₁) ∧ ¬ (α₀ < α ∧ α < α₁) := by
    intro α h0 h1
    have hno := OMA.Aux.noMin α h0 h1
    obtain ⟨c1, c2, c3⟩ := H α h0
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · by_contra hlt
      obtain ⟨C, hC, _⟩ := c1 (not_le.mp hlt)
      exact hno ⟨C, hC⟩
    · by_contra hlt
      obtain ⟨_, C, hC, _⟩ := c2 (not_le.mp hlt)
      exact hno ⟨C, hC⟩
    · rintro ⟨ha, hb⟩
      obtain ⟨C, hC, _⟩ := c3 ha hb
      exact hno ⟨C, hC⟩
  have k1 := key (1 / 4) (by norm_num) (by norm_num)
  have k2 := key (1 / 2) (by norm_num) (by norm_num)
  have k3 := key (3 / 4) (by norm_num) (by norm_num)
  apply k2.2
  constructor <;> linarith [k1.1.1, k3.1.2]
