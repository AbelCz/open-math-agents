import OMAStatements.S_mo_166285
import Mathlib
open OMA.S_mo_166285 Filter
open scoped Topology

lemma radius_prop (a : ℕ → ℝ) (n : ℕ) :
    radius a n ≤ n ∧ ∀ k > n, |a k| * (2 * ((radius a n : ℕ) : ℝ)) ^ k ≤ 1 := by
  classical
  have hne : ((Finset.range (n + 1)).filter fun (r : ℕ) =>
      ∀ k > n, |a k| * (2 * (r : ℝ)) ^ k ≤ 1).Nonempty := by
    refine ⟨0, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, fun k hk => ?_⟩
    have : (0:ℕ) < k := by omega
    simp [zero_pow this.ne']
  obtain ⟨r, hr, heq⟩ := Finset.exists_mem_eq_sup _ hne id
  unfold radius
  simp only [id] at heq ⊢
  rw [heq]
  simp only [Finset.mem_filter, Finset.mem_range] at hr
  exact ⟨by omega, hr.2⟩

lemma radius_le (a : ℕ → ℝ) (n : ℕ) {r : ℕ} (hr : r ≤ n) (h : ∀ k > n, |a k| * (2 * (r : ℝ)) ^ k ≤ 1) :
    r ≤ radius a n := by
  classical
  unfold radius
  exact Finset.le_sup (f := id) (by simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, h⟩)

theorem OMA.solution : type_of% @OMA.S_mo_166285.main := by
  intro a L hs hlim
  -- radius tends to infinity
  have hrad : Tendsto (fun n => ((radius a n : ℕ) : ℝ)) atTop atTop := by
    rw [tendsto_atTop]
    intro R
    set m : ℕ := ⌈R⌉₊ with hm
    have hRm : R ≤ (m : ℝ) := Nat.le_ceil R
    have hlimk : Tendsto (fun k : ℕ => a k * (2 * (m : ℝ)) ^ k) atTop (𝓝 0) :=
      (hs (2 * (m : ℝ))).tendsto_atTop_zero
    have hev : ∀ᶠ k in atTop, |a k * (2 * (m : ℝ)) ^ k| ≤ 1 := by
      have h0 : Tendsto (fun k : ℕ => |a k * (2 * (m : ℝ)) ^ k|) atTop (𝓝 0) := by
        simpa using hlimk.abs
      exact h0.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1))
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    filter_upwards [eventually_ge_atTop (max m N)] with n hn
    have hmn : m ≤ n := le_trans (le_max_left _ _) hn
    have hNn : N ≤ n := le_trans (le_max_right _ _) hn
    have : m ≤ radius a n := radius_le a n hmn (fun k hk => by
      have := hN k (by omega)
      rwa [abs_mul, abs_pow, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * (m:ℝ))] at this)
    exact hRm.trans (by exact_mod_cast this)
  have hfL : Tendsto (fun n => ∑' k, a k * ((radius a n : ℕ) : ℝ) ^ k) atTop (𝓝 L) :=
    hlim.comp hrad
  -- error bound
  have herr : ∀ n, |(∑' k, a k * ((radius a n : ℕ) : ℝ) ^ k) - approximation a n| ≤ (1/2 : ℝ) ^ n := by
    intro n
    set r : ℝ := ((radius a n : ℕ) : ℝ) with hr
    have hprop : ∀ k > n, |a k| * (2 * r) ^ k ≤ 1 := by
      exact (radius_prop a n).2
    have hsum := hs r
    have hsplit := hsum.sum_add_tsum_nat_add (n + 1)
    unfold approximation
    have : (∑' k, a k * r ^ k) - ∑ k ∈ Finset.range (n + 1), a k * r ^ k =
        ∑' i, a (i + (n + 1)) * r ^ (i + (n + 1)) := by
      rw [← hsplit]; ring
    rw [this]
    have hb : ∀ i, |a (i + (n + 1)) * r ^ (i + (n + 1))| ≤ (1/2 : ℝ) ^ (n + 1) * (1/2) ^ i := by
      intro i
      have h1 := hprop (i + (n + 1)) (by omega)
      have hr0 : 0 ≤ r := by positivity
      rw [abs_mul, abs_pow, abs_of_nonneg hr0]
      have key : r ^ (i + (n + 1)) = (2 * r) ^ (i + (n + 1)) * (1/2 : ℝ) ^ (i + (n + 1)) := by
        rw [← mul_pow]; congr 1; ring
      calc |a (i + (n + 1))| * r ^ (i + (n + 1))
          = (|a (i + (n + 1))| * (2 * r) ^ (i + (n + 1))) * (1/2 : ℝ) ^ (i + (n + 1)) := by
            rw [key]; ring
        _ ≤ 1 * (1/2 : ℝ) ^ (i + (n + 1)) := by gcongr
        _ = (1/2 : ℝ) ^ (n + 1) * (1/2) ^ i := by rw [one_mul, pow_add, mul_comm]
    have hgs : Summable fun i : ℕ => (1/2 : ℝ) ^ (n + 1) * (1/2) ^ i :=
      (summable_geometric_two).mul_left _
    have hsn : Summable fun i => |a (i + (n + 1)) * r ^ (i + (n + 1))| :=
      Summable.of_nonneg_of_le (fun i => abs_nonneg _) hb hgs
    calc |∑' i, a (i + (n + 1)) * r ^ (i + (n + 1))|
        ≤ ∑' i, |a (i + (n + 1)) * r ^ (i + (n + 1))| := by
          have := norm_tsum_le_tsum_norm (f := fun i => a (i + (n + 1)) * r ^ (i + (n + 1)))
            (by simpa using hsn)
          simpa using this
      _ ≤ ∑' i : ℕ, (1/2 : ℝ) ^ (n + 1) * (1/2) ^ i := hsn.tsum_le_tsum hb hgs
      _ = (1/2 : ℝ) ^ n := by
          rw [tsum_mul_left, tsum_geometric_two]
          rw [pow_succ]; ring
  have herr0 : Tendsto (fun n : ℕ => (1/2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hdiff : Tendsto (fun n => (∑' k, a k * ((radius a n : ℕ) : ℝ) ^ k) - approximation a n)
      atTop (𝓝 0) := by
    apply squeeze_zero_norm herr herr0
  have := hfL.sub hdiff
  simpa using this
