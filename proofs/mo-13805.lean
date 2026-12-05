import OMAStatements.S_mo_13805
import Mathlib

open ArithmeticFunction in
theorem OMA.solution : type_of% @OMA.S_mo_13805.main := by
  intro R _ T hT m n hm hn
  have hmoebius : ∀ f : ℕ, ∑ d ∈ f.divisors, (moebius d : ℤ) = if f = 1 then 1 else 0 := by
    intro f
    have := congrArg (fun F : ArithmeticFunction ℤ => F f) moebius_mul_coe_zeta
    try simp only at this
    rw [coe_mul_zeta_apply] at this
    simpa [one_apply] using this
  have hμR : ∀ f : ℕ, ∑ d ∈ f.divisors, (moebius d : R) = if f = 1 then 1 else 0 := by
    intro f
    have := congrArg (fun z : ℤ => (z : R)) (hmoebius f)
    simp only [Int.cast_sum] at this
    rw [this]; split_ifs <;> simp
  obtain ⟨g, hgdef⟩ : ∃ g, g = Nat.gcd m n := ⟨_, rfl⟩
  have hg : 0 < g := hgdef ▸ Nat.gcd_pos_of_pos_left _ hm
  have key : ∀ d ∈ g.divisors, T (m / d) * T (n / d) =
      ∑ f ∈ g.divisors.filter (fun f => d ∣ f), T (m * n / f ^ 2) := by
    intro d hd
    have hdg : d ∣ g := Nat.dvd_of_mem_divisors hd
    have hdm : d ∣ m := by rw [hgdef] at hdg; exact hdg.trans (Nat.gcd_dvd_left _ _)
    have hdn : d ∣ n := by rw [hgdef] at hdg; exact hdg.trans (Nat.gcd_dvd_right _ _)
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    obtain ⟨m', rfl⟩ := hdm
    obtain ⟨n', rfl⟩ := hdn
    have hm' : 0 < m' := Nat.pos_of_mul_pos_left hm
    have hn' : 0 < n' := Nat.pos_of_mul_pos_left hn
    rw [Nat.mul_div_cancel_left _ hd0, Nat.mul_div_cancel_left _ hd0]
    rw [hT m' n' hm' hn']
    have hgd : g = d * Nat.gcd m' n' := by rw [hgdef, Nat.gcd_mul_left]
    obtain ⟨c, hc⟩ : ∃ c, c = Nat.gcd m' n' := ⟨_, rfl⟩
    rw [← hc]
    rw [← hc] at hgd
    subst hgd
    have hc0 : 0 < c := hc ▸ Nat.gcd_pos_of_pos_left _ hm'
    refine Finset.sum_nbij' (fun e => d * e) (fun f => f / d) ?_ ?_ ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Nat.mem_divisors] at he ⊢
      exact ⟨⟨mul_dvd_mul_left d he.1, hg.ne'⟩, dvd_mul_right _ _⟩
    · intro f hf
      simp only [Finset.mem_filter, Nat.mem_divisors] at hf ⊢
      obtain ⟨⟨h1, _⟩, k, rfl⟩ := hf
      rw [Nat.mul_div_cancel_left _ hd0]
      exact ⟨Nat.dvd_of_mul_dvd_mul_left hd0 h1, hc0.ne'⟩
    · intro e _
      simp [Nat.mul_div_cancel_left _ hd0]
    · intro f hf
      simp only [Finset.mem_filter] at hf
      obtain ⟨k, rfl⟩ := hf.2
      simp [Nat.mul_div_cancel_left _ hd0]
    · intro e he
      congr 1
      have h1 : d * m' * (d * n') = d ^ 2 * (m' * n') := by ring
      have h2 : (d * e) ^ 2 = d ^ 2 * e ^ 2 := by ring
      rw [h1, h2, Nat.mul_div_mul_left _ _ (pow_pos hd0 2)]
  have step1 : ∑ d ∈ g.divisors, (moebius d : R) * (T (m / d) * T (n / d)) =
      ∑ d ∈ g.divisors, ∑ f ∈ g.divisors.filter (fun f => d ∣ f), (moebius d : R) * T (m * n / f ^ 2) := by
    apply Finset.sum_congr rfl
    intro d hd
    rw [key d hd, Finset.mul_sum]
  have step2 : ∑ d ∈ g.divisors, ∑ f ∈ g.divisors.filter (fun f => d ∣ f), (moebius d : R) * T (m * n / f ^ 2) =
      ∑ f ∈ g.divisors, ∑ d ∈ f.divisors, (moebius d : R) * T (m * n / f ^ 2) := by
    refine Finset.sum_comm' ?_
    intro d f
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨_, hg0⟩, ⟨hf, _⟩, hdf⟩
      exact ⟨⟨hdf, ne_zero_of_dvd_ne_zero hg0 hf⟩, hf, hg0⟩
    · rintro ⟨⟨hdf, _⟩, hf, hg0⟩
      exact ⟨⟨hdf.trans hf, hg0⟩, ⟨hf, hg0⟩, hdf⟩
  rw [← hgdef, step1, step2]
  have h3 : ∀ f ∈ g.divisors, ∑ d ∈ f.divisors, (moebius d : R) * T (m * n / f ^ 2) =
      (if f = 1 then 1 else 0) * T (m * n / f ^ 2) := by
    intro f _
    rw [← Finset.sum_mul, hμR]
  rw [Finset.sum_congr rfl h3]
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  have h1 : 1 ∈ g.divisors := Nat.mem_divisors.2 ⟨one_dvd _, hg.ne'⟩
  simp [h1]
