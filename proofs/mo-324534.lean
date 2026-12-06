import OMAStatements.S_mo_324534
import Mathlib

open OMA.S_mo_324534 in
theorem OMA.solution : type_of% @OMA.S_mo_324534.main := by
  intro n w hw hwn hg
  set d := Nat.gcd n w with hd
  have hdn : d ∣ n := Nat.gcd_dvd_left n w
  have hdw : d ∣ w := Nat.gcd_dvd_right n w
  have hn : 0 < n := by omega
  haveI : NeZero n := ⟨by omega⟩
  let u : ℕ → ℤ := fun m => if m % d = 0 then 1 else 0
  let y : Fin n → ℤ := fun j => u j.val - u ((j.val + 1) % n)
  have hu : ∀ m, u (m % n) = u m := by
    intro m; simp only [u]; rw [Nat.mod_mod_of_dvd _ hdn]
  have hy0 : y ⟨0, hn⟩ ≠ 0 := by
    simp only [y, u]
    have h1 : (1 % n) % d = 1 := by
      rw [Nat.mod_mod_of_dvd _ hdn, Nat.mod_eq_of_lt (by omega)]
    simp [h1, Nat.zero_mod]
  have hker : (cyclicBand n w).mulVec y = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, cyclicBand, Matrix.of_apply, Pi.zero_apply]
    have hsum : ∑ j : Fin n, (if ∃ t < w, (i.val + t) % n = j.val then (1:ℤ) else 0) * y j
        = ∑ t ∈ Finset.range w, y ⟨(i.val + t) % n, Nat.mod_lt _ hn⟩ := by
      have hinj : Set.InjOn (fun t : ℕ => (⟨(i.val + t) % n, Nat.mod_lt _ hn⟩ : Fin n)) (Finset.range w : Set ℕ) := by
        intro a ha b hb hab
        simp only [Finset.coe_range, Set.mem_Iio] at ha hb
        have hab' : (i.val + a) % n = (i.val + b) % n := by
          simpa [Fin.ext_iff] using hab
        have := Nat.ModEq.add_left_cancel' i.val hab'
        exact Nat.ModEq.eq_of_lt_of_lt this (by omega) (by omega)
      rw [← Finset.sum_image (f := y) (g := fun t : ℕ => (⟨(i.val + t) % n, Nat.mod_lt _ hn⟩ : Fin n)) hinj]
      have hpt : ∀ j : Fin n, (if ∃ t < w, (i.val + t) % n = j.val then (1:ℤ) else 0) * y j
          = if j ∈ (Finset.range w).image (fun t : ℕ => (⟨(i.val + t) % n, Nat.mod_lt _ hn⟩ : Fin n)) then y j else 0 := by
        intro j
        have : (∃ t < w, (i.val + t) % n = j.val) ↔ j ∈ (Finset.range w).image (fun t : ℕ => (⟨(i.val + t) % n, Nat.mod_lt _ hn⟩ : Fin n)) := by
          simp only [Finset.mem_image, Finset.mem_range, Fin.ext_iff]
        by_cases h : j ∈ (Finset.range w).image (fun t : ℕ => (⟨(i.val + t) % n, Nat.mod_lt _ hn⟩ : Fin n))
        · simp [h, this.mpr h]
        · simp [h, mt this.mp h]
      simp_rw [hpt]
      rw [Finset.sum_ite_mem]; simp
    rw [hsum]
    have hy : ∀ t : ℕ, y ⟨(i.val + t) % n, Nat.mod_lt _ hn⟩ = u (i.val + t) - u (i.val + (t + 1)) := by
      intro t
      simp only [y]
      rw [hu, Nat.mod_add_mod, ← add_assoc, hu]
    simp_rw [hy]
    rw [Finset.sum_range_sub' (fun t => u (i.val + t))]
    simp only [u, add_zero]
    have : (i.val + w) % d = i.val % d := by
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdw, add_zero, Nat.mod_mod]
    rw [this]; simp
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨y, fun h => hy0 (congrFun h _), hker⟩
