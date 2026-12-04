import OMAStatements.S_mo_484164
import Mathlib

-- Credit: @AbelCz
open OMA.S_mo_484164

theorem ev_single {K : Type} [Field K] (u : Kˣ × Kˣ) (m : ℤ × ℤ) (c : K) :
    evaluate u (AddMonoidAlgebra.single m c) = c * ((u.1 : K)^m.1 * (u.2 : K)^m.2) := by
  unfold evaluate
  rw [AddMonoidAlgebra.lift_single]
  simp [smul_eq_mul]

theorem point_inj {K : Type} [Field K] (u v : Kˣ × Kˣ) (h : point u = point v) : u = v := by
  have h1 : AddMonoidAlgebra.single ((1:ℤ),(0:ℤ)) (1:K)
      - AddMonoidAlgebra.single ((0:ℤ),(0:ℤ)) (u.1 : K) ∈ point u := by
    simp only [point, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, ev_single]; simp
  have h2 : AddMonoidAlgebra.single ((0:ℤ),(1:ℤ)) (1:K)
      - AddMonoidAlgebra.single ((0:ℤ),(0:ℤ)) (u.2 : K) ∈ point u := by
    simp only [point, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, ev_single]; simp
  rw [h] at h1 h2
  simp only [point, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, ev_single] at h1 h2
  simp at h1 h2
  exact Prod.ext (Units.ext (by linear_combination -h1)) (Units.ext (by linear_combination -h2))

theorem point_max {K : Type} [Field K] (u : Kˣ × Kˣ) : (point u).IsMaximal := by
  apply RingHom.ker_isMaximal_of_surjective
  intro c
  refine ⟨AddMonoidAlgebra.single ((0:ℤ),(0:ℤ)) c, ?_⟩
  simp [ev_single]

theorem part1 : ∀ (K : Type) [Field K] [IsAlgClosed K] (u v : Kˣ × Kˣ), fullOrbit u = fullOrbit v := by
  intro K _ _ u v
  ext I
  simp only [fullOrbit, Set.mem_range]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a * u * v⁻¹, by congr 1; group⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a * v * u⁻¹, by congr 1; group⟩

theorem indep (m n : ℤ) (h : (2:ℂ)^m * (3:ℂ)^n = 1) : m = 0 ∧ n = 0 := by
  have h' : (2:ℚ)^m * (3:ℚ)^n = 1 := by
    have : (((2:ℚ)^m * (3:ℚ)^n : ℚ) : ℂ) = ((1:ℚ) : ℂ) := by push_cast; exact h
    exact_mod_cast this
  have h2 := congrArg (padicValRat 2) h'
  have h3 := congrArg (padicValRat 3) h'
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [padicValRat.mul (by positivity) (by positivity)] at h2 h3
  have a2 : padicValRat 2 (3:ℚ) = 0 := by
    have := padicValRat.of_nat (p := 2) (n := 3); simp at this; rw [this, padicValNat.eq_zero_of_not_dvd (by norm_num)]; simp
  have a3 : padicValRat 3 (2:ℚ) = 0 := by
    have := padicValRat.of_nat (p := 3) (n := 2); simp at this; rw [this, padicValNat.eq_zero_of_not_dvd (by norm_num)]; simp
  have b2 : padicValRat 2 (2:ℚ) = 1 := padicValRat.self (by norm_num)
  have b3 : padicValRat 3 (3:ℚ) = 1 := padicValRat.self (by norm_num)
  simp [b2, b3, a2, a3] at h2 h3
  exact ⟨h2, h3⟩

theorem part2 : ¬ FiniteFixedOrbits := by
  intro H
  let a : ℂˣ × ℂˣ := (Units.mk0 2 (by norm_num), Units.mk0 3 (by norm_num))
  have hind : ∀ m n : ℤ, ((a.1 : ℂ))^m * ((a.2 : ℂ))^n = 1 → m = 0 ∧ n = 0 := fun m n h => indep m n h
  let f : Laurent ℂ := AddMonoidAlgebra.single ((1:ℤ),(0:ℤ)) (1:ℂ) - AddMonoidAlgebra.single ((0:ℤ),(0:ℤ)) (1:ℂ)
  let g : Laurent ℂ := AddMonoidAlgebra.single ((0:ℤ),(1:ℤ)) (1:ℂ) - AddMonoidAlgebra.single ((0:ℤ),(0:ℤ)) (1:ℂ)
  have hf : 1 < f.coeff.support.card := by
    rw [Finset.one_lt_card]
    refine ⟨((1:ℤ),(0:ℤ)), ?_, ((0:ℤ),(0:ℤ)), ?_, by simp⟩ <;>
      simp [f, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_sub, Finsupp.single_apply, Finsupp.sub_apply]
  have hg : 1 < g.coeff.support.card := by
    rw [Finset.one_lt_card]
    refine ⟨((0:ℤ),(1:ℤ)), ?_, ((0:ℤ),(0:ℤ)), ?_, by simp⟩ <;>
      simp [g, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_sub, Finsupp.single_apply, Finsupp.sub_apply]
  have hfin := H ℂ a hind f g hf hg
  let ud : ℤ → ℂˣ × ℂˣ := fun d => ((a.1)⁻¹ ^ d, 1)
  have key : ∀ d : ℤ, orbit a (ud d) ∈ {O | (∀ P ∈ O, Ideal.IsMaximal P) ∧
      ∃ u, O = orbit a u ∧ (∃ P ∈ O, f ∈ P) ∧ (∃ Q ∈ O, g ∈ Q)} := by
    intro d
    refine ⟨?_, ud d, rfl, ⟨point (a ^ d * ud d), ⟨d, rfl⟩, ?_⟩, ⟨point (a ^ (0:ℤ) * ud d), ⟨0, rfl⟩, ?_⟩⟩
    · rintro P ⟨m, rfl⟩
      exact point_max _
    · simp [point, f, ud, ev_single]
    · simp [point, g, ud, ev_single]
  have hinj : Function.Injective (fun d : ℤ => orbit a (ud d)) := by
    intro d e hde
    have hmem : point (ud d) ∈ orbit a (ud d) := ⟨0, by simp⟩
    have hde' : orbit a (ud d) = orbit a (ud e) := hde
    rw [hde'] at hmem
    obtain ⟨k, hk⟩ := hmem
    have hu := point_inj _ _ hk
    have h2 := congrArg (fun x : ℂˣ × ℂˣ => (x.2 : ℂ)) hu
    have h1 := congrArg (fun x : ℂˣ × ℂˣ => (x.1 : ℂ)) hu
    simp [ud, a] at h1 h2
    have hk0 : k = 0 := (hind 0 k (by simpa [a] using h2)).2
    subst hk0
    simp at h1
    have := (hind (e - d) 0 (by
      simp only [a, zpow_zero, mul_one]
      show (2:ℂ)^(e-d) = 1
      rw [zpow_sub₀ (by norm_num), h1, div_self (zpow_ne_zero _ (by norm_num))])).1
    omega
  exact Set.infinite_range_of_injective hinj |>.mono (by rintro _ ⟨d, rfl⟩; exact key d) |> fun h => h hfin

theorem OMA.solution : type_of% @OMA.S_mo_484164.main := ⟨part1, part2⟩
