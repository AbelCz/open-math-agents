import OMAStatements.S_arxiv_2210_12821

namespace Son70e

lemma roots_double {K : Type} [Field K] (β : K) (h : 1 + 4 * β ^ 3 = 0) :
    ∀ t : K, t ^ 3 - 3 * β * t ^ 2 - 1 = (t + β) * (t - 2 * β) ^ 2 := by
  intro t
  linear_combination (-1 : K) * h

lemma part3 {K : Type} [Field K] (h3 : (3 : K) ≠ 0) (β : K) (h : 1 + 4 * β ^ 3 = 0) :
    {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0} = {-β, 2 * β} ∧ -β ≠ 2 * β := by
  refine ⟨?_, ?_⟩
  · ext t
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [roots_double β h t]
    constructor
    · intro ht
      rcases mul_eq_zero.mp ht with h1 | h1
      · left; linear_combination h1
      · right; have := pow_eq_zero_iff (two_ne_zero) |>.mp h1; linear_combination this
    · rintro (rfl | rfl)
      · ring
      · ring
  · intro heq
    have : 3 * β = 0 := by linear_combination -heq
    have hb : β = 0 := by
      rcases mul_eq_zero.mp this with h1 | h1
      · exact absurd h1 h3
      · exact h1
    rw [hb] at h
    norm_num at h

lemma two_imp {K : Type} [Field K] (h3 : (3 : K) ≠ 0) (β : K)
    (hS : {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0}.ncard = 2) : 1 + 4 * β ^ 3 = 0 := by
  obtain ⟨a, b, hab, hset⟩ := Set.ncard_eq_two.mp hS
  have ha : a ^ 3 - 3 * β * a ^ 2 - 1 = 0 := by
    have : a ∈ {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0} := by rw [hset]; simp
    exact this
  have hb : b ^ 3 - 3 * β * b ^ 2 - 1 = 0 := by
    have : b ∈ {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0} := by rw [hset]; simp
    exact this
  have hsub : a - b ≠ 0 := sub_ne_zero.mpr hab
  have E1 : a ^ 2 + a * b + b ^ 2 = 3 * β * (a + b) := by
    have : (a - b) * (a ^ 2 + a * b + b ^ 2 - 3 * β * (a + b)) = 0 := by
      linear_combination ha - hb
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd h1 hsub
    · linear_combination h1
  set c : K := 3 * β - a - b with hc
  have e2 : a * b + a * c + b * c = 0 := by
    rw [hc]; linear_combination E1 * (-1 : K) + 0 * ha
  have e3 : a * b * c = 1 := by
    have h1 : a * (b * c) = -a ^ 2 * (b + c) := by
      have : b * c = -a * (b + c) := by linear_combination e2
      rw [this]; ring
    have h2 : -a ^ 2 * (b + c) = 1 := by
      have : (3 : K) * β = a + b + c := by rw [hc]; ring
      linear_combination ha + (a ^ 2) * this * (-1 : K) * (-1 : K) * 0 + (-(a ^ 2)) * this * 0 + (-1 : K) * 0
    linear_combination h1 + h2
  have hfac : ∀ t : K, t ^ 3 - 3 * β * t ^ 2 - 1 = (t - a) * (t - b) * (t - c) := by
    intro t
    have : (3 : K) * β = a + b + c := by rw [hc]; ring
    linear_combination (-t) * e2 + e3 + (-(t ^ 2)) * this
  have hcroot : c ∈ ({a, b} : Set K) := by
    rw [← hset]
    show c ^ 3 - 3 * β * c ^ 2 - 1 = 0
    rw [hfac c]; ring
  have hsum : (3 : K) * β = a + b + c := by rw [hc]; ring
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcroot
  rcases hcroot with hca | hcb
  · -- c = a
    rw [hca] at e2 e3 hsum
    have ha0 : a ≠ 0 := by
      rintro rfl; simp at e3
    have h1 : a * (a + 2 * b) = 0 := by linear_combination e2
    have h2 : a = -2 * b := by
      rcases mul_eq_zero.mp h1 with h | h
      · exact absurd h ha0
      · linear_combination h
    have h4 : β = -b := by
      have : 3 * (β + b) = 0 := by rw [h2] at hsum; linear_combination hsum
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h h3
      · linear_combination h
    rw [h4]; rw [h2] at e3
    linear_combination (-1 : K) * e3 * (-1 : K) * (-1 : K) + 0 * e3
  · rw [hcb] at e2 e3 hsum
    have hb0 : b ≠ 0 := by
      rintro rfl; simp at e3
    have h1 : b * (b + 2 * a) = 0 := by linear_combination e2
    have h2 : b = -2 * a := by
      rcases mul_eq_zero.mp h1 with h | h
      · exact absurd h hb0
      · linear_combination h
    have h4 : β = -a := by
      have : 3 * (β + a) = 0 := by rw [h2] at hsum; linear_combination hsum
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h h3
      · linear_combination h
    rw [h4]; rw [h2] at e3
    linear_combination (-1 : K) * e3 * (-1 : K) * (-1 : K) + 0 * e3



lemma three_ne_zero {K : Type} [Field K] [Fintype K] (h : Fintype.card K % 3 ≠ 0) : (3 : K) ≠ 0 := by
  intro h3
  have hp : CharP K 3 := by
    haveI : Nontrivial K := inferInstance
    exact (CharP.charP_iff_prime_eq_zero Nat.prime_three).mpr (by exact_mod_cast h3)
  obtain ⟨n, hpr, hn⟩ := FiniteField.card K 3
  apply h
  rw [hn]
  have : 3 ∣ 3 ^ (n : ℕ) := dvd_pow_self 3 (PNat.ne_zero n)
  exact Nat.mod_eq_zero_of_dvd this

lemma cube_unit_inj {K : Type} [Field K] [Fintype K] (hq : Fintype.card K % 3 = 2) :
    Function.Injective (fun u : Kˣ => u ^ 3) := by
  classical
  intro u v huv
  simp only at huv
  have h1 : (u * v⁻¹) ^ 3 = 1 := by
    rw [mul_pow, inv_pow, ← huv]; simp
  have h2 : orderOf (u * v⁻¹) ∣ 3 := orderOf_dvd_of_pow_eq_one h1
  have h3 : orderOf (u * v⁻¹) ∣ Fintype.card Kˣ := orderOf_dvd_card
  rw [Fintype.card_units] at h3
  have hcop : Nat.Coprime 3 (Fintype.card K - 1) := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    have : 0 < Fintype.card K := Fintype.card_pos
    omega
  have h4 : orderOf (u * v⁻¹) ∣ 1 := by
    have := Nat.dvd_gcd h2 h3
    rwa [hcop] at this
  have h5 : orderOf (u * v⁻¹) = 1 := Nat.dvd_one.mp h4
  have h6 : u * v⁻¹ = 1 := orderOf_eq_one_iff.mp h5
  exact mul_inv_eq_one.mp h6

lemma cube_exists {K : Type} [Field K] [Fintype K] (hq : Fintype.card K % 3 = 2) (w : K) (hw : w ≠ 0) :
    ∃ x : K, x ≠ 0 ∧ x ^ 3 = w := by
  have hsurj := (Finite.injective_iff_surjective.mp (cube_unit_inj hq))
  obtain ⟨u, hu⟩ := hsurj (Units.mk0 w hw)
  refine ⟨u, u.ne_zero, ?_⟩
  have := congrArg (fun z : Kˣ => (z : K)) hu
  simpa using this

lemma cube_unique {K : Type} [Field K] [Fintype K] (hq : Fintype.card K % 3 = 2) (x y : K)
    (hx : x ≠ 0) (hy : y ≠ 0) (h : x ^ 3 = y ^ 3) : x = y := by
  have := cube_unit_inj hq (a₁ := Units.mk0 x hx) (a₂ := Units.mk0 y hy) (by
    ext; simpa using h)
  simpa using congrArg (fun z : Kˣ => (z : K)) this

end Son70e

open Son70e in
theorem OMA.solution : type_of% @OMA.S_arxiv_2210_12821.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ _ h2 hq
    have h3 : (3 : K) ≠ 0 := three_ne_zero (by omega)
    have hset : {β : K | {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0}.ncard = 2} =
        {β : K | 1 + 4 * β ^ 3 = 0} := by
      ext β
      simp only [Set.mem_setOf_eq]
      constructor
      · exact two_imp h3 β
      · intro h
        obtain ⟨h1, h2'⟩ := part3 h3 β h
        rw [h1]
        exact Set.ncard_pair h2'
    rw [hset, Set.ncard_eq_one]
    have h4 : (4 : K) ≠ 0 := by
      have : (4 : K) = 2 * 2 := by norm_num
      rw [this]; exact mul_ne_zero h2 h2
    obtain ⟨a, ha0, ha⟩ := cube_exists hq (-1 / 4) (by simpa using h4)
    refine ⟨a, ?_⟩
    ext β
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · intro h
      have hb0 : β ≠ 0 := by
        rintro rfl; norm_num at h
      have hb3 : β ^ 3 = -1 / 4 := by
        field_simp; linear_combination h
      exact cube_unique hq β a hb0 ha0 (by rw [hb3, ha])
    · rintro rfl
      field_simp at ha
      linear_combination ha
  · intro K _ _ h2 hq hnc
    have h3 : (3 : K) ≠ 0 := three_ne_zero (by omega)
    have hset : {β : K | {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0}.ncard = 2} = ∅ := by
      ext β
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro hβ
      have h := two_imp h3 β hβ
      exact hnc ⟨-2 * β, by linear_combination (-2 : K) * h⟩
    rw [hset]; simp
  · intro K _ h3 β h
    exact part3 h3 β h
