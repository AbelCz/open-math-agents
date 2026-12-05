import OMAStatements.S_mo_177482

theorem OMA.solution : type_of% @OMA.S_mo_177482.main := by
  let G : Subgroup ℂˣ :=
    { carrier := {x | ∃ n : ℕ, x ^ (2 ^ n) = 1}
      mul_mem' := by
        rintro a b ⟨n, hn⟩ ⟨m, hm⟩
        refine ⟨n + m, ?_⟩
        rw [mul_pow, pow_add, pow_mul, hn, one_pow, mul_comm (2 ^ n), pow_mul, hm, one_pow, one_mul]
      one_mem' := ⟨0, by simp⟩
      inv_mem' := by
        rintro a ⟨n, hn⟩
        exact ⟨n, by rw [inv_pow, hn, inv_one]⟩ }
  -- the roots of unity of 2-power order are exactly zpowers of an element of that order
  have hcyc : ∀ (x y : ℂˣ) (a b : ℕ), orderOf x = 2 ^ a → orderOf y = 2 ^ b → a ≤ b →
      x ∈ Subgroup.zpowers y := by
    intro x y a b hx hy hab
    haveI : NeZero (2 ^ b) := ⟨by positivity⟩
    haveI : Finite (rootsOfUnity (2 ^ b) ℂ) :=
      Nat.finite_of_card_ne_zero (by rw [Complex.card_rootsOfUnity]; positivity)
    have hle : Subgroup.zpowers y ≤ rootsOfUnity (2 ^ b) ℂ := by
      rw [Subgroup.zpowers_le, mem_rootsOfUnity, ← hy]
      exact pow_orderOf_eq_one y
    have hcard : Nat.card (rootsOfUnity (2 ^ b) ℂ) ≤ Nat.card (Subgroup.zpowers y) := by
      rw [Nat.card_zpowers, hy, Complex.card_rootsOfUnity]
    have heq := Subgroup.eq_of_le_of_card_ge hle hcard
    rw [heq, mem_rootsOfUnity]
    have : orderOf x ∣ 2 ^ b := by
      rw [hx]; exact pow_dvd_pow 2 hab
    exact orderOf_dvd_iff_pow_eq_one.mp this
  have hord : ∀ x : ℂˣ, (∃ n : ℕ, x ^ (2 ^ n) = 1) → ∃ a : ℕ, orderOf x = 2 ^ a := by
    rintro x ⟨n, hn⟩
    have : orderOf x ∣ 2 ^ n := orderOf_dvd_iff_pow_eq_one.mpr hn
    exact (Nat.dvd_prime_pow Nat.prime_two).mp this |>.imp fun a h => h.2
  have key : ∀ x y : G, ∀ a b : ℕ, orderOf (x : ℂˣ) = 2 ^ a → orderOf (y : ℂˣ) = 2 ^ b → a ≤ b →
      x ∈ Subgroup.zpowers y := by
    intro x y a b hx hy hab
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hcyc _ _ a b hx hy hab)
    exact Subgroup.mem_zpowers_iff.mpr ⟨m, Subtype.ext (by simpa using hm)⟩
  refine ⟨G, ?_, ?_⟩
  · refine ⟨?_⟩
    intro hfin
    haveI : Finite G := hfin
    obtain ⟨n, hn⟩ : ∃ n : ℕ, Nat.card G < 2 ^ n := ⟨Nat.card G, Nat.lt_two_pow_self⟩
    have hle : rootsOfUnity (2 ^ n) ℂ ≤ G := by
      intro x hx
      exact ⟨n, (mem_rootsOfUnity _ _).mp hx⟩
    haveI : NeZero (2 ^ n) := ⟨by positivity⟩
    have := Subgroup.card_le_of_le hle
    rw [Complex.card_rootsOfUnity] at this
    omega
  · intro H K
    by_contra hcon
    push_neg at hcon
    obtain ⟨h, hH, hhK⟩ := Set.not_subset.mp hcon.1
    obtain ⟨k, hK, hkH⟩ := Set.not_subset.mp hcon.2
    obtain ⟨a, ha⟩ := hord h h.2
    obtain ⟨b, hb⟩ := hord k k.2
    rcases le_total a b with hab | hab
    · exact hhK (K.zpowers_le.mpr hK (key h k a b ha hb hab))
    · exact hkH (H.zpowers_le.mpr hH (key k h b a hb ha hab))
