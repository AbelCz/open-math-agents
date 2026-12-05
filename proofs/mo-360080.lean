import OMAStatements.S_mo_360080
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_360080.main := by
  intro R _ a S Q f
  have hia : algebraMap R S a * IsLocalization.Away.invSelf (S := S) a = 1 :=
    IsLocalization.Away.mul_invSelf a
  have hQa : Ideal.Quotient.mk (Ideal.span {a}) a = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
  refine ⟨?_, ?_⟩
  · intro T _ u v h
    have hf : ∀ r, u (f r) = v (f r) := fun r => by
      have := congrArg (fun g : R →+* T => g r) h
      simpa using this
    set ia := IsLocalization.Away.invSelf (S := S) a with hia_def
    set Ia : S × Q := (ia, 0) with hIa
    set E1 : S × Q := (1, 0) with hE1
    set E2 : S × Q := (0, 1) with hE2
    have hfa : f a = (algebraMap R S a, 0) := by
      show (algebraMap R S a, Ideal.Quotient.mk (Ideal.span {a}) a) = _
      rw [hQa]
    have hA1 : f a * Ia = E1 := by
      rw [hfa, hIa, hE1]; ext <;> simp [hia]
    have hA2 : f a * E2 = 0 := by
      rw [hfa, hE2]; ext <;> simp
    have hE : E1 * Ia = Ia := by rw [hE1, hIa]; ext <;> simp
    have hEE : E1 * E1 = E1 := by rw [hE1]; ext <;> simp
    have hE12 : E1 + E2 = 1 := by rw [hE1, hE2]; ext <;> simp
    have hE2' : ∀ g : S × Q →+* T, g E2 = 1 - g E1 := by
      intro g
      have := congrArg g hE12
      rw [map_add, map_one] at this
      linear_combination this
    have key : ∀ g : S × Q →+* T, g (f a) * g E1 = g (f a) ∧ g E1 = g (f a) * g Ia ∧
        g E1 * g Ia = g Ia ∧ g E1 * g E1 = g E1 ∧ g (f a) * (1 - g E1) = 0 := by
      intro g
      have h12 := hE2' g
      have h2 : g (f a) * (1 - g E1) = 0 := by
        rw [← h12, ← map_mul, hA2, map_zero]
      refine ⟨?_, ?_, ?_, ?_, h2⟩
      · linear_combination -h2
      · rw [← map_mul, hA1]
      · rw [← map_mul, hE]
      · rw [← map_mul, hEE]
    obtain ⟨u1, u2, u3, u4, u5⟩ := key u
    obtain ⟨v1, v2, v3, v4, v5⟩ := key v
    rw [hf a] at u1 u2 u5
    set α := v (f a)
    set w := u E1
    set w' := v E1
    set x := u Ia
    set y := v Ia
    have hw : w = w' := by
      have e1 : w * (w - w') = 0 := by
        have : w * (w - w') = x * (α * w - α * w') := by rw [u2]; ring
        rw [this, u1, v1]; ring
      have e2 : w' * (w' - w) = 0 := by
        have : w' * (w' - w) = y * (α * w' - α * w) := by rw [v2]; ring
        rw [this, u1, v1]; ring
      linear_combination e1 - u4 - e2 + v4
    have hxy : x = y := by
      calc x = w * x := u3.symm
        _ = (α * y) * x := by rw [hw, v2]
        _ = (α * x) * y := by ring
        _ = w * y := by rw [u2]
        _ = w' * y := by rw [hw]
        _ = y := v3
    have hS : ∀ s : S, u (s, 0) = v (s, 0) := by
      intro s
      obtain ⟨n, r, hr⟩ := IsLocalization.Away.surj a s
      have hs : (s, 0) = f r * (E1 * Ia ^ n) := by
        ext
        · show s = algebraMap R S r * (1 * ia ^ n)
          rw [← hr, one_mul, mul_assoc, ← mul_pow, hia, one_pow, mul_one]
        · show (0 : Q) = Ideal.Quotient.mk (Ideal.span {a}) r * (0 * 0 ^ n)
          simp
      rw [hs, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, hf r]
      show _ * (w * x ^ n) = _ * (w' * y ^ n)
      rw [hw, hxy]
    have hQ' : ∀ q : Q, u (0, q) = v (0, q) := by
      intro q
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
      have hs : ((0 : S), Ideal.Quotient.mk (Ideal.span {a}) r) = f r * E2 := by
        ext <;> simp [hE2, f]
      rw [hs, map_mul, map_mul, hf r, hE2' u, hE2' v]
      show _ * (1 - w) = _ * (1 - w')
      rw [hw]
    refine RingHom.ext fun p => ?_
    have hp : p = (p.1, 0) + (0, p.2) := by ext <;> simp
    rw [hp, map_add, map_add, hS, hQ']
  · intro _ hS hQ hsurj
    obtain ⟨r, hr⟩ := hsurj (1, 0)
    have hr1 : algebraMap R S r = 1 := congrArg Prod.fst hr
    have hr2 : Ideal.Quotient.mk (Ideal.span {a}) r = 0 := congrArg Prod.snd hr
    have hmem : r ∈ Ideal.span {a} := Ideal.Quotient.eq_zero_iff_mem.1 hr2
    by_cases hau : IsUnit a
    · have : Ideal.span {a} = ⊤ := Ideal.span_singleton_eq_top.2 hau
      have hsub : Subsingleton Q := Ideal.Quotient.subsingleton_iff.2 this
      exact (not_subsingleton Q) hsub
    · have ha : a ∈ nonunits R := hau
      have hrm : r ∈ nonunits R := by
        obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 hmem
        intro hu
        exact hau (isUnit_of_mul_isUnit_right hu)
      have hu1 : IsUnit (1 - r) := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits r hrm
      obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (S := S) (x := a) (a := r) (b := 1)
        (by rw [hr1, map_one])
      have hpow : a ^ n * (1 - r) = 0 := by linear_combination -hn
      have h0 : a ^ n = 0 := by
        have := (hu1.mul_left_eq_zero).1 hpow
        exact this
      have hun : IsUnit (algebraMap R S a ^ n) := IsLocalization.Away.algebraMap_pow_isUnit a n
      rw [← map_pow, h0, map_zero] at hun
      exact zero_ne_one (isUnit_zero_iff.1 hun)
