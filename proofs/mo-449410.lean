import OMAStatements.S_mo_449410

-- Problem: mo-449410
-- Upstream: formal-conjectures statements/mo-449410.lean:0 (declaration OMA.S_mo_449410.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Explicit Moebius map sending p i, p j, p k to q i, q j, q k; equality of cross-ratios
-- (cross-multiplied) shows it sends every other p l to q l.

theorem OMA.solution : type_of% @OMA.S_mo_449410.main := by
  intro n p q hp hq i j k hij hik hjk h
  have hx12 : p i - p j ≠ 0 := sub_ne_zero.mpr (hp.ne hij)
  have hx13 : p i - p k ≠ 0 := sub_ne_zero.mpr (hp.ne hik)
  have hx23 : p j - p k ≠ 0 := sub_ne_zero.mpr (hp.ne hjk)
  have hy12 : q i - q j ≠ 0 := sub_ne_zero.mpr (hq.ne hij)
  have hy13 : q i - q k ≠ 0 := sub_ne_zero.mpr (hq.ne hik)
  have hy23 : q j - q k ≠ 0 := sub_ne_zero.mpr (hq.ne hjk)
  refine ⟨(p i - p k) * (q j - q k) * q i - (q i - q k) * (p j - p k) * q j,
    (q i - q k) * (p j - p k) * p i * q j - (p i - p k) * (q j - q k) * p j * q i,
    (p i - p k) * (q j - q k) - (q i - q k) * (p j - p k),
    (q i - q k) * (p j - p k) * p i - (p i - p k) * (q j - q k) * p j, ?_, ?_⟩
  · have hdet : ((p i - p k) * (q j - q k) * q i - (q i - q k) * (p j - p k) * q j) *
        ((q i - q k) * (p j - p k) * p i - (p i - p k) * (q j - q k) * p j) -
        ((q i - q k) * (p j - p k) * p i * q j - (p i - p k) * (q j - q k) * p j * q i) *
        ((p i - p k) * (q j - q k) - (q i - q k) * (p j - p k))
        = (q i - q k) * (p j - p k) * ((p i - p k) * (q j - q k)) * (p i - p j) * (q i - q j) := by
      ring
    rw [hdet]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hy13 hx23) (mul_ne_zero hx13 hy23))
      hx12) hy12
  · intro l
    by_cases hli : l = i
    · subst hli
      have hden : ((p l - p k) * (q j - q k) - (q l - q k) * (p j - p k)) * p l +
          ((q l - q k) * (p j - p k) * p l - (p l - p k) * (q j - q k) * p j)
          = (p l - p k) * (q j - q k) * (p l - p j) := by ring
      have hne : (p l - p k) * (q j - q k) * (p l - p j) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hx13 hy23) hx12
      refine ⟨by rw [hden]; exact hne, ?_⟩
      rw [eq_div_iff (by rw [hden]; exact hne)]
      ring
    by_cases hlj : l = j
    · subst hlj
      have hden : ((p i - p k) * (q l - q k) - (q i - q k) * (p l - p k)) * p l +
          ((q i - q k) * (p l - p k) * p i - (p i - p k) * (q l - q k) * p l)
          = (q i - q k) * (p l - p k) * (p i - p l) := by ring
      have hne : (q i - q k) * (p l - p k) * (p i - p l) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hy13 hx23) hx12
      refine ⟨by rw [hden]; exact hne, ?_⟩
      rw [eq_div_iff (by rw [hden]; exact hne)]
      ring
    by_cases hlk : l = k
    · subst hlk
      have hden : ((p i - p l) * (q j - q l) - (q i - q l) * (p j - p l)) * p l +
          ((q i - q l) * (p j - p l) * p i - (p i - p l) * (q j - q l) * p j)
          = (p j - p l) * (p i - p l) * (q i - q j) := by ring
      have hne : (p j - p l) * (p i - p l) * (q i - q j) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hx23 hx13) hy12
      refine ⟨by rw [hden]; exact hne, ?_⟩
      rw [eq_div_iff (by rw [hden]; exact hne)]
      ring
    have hl := h l hli hlj hlk
    have hz1 : p i - p l ≠ 0 := sub_ne_zero.mpr (hp.ne (Ne.symm hli))
    have hw1 : q i - q l ≠ 0 := sub_ne_zero.mpr (hq.ne (Ne.symm hli))
    unfold OMA.S_mo_449410.cr at hl
    rw [div_eq_div_iff (mul_ne_zero hz1 hx23) (mul_ne_zero hw1 hy23)] at hl
    have hden : ((p i - p k) * (q j - q k) - (q i - q k) * (p j - p k)) * p l +
        ((q i - q k) * (p j - p k) * p i - (p i - p k) * (q j - q k) * p j) ≠ 0 := by
      intro hd
      have hl0 : (p i - p k) * (p j - p l) * ((q i - q l) * (q j - q k)) - (q i - q k) * (q j - q l) * ((p i - p l) * (p j - p k)) = 0 := sub_eq_zero.mpr hl
      have h0 : (q i - q k) * (p j - p k) * (p i - p l) * (q i - q j) = 0 := by
        have e : (q i - q k) * (p j - p k) * (p i - p l) * (q i - q j)
            = ((p i - p k) * (p j - p l) * ((q i - q l) * (q j - q k)) - (q i - q k) * (q j - q l) * ((p i - p l) * (p j - p k))) - (q l - q i) * (((p i - p k) * (q j - q k) - (q i - q k) * (p j - p k)) * p l +
          ((q i - q k) * (p j - p k) * p i - (p i - p k) * (q j - q k) * p j)) := by ring
        rw [e, hl0, hd]
        ring
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hy13 hx23) hz1) hy12 h0
    refine ⟨hden, ?_⟩
    rw [eq_div_iff hden]
    have e : q l * (((p i - p k) * (q j - q k) - (q i - q k) * (p j - p k)) * p l +
          ((q i - q k) * (p j - p k) * p i - (p i - p k) * (q j - q k) * p j)) - (((p i - p k) * (q j - q k) * q i - (q i - q k) * (p j - p k) * q j) * p l +
          ((q i - q k) * (p j - p k) * p i * q j - (p i - p k) * (q j - q k) * p j * q i))
        = (p i - p k) * (p j - p l) * ((q i - q l) * (q j - q k)) - (q i - q k) * (q j - q l) * ((p i - p l) * (p j - p k)) := by ring
    exact sub_eq_zero.mp (e.trans (sub_eq_zero.mpr hl))
