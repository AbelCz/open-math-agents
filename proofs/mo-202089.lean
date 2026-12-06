import OMAStatements.S_mo_202089
import Mathlib

open OMA.S_mo_202089

theorem son18_p1a (m n t : ℕ) (ht : 1 ≤ t) (E : Finset (Fin m × Fin n))
    (h : m * (t - 1) < E.card) : HasSubboard E 1 t := by
  classical
  obtain ⟨a, -, ha⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := E) (t := (Finset.univ : Finset (Fin m))) (f := Prod.fst) (n := t - 1)
    (by intros; simp) (by simpa using h)
  have hinj : Set.InjOn Prod.snd (E.filter (fun p => p.1 = a) : Set (Fin m × Fin n)) := by
    intro p hp q hq hpq
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hp hq
    exact Prod.ext (hp.2.trans hq.2.symm) hpq
  have hcard : t ≤ ((E.filter (fun p => p.1 = a)).image Prod.snd).card := by
    rw [Finset.card_image_of_injOn hinj]; omega
  obtain ⟨B, hB, hBc⟩ := Finset.exists_subset_card_eq hcard
  refine ⟨{a}, B, by simp, hBc, ?_⟩
  intro p hp
  simp only [Finset.mem_product, Finset.mem_singleton] at hp
  have := hB hp.2
  simp only [Finset.mem_image, Finset.mem_filter] at this
  obtain ⟨q, ⟨hq, hqa⟩, hqp⟩ := this
  have : q = p := Prod.ext (hqa.trans hp.1.symm) hqp
  rwa [← this]

theorem son18_p1b (m n t : ℕ) (ht : 1 ≤ t) (htn : t ≤ n) :
    ∃ E : Finset (Fin m × Fin n), E.card = m * (t - 1) ∧ ¬ HasSubboard E 1 t := by
  classical
  refine ⟨Finset.univ.filter (fun p => p.2.val < t - 1), ?_, ?_⟩
  · have h1 : (Finset.univ.filter (fun p : Fin m × Fin n => p.2.val < t - 1)) =
        (Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ.filter (fun j : Fin n => j.val < t - 1)) := by
      ext ⟨a, b⟩; simp
    have h2 : ((Finset.univ.filter (fun j : Fin n => j.val < t - 1)).image Fin.val) =
        Finset.range (t - 1) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact hj
      · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
    have h3 := congrArg Finset.card h2
    rw [Finset.card_image_of_injective _ Fin.val_injective] at h3
    rw [h1, Finset.card_product, h3]; simp
  · rintro ⟨A, B, hA, hB, hs⟩
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hA
    have : B.card ≤ (Finset.range (t - 1)).card := by
      apply Finset.card_le_card_of_injOn Fin.val
      · intro b hb
        have := hs (Finset.mk_mem_product (Finset.mem_singleton_self a) hb)
        simpa using this
      · intro x _ y _ h; exact Fin.val_injective h
    simp at this; omega

theorem son18_2a (m n s t : ℕ) (E : Finset (Fin m × Fin n)) (h : ¬ HasSubboard E s t) :
    ∑ c : Fin n, Nat.choose ((E.filter (fun p => p.2 = c)).card) s ≤ (t - 1) * Nat.choose m s := by
  classical
  let col : Fin n → Finset (Fin m) := fun c => Finset.univ.filter (fun a => (a, c) ∈ E)
  have hcol : ∀ c, (E.filter (fun p => p.2 = c)).card = (col c).card := by
    intro c
    apply Finset.card_bij (fun p _ => p.1)
    · rintro ⟨a, b⟩ hp
      simp only [Finset.mem_filter] at hp
      obtain ⟨hp1, rfl⟩ := hp
      simp [col, hp1]
    · rintro ⟨a, b⟩ hp ⟨a', b'⟩ hq h
      simp only [Finset.mem_filter] at hp hq
      simp only at h
      obtain ⟨_, rfl⟩ := hp
      obtain ⟨_, rfl⟩ := hq
      simp [h]
    · intro a ha
      simp only [col, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      exact ⟨(a, c), by simp [ha], rfl⟩
  set P : Finset (Finset (Fin m)) := Finset.powersetCard s Finset.univ with hP
  have hch : ∀ c, Nat.choose ((E.filter (fun p => p.2 = c)).card) s =
      ∑ S ∈ P, if S ⊆ col c then 1 else 0 := by
    intro c
    rw [hcol, ← Finset.card_powersetCard, ← Finset.card_filter]
    congr 1
    ext S
    simp [hP, Finset.mem_powersetCard]
    tauto
  simp_rw [hch]
  rw [Finset.sum_comm]
  have hb : ∀ S ∈ P, (∑ c : Fin n, if S ⊆ col c then 1 else 0) ≤ t - 1 := by
    intro S hS
    rw [← Finset.card_filter]
    by_contra hlt
    push_neg at hlt
    obtain ⟨B, hB, hBc⟩ := Finset.exists_subset_card_eq (s := Finset.univ.filter (fun c => S ⊆ col c)) (show t ≤ _ by omega)
    apply h
    refine ⟨S, B, ?_, hBc, ?_⟩
    · simpa [hP, Finset.mem_powersetCard] using hS
    · intro p hp
      rw [Finset.mem_product] at hp
      have := hB hp.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      have := this hp.1
      simpa [col] using this
  calc ∑ S ∈ P, (∑ c : Fin n, if S ⊆ col c then 1 else 0) ≤ ∑ S ∈ P, (t - 1) :=
        Finset.sum_le_sum hb
    _ = (t - 1) * Nat.choose m s := by
        simp [hP, Finset.card_powersetCard, mul_comm]

theorem son18_card_sum (m n : ℕ) (E : Finset (Fin m × Fin n)) :
    E.card = ∑ c : Fin n, (E.filter (fun p => p.2 = c)).card := by
  classical
  exact Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ) (by intros; simp)

theorem son18_2b (m n s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t) (E : Finset (Fin m × Fin n))
    (h : ¬ HasSubboard E s t) :
    (E.card : ℝ) ≤ ((t : ℝ) - 1) ^ (1 / (s : ℝ)) * (m : ℝ) * (n : ℝ) ^ (1 - 1 / (s : ℝ)) +
            ((s : ℝ) - 1) * (n : ℝ) := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  have h2a := son18_2a m n (k + 1) t E h
  set d : Fin n → ℕ := fun c => (E.filter (fun p => p.2 = c)).card with hd
  have hsum : E.card = ∑ c, d c := son18_card_sum m n E
  have h3 : ∑ c, (d c + 1 - (k + 1)) ^ (k + 1) ≤ (t - 1) * m ^ (k + 1) := by
    calc ∑ c, (d c + 1 - (k + 1)) ^ (k + 1) ≤ ∑ c, (d c).descFactorial (k + 1) :=
          Finset.sum_le_sum (fun c _ => Nat.pow_sub_le_descFactorial _ _)
      _ = (k + 1).factorial * ∑ c, (d c).choose (k + 1) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun c _ => Nat.descFactorial_eq_factorial_mul_choose _ _)
      _ ≤ (k + 1).factorial * ((t - 1) * m.choose (k + 1)) := Nat.mul_le_mul_left _ h2a
      _ = (t - 1) * m.descFactorial (k + 1) := by
          rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
      _ ≤ (t - 1) * m ^ (k + 1) := Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)
  set x : Fin n → ℝ := fun c => ((d c + 1 - (k + 1) : ℕ) : ℝ) with hx
  have hx0 : ∀ c ∈ (Finset.univ : Finset (Fin n)), 0 ≤ x c := fun c _ => Nat.cast_nonneg _
  have h3r : ∑ c, x c ^ (k + 1) ≤ ((t : ℝ) - 1) * (m : ℝ) ^ (k + 1) := by
    have := (Nat.cast_le (α := ℝ)).mpr h3
    push_cast [Nat.cast_sub ht] at this
    simpa [hx] using this
  have hpm : (∑ c, x c) ^ (k + 1) ≤ (n : ℝ) ^ k * ∑ c, x c ^ (k + 1) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have := pow_sum_div_card_le_sum_pow hx0 k
      simp only [Finset.card_univ, Fintype.card_fin] at this
      rw [div_le_iff₀ (by positivity)] at this
      linarith
  have ht0 : (0 : ℝ) ≤ (t : ℝ) - 1 := by
    have : (1 : ℝ) ≤ t := by exact_mod_cast ht
    linarith
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  set R : ℝ := ((t : ℝ) - 1) ^ (1 / ((k + 1 : ℕ) : ℝ)) * (m : ℝ) *
    (n : ℝ) ^ (1 - 1 / ((k + 1 : ℕ) : ℝ)) with hR
  have hR0 : 0 ≤ R := by positivity
  have hRp : R ^ (k + 1) = ((t : ℝ) - 1) * (m : ℝ) ^ (k + 1) * (n : ℝ) ^ k := by
    rw [hR, mul_pow, mul_pow]
    have e1 : (((t : ℝ) - 1) ^ (1 / ((k + 1 : ℕ) : ℝ))) ^ (k + 1) = (t : ℝ) - 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht0]
      have : 1 / ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) = 1 := by field_simp
      rw [this, Real.rpow_one]
    have e2 : ((n : ℝ) ^ (1 - 1 / ((k + 1 : ℕ) : ℝ))) ^ (k + 1) = (n : ℝ) ^ k := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
      have : (1 - 1 / ((k + 1 : ℕ) : ℝ)) * ((k + 1 : ℕ) : ℝ) = (k : ℝ) := by
        push_cast; field_simp; ring
      rw [this, Real.rpow_natCast]
    rw [e1, e2]
  have hX : ∑ c, x c ≤ R := by
    rw [← pow_le_pow_iff_left₀ (Finset.sum_nonneg hx0) hR0 (Nat.succ_ne_zero k), hRp]
    calc (∑ c, x c) ^ (k + 1) ≤ (n : ℝ) ^ k * ∑ c, x c ^ (k + 1) := hpm
      _ ≤ (n : ℝ) ^ k * (((t : ℝ) - 1) * (m : ℝ) ^ (k + 1)) :=
          mul_le_mul_of_nonneg_left h3r (by positivity)
      _ = _ := by ring
  have hE : (E.card : ℝ) ≤ ∑ c, x c + k * n := by
    have : E.card ≤ ∑ c, (d c + 1 - (k + 1) + k) := by
      rw [hsum]; exact Finset.sum_le_sum (fun c _ => by omega)
    have h' := (Nat.cast_le (α := ℝ)).mpr this
    push_cast [Finset.sum_add_distrib] at h'
    simp [hx] at h' ⊢
    linarith
  have : (((k + 1 : ℕ) : ℝ) - 1) = k := by push_cast; ring
  rw [this]
  linarith

theorem son18_swap (m n s t : ℕ) (E : Finset (Fin m × Fin n)) (h : ¬ HasSubboard E s t) :
    ¬ HasSubboard (E.image Prod.swap) t s := by
  rintro ⟨A, B, hA, hB, hs⟩
  apply h
  refine ⟨B, A, hB, hA, ?_⟩
  intro p hp
  rw [Finset.mem_product] at hp
  have := hs (Finset.mk_mem_product hp.2 hp.1)
  simp only [Finset.mem_image] at this
  obtain ⟨q, hq, hqe⟩ := this
  have : q = p := by
    obtain ⟨q1, q2⟩ := q
    obtain ⟨p1, p2⟩ := p
    simp only [Prod.swap_prod_mk, Prod.mk.injEq] at hqe
    simp [hqe.1, hqe.2]
  rwa [← this]

theorem son18_3 (m n : ℕ) (hn : 0 < n) (E : Finset (Fin m × Fin n)) (h : ¬ HasSubboard E 2 2) :
    (E.card : ℝ) ≤ ((n : ℝ) / 2) * (1 + Real.sqrt (1 + 4 * (m : ℝ) * ((m : ℝ) - 1) / (n : ℝ))) := by
  classical
  have h2a := son18_2a m n 2 2 E h
  set d : Fin n → ℕ := fun c => (E.filter (fun p => p.2 = c)).card with hd
  have hsum : E.card = ∑ c, d c := son18_card_sum m n E
  have hr : ∑ c : Fin n, ((d c : ℝ) * ((d c : ℝ) - 1)) ≤ (m : ℝ) * ((m : ℝ) - 1) := by
    have := (Nat.cast_le (α := ℝ)).mpr h2a
    simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_choose_two] at this
    norm_num at this
    rw [← Finset.sum_div] at this
    linarith
  set e : ℝ := (E.card : ℝ) with he
  have hes : e = ∑ c, (d c : ℝ) := by rw [he, hsum]; push_cast; rfl
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := fun c => (d c : ℝ))
  simp only [Finset.card_univ, Fintype.card_fin] at hcs
  have hsq : ∑ c : Fin n, (d c : ℝ) ^ 2 = ∑ c : Fin n, ((d c : ℝ) * ((d c : ℝ) - 1)) + e := by
    rw [hes, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun c _ => by ring)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hq : e ^ 2 ≤ n * ((m : ℝ) * ((m : ℝ) - 1) + e) := by
    have h1 : e ^ 2 ≤ n * ∑ c : Fin n, (d c : ℝ) ^ 2 := by rw [hes]; exact hcs
    have h2 : (n : ℝ) * ∑ c : Fin n, (d c : ℝ) ^ 2 ≤ n * ((m : ℝ) * ((m : ℝ) - 1) + e) :=
      mul_le_mul_of_nonneg_left (by rw [hsq]; linarith) hn'.le
    linarith
  have hy : (2 * e / n - 1) ^ 2 ≤ 1 + 4 * (m : ℝ) * ((m : ℝ) - 1) / n := by
    have : (2 * e / n - 1) ^ 2 - (1 + 4 * (m : ℝ) * ((m : ℝ) - 1) / n) =
        4 * (e ^ 2 - n * e - n * ((m : ℝ) * ((m : ℝ) - 1))) / n ^ 2 := by
      field_simp; ring
    have h0 : 4 * (e ^ 2 - n * e - n * ((m : ℝ) * ((m : ℝ) - 1))) / (n : ℝ) ^ 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
    linarith
  have hab := Real.abs_le_sqrt hy
  have hle := (le_abs_self _).trans hab
  have : 2 * e / n ≤ 1 + Real.sqrt (1 + 4 * (m : ℝ) * ((m : ℝ) - 1) / n) := by linarith
  rw [div_le_iff₀ hn'] at this
  nlinarith

theorem son18_4a (E : Finset (Fin 7 × Fin 7)) (h : 22 ≤ E.card) : HasSubboard E 2 2 := by
  by_contra hc
  have := son18_3 7 7 (by norm_num) E hc
  have h25 : Real.sqrt (1 + 4 * ((7 : ℕ) : ℝ) * (((7 : ℕ) : ℝ) - 1) / ((7 : ℕ) : ℝ)) = 5 := by
    rw [show (1 + 4 * ((7 : ℕ) : ℝ) * (((7 : ℕ) : ℝ) - 1) / ((7 : ℕ) : ℝ)) = 5 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [h25] at this
  have h22 : (22 : ℝ) ≤ E.card := by exact_mod_cast h
  norm_num at this
  linarith

theorem son18_4b : ∃ E : Finset (Fin 7 × Fin 7), E.card = 21 ∧ ¬ HasSubboard E 2 2 := by
  refine ⟨Finset.univ.filter (fun p : Fin 7 × Fin 7 => (p.2.val + 7 - p.1.val) % 7 = 0 ∨
    (p.2.val + 7 - p.1.val) % 7 = 1 ∨ (p.2.val + 7 - p.1.val) % 7 = 3), by decide, ?_⟩
  rintro ⟨A, B, hA, hB, hs⟩
  obtain ⟨a1, a2, ha, rfl⟩ := Finset.card_eq_two.mp hA
  obtain ⟨b1, b2, hb, rfl⟩ := Finset.card_eq_two.mp hB
  have key : ∀ a1 a2 b1 b2 : Fin 7, a1 ≠ a2 → b1 ≠ b2 →
      ¬ (((b1.val + 7 - a1.val) % 7 = 0 ∨ (b1.val + 7 - a1.val) % 7 = 1 ∨ (b1.val + 7 - a1.val) % 7 = 3) ∧
        ((b2.val + 7 - a1.val) % 7 = 0 ∨ (b2.val + 7 - a1.val) % 7 = 1 ∨ (b2.val + 7 - a1.val) % 7 = 3) ∧
        ((b1.val + 7 - a2.val) % 7 = 0 ∨ (b1.val + 7 - a2.val) % 7 = 1 ∨ (b1.val + 7 - a2.val) % 7 = 3) ∧
        ((b2.val + 7 - a2.val) % 7 = 0 ∨ (b2.val + 7 - a2.val) % 7 = 1 ∨ (b2.val + 7 - a2.val) % 7 = 3)) := by
    decide
  have m11 := hs (Finset.mk_mem_product (by simp : a1 ∈ ({a1, a2} : Finset (Fin 7))) (by simp : b1 ∈ ({b1, b2} : Finset (Fin 7))))
  have m12 := hs (Finset.mk_mem_product (by simp : a1 ∈ ({a1, a2} : Finset (Fin 7))) (by simp : b2 ∈ ({b1, b2} : Finset (Fin 7))))
  have m21 := hs (Finset.mk_mem_product (by simp : a2 ∈ ({a1, a2} : Finset (Fin 7))) (by simp : b1 ∈ ({b1, b2} : Finset (Fin 7))))
  have m22 := hs (Finset.mk_mem_product (by simp : a2 ∈ ({a1, a2} : Finset (Fin 7))) (by simp : b2 ∈ ({b1, b2} : Finset (Fin 7))))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at m11 m12 m21 m22
  exact key a1 a2 b1 b2 ha hb ⟨m11, m12, m21, m22⟩

theorem OMA.solution : type_of% @OMA.S_mo_202089.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m n t ht htn
    exact ⟨fun E h => son18_p1a m n t ht E h, son18_p1b m n t ht htn⟩
  · intro m n s t hs ht E h
    refine ⟨son18_2a m n s t E h, son18_2b m n s t hs ht E h, ?_⟩
    have := son18_2b n m t s ht hs (E.image Prod.swap) (son18_swap m n s t E h)
    rwa [Finset.card_image_of_injective _ Prod.swap_injective] at this
  · intro m n hn E h
    exact son18_3 m n hn E h
  · exact ⟨fun E h => son18_4a E h, son18_4b⟩
