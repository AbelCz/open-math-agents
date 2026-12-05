import OMAStatements.S_mo_237441

open OMA.S_mo_237441

def son18Tup (α : Type*) : (Fin 4 → α) ≃ α × α × α × α where
  toFun g := (g 0, g 1, g 2, g 3)
  invFun t := ![t.1, t.2.1, t.2.2.1, t.2.2.2]
  left_inv g := by funext i; fin_cases i <;> rfl
  right_inv t := rfl

lemma son18_c3 (n : ℕ) : (n.choose 3 : ℚ) = n * (n - 1) * (n - 2) / 6 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.cast_add, ih, Nat.cast_choose_two]
    push_cast; ring

lemma son18_c4 (n : ℕ) : (n.choose 4 : ℚ) = n * (n - 1) * (n - 2) * (n - 3) / 24 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.cast_add, ih, son18_c3]
    push_cast; ring

lemma son18_q (n : ℕ) (a b : Fin n) :
    (Finset.univ.filter fun x : Fin n => x ≠ a ∧ x ≠ b).card = n - (if a = b then 1 else 2) := by
  have : (Finset.univ.filter fun x : Fin n => x ≠ a ∧ x ≠ b) = Finset.univ \ {a, b} := by
    ext x; simp [not_or]
  rw [this, Finset.card_univ_diff, Fintype.card_fin]
  by_cases h : a = b
  · simp [h]
  · rw [Finset.card_pair h]; simp [h]

lemma son18_sq (n : ℕ) :
    Nat.card {g : Fin 4 → Fin n // g 0 ≠ g 2 ∧ g 0 ≠ g 3 ∧ g 1 ≠ g 2 ∧ g 1 ≠ g 3} =
      2 * n.choose 2 + 12 * n.choose 3 + 24 * n.choose 4 := by
  have h1 : Nat.card {g : Fin 4 → Fin n // g 0 ≠ g 2 ∧ g 0 ≠ g 3 ∧ g 1 ≠ g 2 ∧ g 1 ≠ g 3} =
      Nat.card {t : Fin n × Fin n × Fin n × Fin n // t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
        t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2} :=
    Nat.card_congr (Equiv.subtypeEquiv (son18Tup _) (fun g => Iff.rfl))
  rw [h1, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  simp only [Fintype.sum_prod_type]
  have h2 : ∀ a b : Fin n, (∑ c : Fin n, ∑ d : Fin n,
      if a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d then 1 else 0) = (n - (if a = b then 1 else 2)) ^ 2 := by
    intro a b
    have hh : ∀ c d : Fin n, (if a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d then 1 else 0 : ℕ) =
        (if c ≠ a ∧ c ≠ b then 1 else 0) * (if d ≠ a ∧ d ≠ b then 1 else 0) := by
      intro c d
      split_ifs <;> simp_all [ne_comm] <;> tauto
    simp_rw [hh]
    rw [← Finset.sum_mul_sum, ← Finset.card_filter, son18_q, sq]
  simp only [h2]
  have h3 : ∀ a : Fin n, (∑ b : Fin n, (n - (if a = b then 1 else 2)) ^ 2) =
      (n - 1) ^ 2 + (n - 1) * (n - 2) ^ 2 := by
    intro a
    have : ∀ b : Fin n, (n - (if a = b then 1 else 2)) ^ 2 = if a = b then (n - 1) ^ 2 else (n - 2) ^ 2 := by
      intro b; split_ifs <;> rfl
    simp only [this]
    rw [Finset.sum_ite]
    simp [Finset.filter_eq, Finset.filter_ne, Finset.card_erase_of_mem]
  simp only [h3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rcases n with _ | _ | k
  · simp
  · simp [Nat.choose_eq_zero_of_lt]
  · apply Nat.cast_injective (R := ℚ)
    push_cast [Nat.add_sub_cancel]
    rw [Nat.cast_choose_two, son18_c3, son18_c4]
    push_cast
    ring

lemma son18_T (n : ℕ) : ∑ a ∈ Finset.range n, ∑ c ∈ Finset.range a, a * c =
    2 * n.choose 3 + 3 * n.choose 4 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, ← Finset.mul_sum, Finset.sum_range_id, ← Nat.choose_two_right]
    apply Nat.cast_injective (R := ℚ)
    push_cast
    rw [Nat.cast_choose_two, son18_c3, son18_c4, son18_c3, son18_c4]
    push_cast
    ring

lemma son18_rd0 (n : ℕ) :
    Nat.card {h : Fin 4 → Fin n // h 1 < h 0 ∧ h 3 < h 2 ∧ h 2 < h 0} =
      2 * n.choose 3 + 3 * n.choose 4 := by
  have h1 : Nat.card {h : Fin 4 → Fin n // h 1 < h 0 ∧ h 3 < h 2 ∧ h 2 < h 0} =
      Nat.card {t : Fin n × Fin n × Fin n × Fin n // t.2.1 < t.1 ∧ t.2.2.2 < t.2.2.1 ∧ t.2.2.1 < t.1} :=
    Nat.card_congr (Equiv.subtypeEquiv (son18Tup _) (fun g => Iff.rfl))
  rw [h1, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  simp only [Fintype.sum_prod_type]
  have h2 : ∀ a c : Fin n, (∑ b : Fin n, ∑ d : Fin n,
      if b < a ∧ d < c ∧ c < a then 1 else 0) = if c < a then (a : ℕ) * c else 0 := by
    intro a c
    have hh : ∀ b d : Fin n, (if b < a ∧ d < c ∧ c < a then 1 else 0 : ℕ) =
        (if c < a then 1 else 0) * ((if b < a then 1 else 0) * (if d < c then 1 else 0)) := by
      intro b d
      split_ifs <;> simp_all
    have hcard : ∀ x : Fin n, (∑ b : Fin n, if b < x then 1 else 0 : ℕ) = x := by
      intro x
      rw [← Finset.card_filter]
      have : (Finset.univ.filter fun b : Fin n => b < x) = Finset.Iio x := by
        ext b; simp
      rw [this, Fin.card_Iio]
    by_cases hca : c < a
    · simp_rw [hh]
      simp only [hca, if_true, one_mul]
      rw [← Finset.sum_mul_sum, hcard, hcard]
    · simp [hca]
  have h4 : (∑ a : Fin n, ∑ c : Fin n, ∑ b : Fin n, ∑ d : Fin n,
      if b < a ∧ d < c ∧ c < a then 1 else 0) =
      ∑ a : Fin n, ∑ c : Fin n, (if c < a then (a : ℕ) * c else 0) :=
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => h2 a c
  have h3 : ∀ a : Fin n, (∑ c : Fin n, if c < a then (a : ℕ) * c else 0) = ∑ c ∈ Finset.range a, (a : ℕ) * c := by
    intro a
    have := Fin.sum_univ_eq_sum_range (fun c : ℕ => if c < (a : ℕ) then (a : ℕ) * c else 0) n
    simp only [Fin.lt_def]
    rw [this, ← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext x; simp only [Finset.mem_filter, Finset.mem_range]
    have := a.isLt
    omega
  have key : (∑ a : Fin n, ∑ c : Fin n, ∑ b : Fin n, ∑ d : Fin n,
      if b < a ∧ d < c ∧ c < a then 1 else 0) = 2 * n.choose 3 + 3 * n.choose 4 := by
    rw [h4]
    simp only [h3]
    rw [Fin.sum_univ_eq_sum_range (fun a : ℕ => ∑ c ∈ Finset.range a, a * c) n]
    exact son18_T n
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_comm)]
  convert key using 1

lemma son18_rd (n : ℕ) (κ : Fin n → ℕ) (hκ : Function.Injective κ) :
    Nat.card {g : Fin 4 → Fin n // κ (g 0) < κ (g 1) ∧ κ (g 2) < κ (g 3) ∧ κ (g 0) < κ (g 2)} =
      2 * n.choose 3 + 3 * n.choose 4 := by
  rw [← son18_rd0 n]
  let τ : Equiv.Perm (Fin n) := Fin.revPerm.trans (Tuple.sort κ)
  have hmono : StrictMono (κ ∘ Tuple.sort κ) :=
    (Tuple.monotone_sort κ).strictMono_of_injective (hκ.comp (Tuple.sort κ).injective)
  have hτ : ∀ a b : Fin n, κ (τ a) < κ (τ b) ↔ b < a := by
    intro a b
    have := hmono.lt_iff_lt (a := Fin.rev a) (b := Fin.rev b)
    simp only [Function.comp] at this
    rw [Fin.rev_lt_rev] at this
    exact this
  apply Nat.card_congr
  refine Equiv.subtypeEquiv (Equiv.arrowCongr (Equiv.refl _) τ.symm) (fun g => ?_)
  simp only [Equiv.arrowCongr_apply, Equiv.refl_symm, Equiv.coe_refl, Function.comp, id_eq]
  rw [← hτ, ← hτ, ← hτ]
  simp

lemma son18_lc_card {m : ℕ} (d : ℕ) (S : Finset (Fin m)) (hS : S.card = d + 2) :
    Fintype.card (LocalCircuit d S) = d + 2 := by
  rw [Fintype.card_subtype]
  have : (Finset.univ.filter fun U : Finset (Fin m) => U ⊆ S ∧ U.card = d + 1) = S.powersetCard (d + 1) := by
    ext U; simp [Finset.mem_powersetCard]
  rw [this, Finset.card_powersetCard, hS]
  simp

lemma son18_supp (m d : ℕ) : Nat.card (Support m d) = m.choose (d + 2) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have : (Finset.univ.filter fun S : Finset (Fin m) => S.card = d + 2) = (Finset.univ : Finset (Fin m)).powersetCard (d + 2) := by
    ext U; simp [Finset.mem_powersetCard]
  rw [this, Finset.card_powersetCard]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_237441.main := by
  intro m d _ key hkey
  constructor
  · unfold SquareSymbols
    rw [Nat.card_sigma]
    have : ∀ S : Support m d, Nat.card {f : Fin 4 → LocalCircuit d S.val // f 0 ≠ f 2 ∧ f 0 ≠ f 3 ∧ f 1 ≠ f 2 ∧ f 1 ≠ f 3} =
        2 * (d+2).choose 2 + 12 * (d+2).choose 3 + 24 * (d+2).choose 4 := by
      intro S
      let e : LocalCircuit d S.val ≃ Fin (d + 2) := Fintype.equivFinOfCardEq (son18_lc_card d S.val S.property)
      rw [← son18_sq (d + 2)]
      apply Nat.card_congr
      exact Equiv.subtypeEquiv (Equiv.arrowCongr (Equiv.refl _) e) (fun f => by simp [e.injective.ne_iff])
    simp only [this, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [← Nat.card_eq_fintype_card, son18_supp]
  · unfold RoundSymbols
    rw [Nat.card_sigma]
    have : ∀ S : Support m d, Nat.card {f : Fin 4 → LocalCircuit d S.val //
        key (f 0).val < key (f 1).val ∧ key (f 2).val < key (f 3).val ∧ key (f 0).val < key (f 2).val} =
        2 * (d+2).choose 3 + 3 * (d+2).choose 4 := by
      intro S
      let e : LocalCircuit d S.val ≃ Fin (d + 2) := Fintype.equivFinOfCardEq (son18_lc_card d S.val S.property)
      rw [← son18_rd (d + 2) (fun j => key (e.symm j).val)]
      · apply Nat.card_congr
        exact Equiv.subtypeEquiv (Equiv.arrowCongr (Equiv.refl _) e) (fun f => by simp)
      · intro i j h
        have := hkey h
        exact e.symm.injective (Subtype.ext this)
    simp only [this, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [← Nat.card_eq_fintype_card, son18_supp]
