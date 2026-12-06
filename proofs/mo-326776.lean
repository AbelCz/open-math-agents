import OMAStatements.S_mo_326776

-- Problem: Relating the shortest vector of a lattice to the orthogonal complement of the lattice
-- Upstream: formal-conjectures statements/mo-326776.lean:0 (declaration OMA.S_mo_326776.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_326776 Finset Matrix in
theorem part1_326776 : ∀ (n r : ℕ), r < n → ∀ (L : Submodule ℤ (Fin n → ℤ)),
      orthogonal (orthogonal L) = L →
      ∀ (B : Fin r → Fin n → ℤ),
        Submodule.span ℤ (Set.range B) = orthogonal L →
        ∃ v ∈ L, v ≠ 0 ∧
          squaredLength v ≤ (n : ℤ) * ((2 * (entrySum B : ℤ) + 1) ^ r)^2 := by
  intro n r hrn L hL B hB
  set S : ℕ := entrySum B with hS
  set K : ℕ := (2 * S + 1) ^ r with hK
  have hK1 : 1 ≤ K := Nat.one_le_pow _ _ (by omega)
  let t : Finset (Fin r → ℤ) := Fintype.piFinset (fun _ => Finset.Icc (-((S * K : ℕ) : ℤ)) ((S * K : ℕ) : ℤ))
  have htc : t.card = (2 * S * K + 1) ^ r := by
    simp only [t, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    have e : ((S * K : ℕ) : ℤ) + 1 - -((S * K : ℕ) : ℤ) = ((2 * S * K + 1 : ℕ) : ℤ) := by
      push_cast; ring
    rw [e, Int.toNat_natCast]
  have hsc : (Finset.univ : Finset (Fin n → Fin (K + 1))).card = (K + 1) ^ n := by
    simp
  have hlt : t.card < (Finset.univ : Finset (Fin n → Fin (K + 1))).card := by
    rw [htc, hsc]
    calc (2 * S * K + 1) ^ r ≤ ((2 * S + 1) * K) ^ r := by
          apply Nat.pow_le_pow_left; nlinarith
      _ = K ^ (r + 1) := by rw [mul_pow, pow_succ, ← hK]; ring
      _ < (K + 1) ^ (r + 1) := Nat.pow_lt_pow_left (by omega) (by omega)
      _ ≤ (K + 1) ^ n := Nat.pow_le_pow_right (by omega) (by omega)
  let f : (Fin n → Fin (K + 1)) → (Fin r → ℤ) := fun x i => ∑ j, B i j * ((x j : ℕ) : ℤ)
  have hmaps : ∀ x ∈ (Finset.univ : Finset (Fin n → Fin (K + 1))), f x ∈ t := by
    intro x _
    simp only [t, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    have hA : ∑ j, (B i j).natAbs ≤ S := by
      rw [hS]; unfold entrySum
      exact Finset.single_le_sum (f := fun i => ∑ j, (B i j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hx : ∀ j, ((x j : ℕ) : ℤ) ≤ K := fun j => by exact_mod_cast Nat.lt_succ_iff.1 (x j).2
    have habs : |∑ j, B i j * ((x j : ℕ) : ℤ)| ≤ ((S * K : ℕ) : ℤ) := by
      calc |∑ j, B i j * ((x j : ℕ) : ℤ)| ≤ ∑ j, |B i j * ((x j : ℕ) : ℤ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, ((B i j).natAbs : ℤ) * K := by
          apply Finset.sum_le_sum
          intro j _
          rw [abs_mul, Int.abs_eq_natAbs, abs_of_nonneg (by positivity : (0:ℤ) ≤ ((x j : ℕ) : ℤ))]
          exact mul_le_mul_of_nonneg_left (hx j) (by positivity)
        _ = ((∑ j, (B i j).natAbs : ℕ) : ℤ) * K := by push_cast; rw [Finset.sum_mul]
        _ ≤ ((S * K : ℕ) : ℤ) := by
          rw [Nat.cast_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hA) (by positivity)
    exact abs_le.1 habs
  obtain ⟨x, _, y, _, hxy, hfxy⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
  refine ⟨fun j => ((x j : ℕ) : ℤ) - ((y j : ℕ) : ℤ), ?_, ?_, ?_⟩
  · rw [← hL]
    intro w hw
    rw [← hB] at hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨i, rfl⟩ := hw
      have := congrFun hfxy i
      simp only [f] at this
      simp only [dotProduct, mul_sub, Finset.sum_sub_distrib]
      rw [this, sub_self]
    | zero => simp
    | add a b _ _ ha hb => rw [add_dotProduct, ha, hb, add_zero]
    | smul c a _ ha => rw [smul_dotProduct, ha, smul_zero]
  · intro h
    apply hxy
    funext j
    have := congrFun h j
    simp only [Pi.zero_apply, sub_eq_zero] at this
    exact Fin.ext (by exact_mod_cast this)
  · unfold squaredLength
    have hK' : ((2 * (S : ℤ) + 1) ^ r) = (K : ℤ) := by rw [hK]; push_cast; rfl
    rw [hK']
    calc ∑ j, (((x j : ℕ) : ℤ) - ((y j : ℕ) : ℤ)) ^ 2 ≤ ∑ _j : Fin n, (K : ℤ) ^ 2 := by
          apply Finset.sum_le_sum
          intro j _
          have hx0 : (0 : ℤ) ≤ ((x j : ℕ) : ℤ) := by positivity
          have hy0 : (0 : ℤ) ≤ ((y j : ℕ) : ℤ) := by positivity
          have hx : ((x j : ℕ) : ℤ) ≤ K := by exact_mod_cast Nat.lt_succ_iff.1 (x j).2
          have hy : ((y j : ℕ) : ℤ) ≤ K := by exact_mod_cast Nat.lt_succ_iff.1 (y j).2
          nlinarith
      _ = (n : ℤ) * (K : ℤ) ^ 2 := by simp

open OMA.S_mo_326776 Matrix in
theorem orth_aux_326776 (m : ℤ) (hm : m ≠ 0) (v : Fin 2 → ℤ) :
    v ∈ orthogonal (Submodule.span ℤ ({![m, 0]} : Set (Fin 2 → ℤ))) ↔ v 0 = 0 := by
  constructor
  · intro h
    have := h ![m, 0] (Submodule.subset_span rfl)
    simp [dotProduct, Fin.sum_univ_two] at this
    exact this.resolve_left hm
  · intro h w hw
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hw
    simp [dotProduct, Fin.sum_univ_two, h]

open OMA.S_mo_326776 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_326776.main := by
  refine ⟨part1_326776, fun C => ?_⟩
  have hC : ((C : ℤ) + 1) ≠ 0 := by positivity
  refine ⟨Submodule.span ℤ ({![(C : ℤ) + 1, 0]} : Set (Fin 2 → ℤ)), ?_, ?_, ?_⟩
  · ext v
    have h1 := orth_aux_326776 ((C : ℤ) + 1) hC v
    have h2 := orth_aux_326776 1 one_ne_zero v
    show v ∈ orthogonal (Submodule.span ℤ ({![(C : ℤ) + 1, 0]} : Set (Fin 2 → ℤ))) ↔
      v ∈ orthogonal horizontalAxis
    rw [h1]
    unfold horizontalAxis
    rw [show ({![1, 0]} : Set (Fin 2 → ℤ)) = {![(1 : ℤ), 0]} from rfl, h2]
  · intro h
    have : (![(C : ℤ) + 1, 0] : Fin 2 → ℤ) ∈ (Submodule.span ℤ ({![(C : ℤ) + 1, 0]} : Set (Fin 2 → ℤ))) :=
      Submodule.subset_span rfl
    rw [h] at this
    have h0 := congrFun (Submodule.mem_bot ℤ |>.1 this) 0
    simp at h0
    exact hC h0
  · intro v hv hv0
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hv
    have ha : a ≠ 0 := by
      rintro rfl; apply hv0; simp
    unfold squaredLength
    simp [Fin.sum_univ_two]
    have h1 : 1 ≤ a ^ 2 := by
      have : 0 < a ^ 2 := by positivity
      omega
    rw [mul_pow]
    have hc0 : (0 : ℤ) ≤ C := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg ((C : ℤ) + 1))]
