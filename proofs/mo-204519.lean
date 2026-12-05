import OMAStatements.S_mo_204519

open OMA.S_mo_204519 Matrix

lemma sign_add_one (b : ZMod 2) : sign (b + 1) = - sign b := by
  fin_cases b <;> decide

lemma dot_add {n : ℕ} (x y γ : Fin n → ZMod 2) : dot (x + y) γ = dot x γ + dot y γ := by
  simp [dot, add_mul, Finset.sum_add_distrib]

lemma sum_sign_zero {n : ℕ} (γ : Fin n → ZMod 2) (hγ : γ ≠ 0) :
    ∑ x : Fin n → ZMod 2, sign (dot x γ) = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, γ i ≠ 0 := by
    by_contra h; push_neg at h; exact hγ (funext h)
  have h1 : γ i = 1 := by
    have : ∀ b : ZMod 2, b ≠ 0 → b = 1 := by decide
    exact this _ hi
  have hδ : dot (Pi.single i (1 : ZMod 2)) γ = 1 := by
    simp [dot, Pi.single_apply, h1]
  have e := Equiv.sum_comp (Equiv.addRight (Pi.single i (1 : ZMod 2))) (fun x => sign (dot x γ))
  simp only [Equiv.coe_addRight, dot_add, hδ, sign_add_one, Finset.sum_neg_distrib] at e
  linarith

lemma exists_orth {n m : ℕ} (hm : m < n) (w : Fin m → Fin n → ZMod 2) :
    ∃ γ : Fin n → ZMod 2, γ ≠ 0 ∧ ∀ i, dot (w i) γ = 0 := by
  let M : Matrix (Fin m) (Fin n) (ZMod 2) := Matrix.of w
  have hne : LinearMap.ker M.mulVecLin ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hm)
  obtain ⟨γ, hγ, hγ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨γ, hγ0, fun i => ?_⟩
  have := congrFun (LinearMap.mem_ker.mp hγ) i
  simpa [M, Matrix.mulVec, dotProduct, dot] using this

lemma walsh_eq {n : ℕ} (f : (Fin n → ZMod 2) → Bool) (γ : Fin n → ZMod 2) :
    walsh f γ = ∑ x : Fin n → ZMod 2, sign (dot x γ) -
      2 * ∑ x ∈ Finset.univ.filter (fun x => f x = true), sign (dot x γ) := by
  unfold walsh
  rw [Finset.mul_sum, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  cases h : f x <;> simp <;> ring

lemma sign_abs (b : ZMod 2) : |sign b| = 1 := by
  unfold sign; split_ifs <;> simp

theorem OMA.solution : type_of% @OMA.S_mo_204519.main := by
  intro n f s
  refine ⟨?_, ?_, ?_⟩
  · rw [walsh_eq]
    have h0 : ∀ x : Fin n → ZMod 2, sign (dot x 0) = 1 := by
      intro x; simp [dot, sign]
    simp only [h0, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      smul_eq_mul, mul_one]
    simp [s]
  · intro γ hγ
    rw [walsh_eq, sum_sign_zero γ hγ, zero_sub, abs_neg, abs_mul]
    have : |∑ x ∈ Finset.univ.filter (fun x => f x = true), sign (dot x γ)| ≤ (s : ℤ) := by
      calc _ ≤ ∑ x ∈ Finset.univ.filter (fun x => f x = true), |sign (dot x γ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = s := by simp [sign_abs, s]
    simp only [abs_two]
    linarith
  · intro hn hs
    have hbound : ∀ γ : Fin n → ZMod 2, γ ≠ 0 → walsh f γ =
        -2 * ∑ x ∈ Finset.univ.filter (fun x => f x = true), sign (dot x γ) := by
      intro γ hγ
      rw [walsh_eq, sum_sign_zero γ hγ]; ring
    rcases Nat.eq_zero_or_pos s with h0 | hpos
    · refine ⟨Pi.single ⟨0, hn⟩ 1, ?_, ?_⟩
      · intro h
        have := congrFun h ⟨0, hn⟩
        simp at this
      · have hne : (Pi.single ⟨0, hn⟩ 1 : Fin n → ZMod 2) ≠ 0 := by
          intro h
          have := congrFun h ⟨0, hn⟩
          simp at this
        rw [hbound _ hne]
        have : Finset.univ.filter (fun x => f x = true) = ∅ := Finset.card_eq_zero.mp h0
        rw [this]; simp [h0]
    · obtain ⟨k, hk⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
      let T := Finset.univ.filter (fun x => f x = true)
      have hT : T.card = k + 1 := by rw [← hk]
      let e := T.equivFin
      have e' : Fin (k + 1) ≃ T := (Fintype.equivFinOfCardEq (by simpa using hT)).symm
      let v : Fin (k + 1) → (Fin n → ZMod 2) := fun i => (e' i).1
      have hkn : k < n := by omega
      obtain ⟨γ, hγ0, hγ⟩ := exists_orth hkn (fun i : Fin k => v i.succ - v 0)
      have hall : ∀ x ∈ T, dot x γ = dot (v 0) γ := by
        intro x hx
        obtain ⟨j, hj⟩ := e'.surjective ⟨x, hx⟩
        have hjx : v j = x := by simp [v, hj]
        rw [← hjx]
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
        · rfl
        · have := hγ i
          have h2 : v i.succ = (v i.succ - v 0) + v 0 := by abel
          rw [h2, dot_add, this, zero_add]
      refine ⟨γ, hγ0, ?_⟩
      rw [hbound γ hγ0]
      have : ∑ x ∈ T, sign (dot x γ) = (s : ℤ) * sign (dot (v 0) γ) := by
        rw [Finset.sum_congr rfl (fun x hx => by rw [hall x hx])]
        simp [s, T]
      rw [this, show (-2 : ℤ) * (s * sign (dot (v 0) γ)) = -(2 * s) * sign (dot (v 0) γ) by ring,
        abs_mul, sign_abs, mul_one, abs_neg, abs_mul]
      simp
