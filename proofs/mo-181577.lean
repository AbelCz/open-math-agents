import OMAStatements.S_mo_181577

-- Problem: On a problem of sphere-packing for Reed-Solomon codes
-- Upstream: formal-conjectures statements/mo-181577.lean:0 (declaration OMA.S_mo_181577.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Finset OMA.S_mo_181577

lemma son_fiber {F : Type} [Field F] [Fintype F] [DecidableEq F] (n : ℕ) (s : Finset (Fin n)) :
    (univ.filter (fun x : Fin n → F => univ.filter (fun j => x j ≠ 0) = s)).card
      = (Fintype.card F - 1) ^ s.card := by
  have h1 : (univ.filter (fun x : Fin n → F => univ.filter (fun j => x j ≠ 0) = s)) =
      Fintype.piFinset (fun j => if j ∈ s then (univ.filter (fun a : F => a ≠ 0)) else {0}) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h j
      rw [← h]
      by_cases hj : x j = 0 <;> simp [hj]
    · intro h
      ext j
      have := h j
      by_cases hj : j ∈ s <;> simp [hj] at this ⊢ <;> simp [this]
  rw [h1, Fintype.card_piFinset]
  have : ∀ j : Fin n, (if j ∈ s then (univ.filter (fun a : F => a ≠ 0)) else {0}).card
      = if j ∈ s then Fintype.card F - 1 else 1 := by
    intro j
    by_cases hj : j ∈ s
    · simp [hj, Finset.filter_ne' , Finset.card_erase_of_mem]
    · simp [hj]
  simp only [this]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  simp
  
lemma son_card_norm {F : Type} [Field F] [Fintype F] [DecidableEq F] (n i : ℕ) :
    (univ.filter (fun x : Fin n → F => hammingNorm x = i)).card
      = n.choose i * (Fintype.card F - 1) ^ i := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x : Fin n → F => univ.filter (fun j => x j ≠ 0))
    (t := powersetCard i (univ : Finset (Fin n)))]
  · rw [Finset.sum_congr rfl (g := fun _ => (Fintype.card F - 1) ^ i)]
    · simp
    · intro s hs
      rw [mem_powersetCard] at hs
      rw [Finset.filter_filter]
      have : ∀ x : Fin n → F, (hammingNorm x = i ∧ univ.filter (fun j => x j ≠ 0) = s) ↔ univ.filter (fun j => x j ≠ 0) = s := by
        intro x
        constructor
        · exact fun h => h.2
        · intro h; refine ⟨?_, h⟩
          rw [hammingNorm, ← hs.2, ← h]
      simp only [this]
      rw [son_fiber, hs.2]
  · intro x hx
    rw [Finset.mem_coe, mem_powersetCard]
    refine ⟨subset_univ _, ?_⟩
    simpa [hammingNorm] using (Finset.mem_coe.mp hx)

lemma son_shell {F : Type} [Field F] [Fintype F] [DecidableEq F] (n i : ℕ) (c : Fin n → F) :
    (univ.filter (fun r : Fin n → F => hammingDist c r = i)).card
      = n.choose i * (Fintype.card F - 1) ^ i := by
  rw [← son_card_norm (F := F) n i]
  refine Finset.card_bij (fun r _ => -c + r) ?_ ?_ ?_
  · intro r hr
    simp only [mem_filter, mem_univ, true_and] at hr ⊢
    rw [hammingDist_eq_hammingNorm] at hr; exact hr
  · intro a _ b _ h
    simpa using h
  · intro x hx
    refine ⟨c + x, ?_, by simp⟩
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    rw [hammingDist_eq_hammingNorm, neg_add_cancel_left]; exact hx

lemma son_ball {F : Type} [Field F] [Fintype F] [DecidableEq F] (n e : ℕ) (c : Fin n → F) :
    (univ.filter (fun r : Fin n → F => hammingDist c r ≤ e)).card
      = ∑ i ∈ range (e + 1), n.choose i * (Fintype.card F - 1) ^ i := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun r : Fin n → F => hammingDist c r)
    (t := range (e + 1))]
  · refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Finset.filter_filter, ← son_shell n i c]
    congr 1
    ext r
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h; refine ⟨?_, h⟩
      rw [h]; simpa [Nat.lt_succ_iff] using hi
  · intro r hr
    have hr := Finset.mem_coe.mp hr
    simp only [mem_filter, mem_univ, true_and] at hr
    simpa [Nat.lt_succ_iff] using hr

lemma son_RS_card {F : Type} [Field F] [Fintype F] (n k : ℕ) (α : Fin n → F)
    (hα : Function.Injective α) (hk : k + 1 ≤ n) :
    (RS n k α).ncard = Fintype.card F ^ (k + 1) := by
  let ev : Polynomial.degreeLT F (k + 1) → (Fin n → F) := fun p i => (p : Polynomial F).eval (α i)
  have hrange : RS n k α = Set.range ev := by
    ext c
    constructor
    · rintro ⟨p, hp, hc⟩
      refine ⟨⟨p, Polynomial.mem_degreeLT.mpr hp⟩, ?_⟩
      funext i; exact (hc i).symm
    · rintro ⟨p, rfl⟩
      exact ⟨p, Polynomial.mem_degreeLT.mp p.2, fun i => rfl⟩
  have hinj : Function.Injective ev := by
    intro p q h
    apply Subtype.ext
    refine Polynomial.eq_of_degrees_lt_of_eval_index_eq (v := α) (s := (Finset.univ : Finset (Fin n)))
      (hα.injOn) ?_ ?_ ?_
    · rw [Finset.card_univ, Fintype.card_fin]
      exact lt_of_lt_of_le (by exact_mod_cast Polynomial.mem_degreeLT.mp p.2) (by exact_mod_cast hk)
    · rw [Finset.card_univ, Fintype.card_fin]
      exact lt_of_lt_of_le (by exact_mod_cast Polynomial.mem_degreeLT.mp q.2) (by exact_mod_cast hk)
    · intro i _
      exact congrFun h i
  rw [hrange, ← Nat.card_coe_set_eq, Nat.card_range_of_injective hinj,
    Nat.card_congr (Polynomial.degreeLTEquiv F (k + 1)).toEquiv]
  simp

theorem son_main : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (n k e : ℕ) (α : Fin n → F),
    Function.Injective α → k + 1 ≤ n →
    (∑ r : Fin n → F, (Set.ncard {c : Fin n → F | c ∈ RS n k α ∧ hammingDist c r ≤ e} : ℚ))
        / (Fintype.card F : ℚ) ^ n
      = (Fintype.card F : ℚ) ^ (k + 1)
          * (∑ i ∈ Finset.range (e + 1), (n.choose i : ℚ) * ((Fintype.card F : ℚ) - 1) ^ i)
          / (Fintype.card F : ℚ) ^ n
    ∧
    (∑ r : Fin n → F, (Set.ncard {c : Fin n → F | c ∈ RS n k α ∧ hammingDist c r = e} : ℚ))
        / (Fintype.card F : ℚ) ^ n
      = (Fintype.card F : ℚ) ^ (k + 1) * ((n.choose e : ℚ) * ((Fintype.card F : ℚ) - 1) ^ e)
          / (Fintype.card F : ℚ) ^ n := by
  intro F _ _ _ n k e α hα hk
  classical
  have hq : (1 : ℕ) ≤ Fintype.card F := Fintype.card_pos
  have hT : (RS n k α).toFinset.card = Fintype.card F ^ (k + 1) := by
    rw [← Set.ncard_eq_toFinset_card' , son_RS_card n k α hα hk]
  have key : ∀ (P : (Fin n → F) → (Fin n → F) → Prop) [DecidableRel P] (m : ℕ),
      (∀ c, (univ.filter (fun r => P c r)).card = m) →
      ∑ r : Fin n → F, (Set.ncard {c : Fin n → F | c ∈ RS n k α ∧ P c r} : ℚ)
        = (Fintype.card F ^ (k + 1) * m : ℕ) := by
    intro P _ m hm
    have h1 : ∀ r, (Set.ncard {c : Fin n → F | c ∈ RS n k α ∧ P c r}) =
        ((RS n k α).toFinset.filter (fun c => P c r)).card := by
      intro r
      rw [← Set.ncard_coe_finset]
      congr 1
      ext c; simp
    simp only [h1]
    have h2 : ∑ r : Fin n → F, (((RS n k α).toFinset.filter (fun c => P c r)).card)
        = (RS n k α).toFinset.card * m := by
      calc ∑ r : Fin n → F, (((RS n k α).toFinset.filter (fun c => P c r)).card)
          = ∑ r : Fin n → F, ∑ c ∈ (RS n k α).toFinset, if P c r then 1 else 0 := by
            refine Finset.sum_congr rfl (fun r _ => ?_)
            rw [Finset.card_filter]
        _ = ∑ c ∈ (RS n k α).toFinset, ∑ r : Fin n → F, if P c r then 1 else 0 := Finset.sum_comm
        _ = ∑ c ∈ (RS n k α).toFinset, m := by
            refine Finset.sum_congr rfl (fun c _ => ?_)
            rw [← hm c, Finset.card_filter]
        _ = _ := by simp
    rw [← Nat.cast_sum, h2, hT]
  have hc : ∀ i : ℕ, ((n.choose i * (Fintype.card F - 1) ^ i : ℕ) : ℚ)
      = (n.choose i : ℚ) * ((Fintype.card F : ℚ) - 1) ^ i := by
    intro i
    push_cast [Nat.cast_sub hq]
    ring
  refine ⟨?_, ?_⟩
  · rw [key (fun c r => hammingDist c r ≤ e) _ (fun c => son_ball n e c)]
    push_cast [Nat.cast_sub hq]
    ring
  · rw [key (fun c r => hammingDist c r = e) _ (fun c => son_shell n e c)]
    push_cast [Nat.cast_sub hq]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_181577.main := son_main
