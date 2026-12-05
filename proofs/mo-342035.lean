import OMAStatements.S_mo_342035

import Mathlib

lemma gen342035 {G : Type*} [Group G] [Finite G] :
    ∃ S : Finset G, Subgroup.closure (S : Set G) = ⊤ ∧ 2 ^ S.card ≤ Nat.card G := by
  classical
  have key : ∀ m : ℕ, ∀ S : Finset G, Nat.card G - Nat.card (Subgroup.closure (S : Set G)) ≤ m →
      2 ^ S.card ≤ Nat.card (Subgroup.closure (S : Set G)) →
      ∃ S : Finset G, Subgroup.closure (S : Set G) = ⊤ ∧ 2 ^ S.card ≤ Nat.card G := by
    intro m
    induction m with
    | zero =>
      intro S hm hS
      have hle : Nat.card (Subgroup.closure (S : Set G)) ≤ Nat.card G := Nat.card_le_card_of_injective _ Subtype.val_injective
      refine ⟨S, ?_, hS.trans hle⟩
      apply Subgroup.eq_top_of_card_eq
      omega
    | succ m ih =>
      intro S hm hS
      by_cases htop : Subgroup.closure (S : Set G) = ⊤
      · refine ⟨S, htop, ?_⟩
        calc 2 ^ S.card ≤ Nat.card (Subgroup.closure (S : Set G)) := hS
          _ ≤ Nat.card G := Nat.card_le_card_of_injective _ Subtype.val_injective
      · obtain ⟨x, hx⟩ : ∃ x : G, x ∉ Subgroup.closure (S : Set G) := by
          by_contra hcon
          push_neg at hcon
          exact htop (eq_top_iff.2 fun x _ => hcon x)
        set K := Subgroup.closure (S : Set G) with hK
        have hxS : x ∉ S := fun h => hx (Subgroup.subset_closure h)
        have hnew : Subgroup.closure ((insert x S : Finset G) : Set G) = Subgroup.closure ({x} : Set G) ⊔ K := by
          rw [Finset.coe_insert, Set.insert_eq, Subgroup.closure_union]
        set K' := Subgroup.closure ((insert x S : Finset G) : Set G) with hK'
        have hKK' : K < K' := by
          refine lt_of_le_of_ne ?_ ?_
          · exact Subgroup.closure_mono (by simp)
          · intro h
            apply hx
            rw [h]
            exact Subgroup.subset_closure (by simp)
        have hdvd : Nat.card K ∣ Nat.card K' := Subgroup.card_dvd_of_le hKK'.le
        have hne : Nat.card K ≠ Nat.card K' := by
          intro h
          have := Subgroup.eq_of_le_of_card_ge hKK'.le h.ge
          exact hKK'.ne this
        obtain ⟨c, hc⟩ := hdvd
        have hpos : 0 < Nat.card K := Nat.card_pos
        have hpos' : 0 < Nat.card K' := Nat.card_pos
        have hc2 : 2 ≤ c := by
          rcases c with _ | _ | c
          · simp at hc; omega
          · simp at hc; exact absurd hc.symm hne
          · omega
        have h2 : 2 * Nat.card K ≤ Nat.card K' := by
          rw [hc]; nlinarith
        have hcard : (insert x S : Finset G).card = S.card + 1 := Finset.card_insert_of_notMem hxS
        have hK'le : Nat.card K' ≤ Nat.card G := Nat.card_le_card_of_injective _ Subtype.val_injective
        apply ih (insert x S)
        · rw [← hK']; omega
        · rw [hcard, pow_succ, ← hK']; omega
  exact key _ ∅ le_rfl (by simp)

lemma hom342035 {G H : Type*} [Group G] [Group H] (S : Finset G)
    (hS : Subgroup.closure (S : Set G) = ⊤) (f : G → H) (h1 : f 1 = 1)
    (h : ∀ x s, s ∈ S → f (x * s) = f x * f s) : ∀ x y, f (x * y) = f x * f y := by
  have hy : ∀ y ∈ Subgroup.closure (S : Set G), ∀ x, f (x * y) = f x * f y := by
    intro y hy
    induction hy using Subgroup.closure_induction with
    | mem s hs => exact fun x => h x s hs
    | one => intro x; simp [h1]
    | mul y z _ _ ihy ihz =>
      intro x
      rw [← mul_assoc, ihz (x * y), ihy x, mul_assoc, ← ihz y]
    | inv y _ ihy =>
      intro x
      have h3 := ihy (x * y⁻¹)
      rw [inv_mul_cancel_right] at h3
      have h4 := ihy y⁻¹
      rw [inv_mul_cancel, h1] at h4
      have h5 : f y⁻¹ = (f y)⁻¹ := eq_inv_of_mul_eq_one_left h4.symm
      rw [h5]
      exact eq_mul_inv_of_mul_eq h3.symm
  intro x y
  exact hy y (hS ▸ Subgroup.mem_top y) x

theorem OMA.solution : type_of% @OMA.S_mo_342035.main := by
  intro G _ _ H _ _
  obtain ⟨S, hS, hcard⟩ := gen342035 (G := G)
  refine ⟨S, ?_, fun f => ⟨fun hf => ⟨?_, fun x s _ => hf x s⟩, fun ⟨h1, h⟩ => hom342035 S hS f h1 h⟩⟩
  · exact Nat.le_log_of_pow_le (by norm_num) hcard
  · have := hf 1 1
    simpa using this
