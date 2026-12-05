import OMAStatements.S_mo_265125
import Mathlib

namespace Son265

open Finset

variable (n r : ℕ)

/-- jump set -/
noncomputable def J (T : Finset ℕ) : Finset (ZMod (n + 1)) :=
  T.image (fun j : ℕ => (j : ZMod (n + 1))) ∪ T.image (fun j : ℕ => -(j : ZMod (n + 1))) ∪
    (if r % 2 = 1 then {(((n + 1) / 2 : ℕ) : ZMod (n + 1))} else ∅)

theorem cast_inj {a b : ℕ} (ha : a < n + 1) (hb : b < n + 1)
    (h : (a : ZMod (n + 1)) = b) : a = b := by
  have := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at this

theorem cast_ne_neg {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (ha' : a ≤ n / 2) (hb' : b ≤ n / 2)
    (h : (a : ZMod (n + 1)) = -(b : ZMod (n + 1))) : False := by
  have h1 : ((a + b : ℕ) : ZMod (n + 1)) = ((0 : ℕ) : ZMod (n + 1)) := by
    push_cast; rw [h]; ring
  have := cast_inj n (by omega) (by omega) h1
  omega

theorem cast_ne_anti {a : ℕ} (ha : 1 ≤ a) (ha' : a ≤ n / 2) (hev : (n + 1) % 2 = 0)
    (h : (a : ZMod (n + 1)) = (((n + 1) / 2 : ℕ) : ZMod (n + 1))) : False := by
  have := cast_inj n (by omega) (by omega) h
  omega


theorem even_of_odd (hpar : ¬ (r % 2 = 1 ∧ n % 2 = 0)) (hr : r % 2 = 1) : (n + 1) % 2 = 0 := by
  omega

theorem J_neg (T : Finset ℕ) (hpar : ¬ (r % 2 = 1 ∧ n % 2 = 0)) {x : ZMod (n + 1)}
    (hx : x ∈ J n r T) : -x ∈ J n r T := by
  unfold J at hx ⊢
  simp only [Finset.mem_union, Finset.mem_image] at hx ⊢
  rcases hx with (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | hx
  · exact Or.inl (Or.inr ⟨j, hj, rfl⟩)
  · exact Or.inl (Or.inl ⟨j, hj, by simp⟩)
  · right
    split_ifs at hx ⊢ with hr
    · simp only [Finset.mem_singleton] at hx ⊢
      subst hx
      have hev := even_of_odd n r hpar hr
      have h2 : (((n + 1) / 2 : ℕ) : ZMod (n + 1)) + (((n + 1) / 2 : ℕ) : ZMod (n + 1)) = 0 := by
        have : (n + 1) / 2 + (n + 1) / 2 = n + 1 := by omega
        rw [← Nat.cast_add, this]; simp
      exact neg_eq_of_add_eq_zero_left h2
    · simp at hx

theorem zero_notMem_J (T : Finset ℕ) (hT : T ⊆ Finset.Icc 1 (n / 2))
    (hpar : ¬ (r % 2 = 1 ∧ n % 2 = 0)) :
    (0 : ZMod (n + 1)) ∉ J n r T := by
  unfold J
  simp only [Finset.mem_union, Finset.mem_image, not_or]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨j, hj, h⟩
    have hj' := Finset.mem_Icc.1 (hT hj)
    have := cast_inj n (by omega) (by omega) (h.trans (Nat.cast_zero (R := ZMod (n + 1))).symm)
    omega
  · rintro ⟨j, hj, h⟩
    have hj' := Finset.mem_Icc.1 (hT hj)
    have h' : (j : ZMod (n + 1)) = ((0 : ℕ) : ZMod (n + 1)) := by
      rw [Nat.cast_zero]; exact neg_eq_zero.1 h
    have := cast_inj n (by omega) (by omega) h'
    omega
  · split_ifs with hr
    · simp only [Finset.mem_singleton]
      intro h
      have hev := even_of_odd n r hpar hr
      have h' : ((((n + 1) / 2 : ℕ)) : ZMod (n + 1)) = ((0 : ℕ) : ZMod (n + 1)) := by
        rw [Nat.cast_zero]; exact h.symm
      have := cast_inj n (by omega) (by omega) h'
      omega
    · simp


theorem card_J (T : Finset ℕ) (hT : T ⊆ Finset.Icc 1 (n / 2)) (hc : T.card = r / 2)
    (hpar : ¬ (r % 2 = 1 ∧ n % 2 = 0)) : (J n r T).card = r := by
  unfold J
  have hinj1 : Set.InjOn (fun j : ℕ => (j : ZMod (n + 1))) (T : Set ℕ) := by
    intro a ha b hb h
    have ha' := Finset.mem_Icc.1 (hT ha)
    have hb' := Finset.mem_Icc.1 (hT hb)
    exact cast_inj n (by omega) (by omega) h
  have hinj2 : Set.InjOn (fun j : ℕ => -(j : ZMod (n + 1))) (T : Set ℕ) := by
    intro a ha b hb h
    exact hinj1 ha hb (neg_injective h)
  have hd1 : Disjoint (T.image (fun j : ℕ => (j : ZMod (n + 1))))
      (T.image (fun j : ℕ => -(j : ZMod (n + 1)))) := by
    rw [Finset.disjoint_left]
    rintro x hx hx'
    simp only [Finset.mem_image] at hx hx'
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, hb2⟩ := hx'
    have ha' := Finset.mem_Icc.1 (hT ha)
    have hb' := Finset.mem_Icc.1 (hT hb)
    exact cast_ne_neg n ha'.1 hb'.1 ha'.2 hb'.2 hb2.symm
  rw [Finset.card_union_of_disjoint]
  · rw [Finset.card_union_of_disjoint hd1, Finset.card_image_of_injOn hinj1,
      Finset.card_image_of_injOn hinj2, hc]
    split_ifs with hr
    · simp; omega
    · simp; omega
  · split_ifs with hr
    · rw [Finset.disjoint_right]
      intro x hx
      simp only [Finset.mem_singleton] at hx
      subst hx
      have hev := even_of_odd n r hpar hr
      simp only [Finset.mem_union, Finset.mem_image, not_or]
      refine ⟨?_, ?_⟩
      · rintro ⟨a, ha, h⟩
        have ha' := Finset.mem_Icc.1 (hT ha)
        exact cast_ne_anti n ha'.1 ha'.2 hev h
      · rintro ⟨a, ha, h⟩
        have ha' := Finset.mem_Icc.1 (hT ha)
        have h2 : (a : ZMod (n + 1)) = -(((n + 1) / 2 : ℕ) : ZMod (n + 1)) := by
          rw [← h]; simp
        have h3 : (((n + 1) / 2 : ℕ) : ZMod (n + 1)) =
            -(((n + 1) / 2 : ℕ) : ZMod (n + 1)) := by
          have : (n + 1) / 2 + (n + 1) / 2 = n + 1 := by omega
          have h4 : (((n + 1) / 2 : ℕ) : ZMod (n + 1)) + (((n + 1) / 2 : ℕ) : ZMod (n + 1)) = 0 := by
            rw [← Nat.cast_add, this]; simp
          exact (neg_eq_of_add_eq_zero_left h4).symm
        exact cast_ne_anti n ha'.1 ha'.2 hev (h2.trans h3.symm)
    · simp


noncomputable def G (T : Finset ℕ) : SimpleGraph (ZMod (n + 1)) :=
  SimpleGraph.fromRel (fun a b => b - a ∈ J n r T)

theorem adj_iff (T : Finset ℕ) (hT : T ⊆ Finset.Icc 1 (n / 2))
    (hpar : ¬ (r % 2 = 1 ∧ n % 2 = 0)) (a b : ZMod (n + 1)) :
    (G n r T).Adj a b ↔ b - a ∈ J n r T := by
  unfold G
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, h | h⟩
    · exact h
    · have := J_neg n r T hpar h
      simpa using this
  · intro h
    refine ⟨?_, Or.inl h⟩
    rintro rfl
    exact zero_notMem_J n r T hT hpar (by simpa using h)

theorem deg (T : Finset ℕ) (hT : T ⊆ Finset.Icc 1 (n / 2)) (hc : T.card = r / 2)
    (hpar : ¬ (r % 2 = 1 ∧ n % 2 = 0)) (v : ZMod (n + 1)) :
    ((G n r T).neighborSet v).ncard = r := by
  have : (G n r T).neighborSet v = (fun x => x + v) '' (↑(J n r T) : Set (ZMod (n + 1))) := by
    ext w
    simp only [SimpleGraph.mem_neighborSet, adj_iff n r T hT hpar, Set.mem_image,
      Finset.mem_coe]
    constructor
    · intro h; exact ⟨w - v, h, by ring⟩
    · rintro ⟨x, hx, rfl⟩; simpa using hx
  rw [this, Set.ncard_image_of_injective _ (add_left_injective v), Set.ncard_coe_finset,
    card_J n r T hT hc hpar]

end Son265

theorem OMA.solution : type_of% @OMA.S_mo_265125.main := by
  intro n r
  split_ifs with hpar
  · exact Nat.zero_le _
  · have hpar' : ¬ (r % 2 = 1 ∧ n % 2 = 0) := hpar
    classical
    let F : (Finset.powersetCard (r / 2) (Finset.Icc 1 (n / 2))) → OMA.S_mo_265125.RegularGraphs n r :=
      fun T => ⟨Son265.G n r T.1, fun v => Son265.deg n r T.1
        (Finset.mem_powersetCard.1 T.2).1 (Finset.mem_powersetCard.1 T.2).2 hpar' v⟩
    have hinj : Function.Injective F := by
      have key : ∀ T T' : Finset.powersetCard (r / 2) (Finset.Icc 1 (n / 2)),
          F T = F T' → T.1 ⊆ T'.1 := by
        intro T T' hTT j hj
        have hT := (Finset.mem_powersetCard.1 T.2).1
        have hT' := (Finset.mem_powersetCard.1 T'.2).1
        have hG : Son265.G n r T.1 = Son265.G n r T'.1 := congrArg Subtype.val hTT
        have hj' := Finset.mem_Icc.1 (hT hj)
        have h1 : ((j : ℕ) : ZMod (n + 1)) ∈ Son265.J n r T.1 := by
          unfold Son265.J
          simp only [Finset.mem_union, Finset.mem_image]
          exact Or.inl (Or.inl ⟨j, hj, rfl⟩)
        have h2 : ((j : ℕ) : ZMod (n + 1)) ∈ Son265.J n r T'.1 := by
          have := (Son265.adj_iff n r T'.1 hT' hpar' 0 j).1
            (by rw [← hG, Son265.adj_iff n r T.1 hT hpar']; simpa using h1)
          simpa using this
        unfold Son265.J at h2
        simp only [Finset.mem_union, Finset.mem_image] at h2
        rcases h2 with (⟨b, hb, hbj⟩ | ⟨b, hb, hbj⟩) | h3
        · have hb' := Finset.mem_Icc.1 (hT' hb)
          have := Son265.cast_inj n (by omega) (by omega) hbj
          rw [← this]; exact hb
        · have hb' := Finset.mem_Icc.1 (hT' hb)
          exact (Son265.cast_ne_neg n hj'.1 hb'.1 hj'.2 hb'.2 hbj.symm).elim
        · split_ifs at h3 with hr
          · simp only [Finset.mem_singleton] at h3
            exact (Son265.cast_ne_anti n hj'.1 hj'.2 (Son265.even_of_odd n r hpar' hr) h3).elim
          · simp at h3
      intro T T' h
      exact Subtype.ext (Finset.Subset.antisymm (key T T' h) (key T' T h.symm))
    have hfin : Finite (OMA.S_mo_265125.RegularGraphs n r) := by
      unfold OMA.S_mo_265125.RegularGraphs
      infer_instance
    calc (n / 2).choose (r / 2)
        = Nat.card (Finset.powersetCard (r / 2) (Finset.Icc 1 (n / 2))) := by
          rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard, Nat.card_Icc]
          simp
      _ ≤ Nat.card (OMA.S_mo_265125.RegularGraphs n r) := Nat.card_le_card_of_injective F hinj
