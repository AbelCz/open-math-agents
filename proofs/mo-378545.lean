import OMAStatements.S_mo_378545
import Mathlib

-- Problem: Chromatic numbers of geometric duals to a fixed graph
-- Upstream: formal-conjectures statements/mo-378545.lean:0 (declaration OMA.S_mo_378545.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Inclusion-exclusion over edge subsets (colourings constant along the chosen edges are
-- functions on the quotient), duals share all component counts, and two explicit rotations
-- of the four-loop bouquet on the torus.

open OMA.S_mo_378545

lemma OMA.fab_count {w e : ℕ} (H : Graph w e) (k : ℕ) (s : Finset (Fin e)) :
    (Finset.univ.filter fun c : Fin w → Fin k =>
      ∀ i ∈ s, c (H.left i) = c (H.right i)).card = k ^ components H s := by
  classical
  let eqv : {c : Fin w → Fin k // ∀ i ∈ s, c (H.left i) = c (H.right i)} ≃
      (Quot (joined H s) → Fin k) :=
    { toFun := fun c => Quot.lift c.1 (by
        rintro a b ⟨i, hi, ha, hb⟩
        rw [← ha, ← hb]; exact c.2 i hi)
      invFun := fun g => ⟨fun a => g (Quot.mk _ a), fun i hi =>
        congrArg g (Quot.sound ⟨i, hi, rfl, rfl⟩)⟩
      left_inv := fun c => Subtype.ext rfl
      right_inv := fun g => by
        funext q
        induction q using Quot.inductionOn
        rfl }
  have h1 := Nat.card_congr eqv
  rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_subtype] at h1
  rw [h1]; rfl

lemma OMA.fab_ie {w e : ℕ} (H : Graph w e) (k : ℕ) :
    (properCount H k : ℤ) =
      ∑ s : Finset (Fin e), (-1 : ℤ)^s.card * (k : ℤ)^(components H s) := by
  classical
  have h1 : ∀ c : Fin w → Fin k,
      (if (∀ i, c (H.left i) ≠ c (H.right i)) then (1:ℤ) else 0)
      = ∑ s : Finset (Fin e), (-1:ℤ)^s.card *
          (if ∀ i ∈ s, c (H.left i) = c (H.right i) then 1 else 0) := by
    intro c
    have e1 : ∀ i, (-(if c (H.left i) = c (H.right i) then (1:ℤ) else 0) + 1)
        = if c (H.left i) ≠ c (H.right i) then 1 else 0 := by
      intro i; split_ifs <;> simp_all
    have e2 : (if (∀ i, c (H.left i) ≠ c (H.right i)) then (1:ℤ) else 0)
        = ∏ i : Fin e, (-(if c (H.left i) = c (H.right i) then (1:ℤ) else 0) + 1) := by
      simp only [e1]; rw [Fintype.prod_boole]; split_ifs <;> rfl
    rw [e2, Fintype.prod_add]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.prod_const_one, mul_one, Finset.prod_neg, Finset.prod_boole]
    congr 1; split_ifs <;> rfl
  have h2 : (properCount H k : ℤ)
      = ∑ c : Fin w → Fin k, (if (∀ i, c (H.left i) ≠ c (H.right i)) then (1:ℤ) else 0) := by
    unfold properCount
    rw [Finset.card_filter]; push_cast
    refine Finset.sum_congr rfl fun c _ => ?_
    congr
  rw [h2]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  have h3 := OMA.fab_count H k s
  rw [Finset.card_filter] at h3
  have h4 := congrArg (Nat.cast : ℕ → ℤ) h3
  push_cast at h4
  rw [← h4]

lemma OMA.fab_torus1 : torusMap ![1,2,4,5,6,7,3,0] ![0,1,0,2,2,0,0,2] := by
  unfold OMA.S_mo_378545.torusMap
  decide

lemma OMA.fab_torus2 : torusMap ![2,6,4,5,1,7,3,0] ![0,1,1,2,2,1,0,2] := by
  unfold OMA.S_mo_378545.torusMap
  decide

theorem OMA.solution : type_of% @OMA.S_mo_378545.main := by
  refine ⟨?_, fun w e H k => OMA.fab_ie H k, ?_⟩
  · intro v w u e G H J hH hJ k
    have hwu : (w:ℤ) = u := by
      have h1 := hH.2 Finset.univ
      have h2 := hJ.2 Finset.univ
      unfold rank at h1 h2
      rw [hH.1] at h1; rw [hJ.1] at h2
      linarith
    have hcomp : ∀ s, components H s = components J s := by
      intro s
      have h1 := hH.2 s
      have h2 := hJ.2 s
      unfold rank at h1 h2
      have : (components H s : ℤ) = components J s := by linarith
      exact_mod_cast this
    have : (properCount H k : ℤ) = properCount J k := by
      rw [OMA.fab_ie, OMA.fab_ie]
      exact Finset.sum_congr rfl fun s _ => by rw [hcomp s]
    exact_mod_cast this
  · refine ⟨![1,2,4,5,6,7,3,0], ![2,6,4,5,1,7,3,0], ![0,1,0,2,2,0,0,2], ![0,1,1,2,2,1,0,2],
      OMA.fab_torus1, OMA.fab_torus2, ?_, ?_, ?_, ?_⟩
    · unfold properCount; decide
    · unfold properCount; decide
    · unfold properCount; decide
    · unfold properCount; decide
