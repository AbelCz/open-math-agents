import OMAStatements.S_arxiv_2112_08886

namespace Fab4AU
open OMA.S_arxiv_2112_08886

theorem cancel (a : ℝ) (b : EReal) : (a : EReal) - ((a : EReal) - b) = b := by
  induction b using EReal.rec with
  | bot => rw [EReal.coe_sub_bot, EReal.sub_top]
  | coe r =>
    rw [← EReal.coe_sub, ← EReal.coe_sub]
    congr 1
    ring
  | top => rw [EReal.sub_top, EReal.coe_sub_bot]

theorem cc_le {X Y : Type} (Φ : X → Y → ℝ) (f : X → EReal) (x : X) :
    rightConj Φ (leftConj Φ f) x ≤ f x := by
  refine iSup_le fun y => ?_
  have h : (Φ x y : EReal) - f x ≤ leftConj Φ f y :=
    le_iSup (fun x => (Φ x y : EReal) - f x) x
  calc (Φ x y : EReal) - leftConj Φ f y ≤ (Φ x y : EReal) - ((Φ x y : EReal) - f x) :=
        EReal.sub_le_sub le_rfl h
    _ = f x := cancel _ _

theorem cc_le' {X Y : Type} (Φ : X → Y → ℝ) (g : Y → EReal) (y : Y) :
    leftConj Φ (rightConj Φ g) y ≤ g y := by
  refine iSup_le fun x => ?_
  have h : (Φ x y : EReal) - g y ≤ rightConj Φ g x :=
    le_iSup (fun y => (Φ x y : EReal) - g y) y
  calc (Φ x y : EReal) - rightConj Φ g x ≤ (Φ x y : EReal) - ((Φ x y : EReal) - g y) :=
        EReal.sub_le_sub le_rfl h
    _ = g y := cancel _ _

theorem of_right {X Y : Type} (Φ : X → Y → ℝ) (g : Y → EReal) :
    rightConj Φ (leftConj Φ (rightConj Φ g)) = rightConj Φ g := by
  funext x
  refine le_antisymm (cc_le Φ _ x) (iSup_le fun y => ?_)
  exact le_trans (EReal.sub_le_sub le_rfl (cc_le' Φ g y))
    (le_iSup (fun y => (Φ x y : EReal) - leftConj Φ (rightConj Φ g) y) y)

theorem env_le {X Y : Type} (Φ : X → Y → ℝ) (S : Set (Y × ℝ)) (x : X) :
    envelope Φ S x ≤ rightConj Φ (leftConj Φ (envelope Φ S)) x := by
  refine iSup_le fun p => ?_
  obtain ⟨⟨y, r⟩, hS⟩ := p
  have h1 : leftConj Φ (envelope Φ S) y ≤ (r : EReal) := by
    refine iSup_le fun x' => ?_
    have h2 : ((Φ x' y - r : ℝ) : EReal) ≤ envelope Φ S x' :=
      le_iSup (fun p : S => ((Φ x' p.val.1 - p.val.2 : ℝ) : EReal)) ⟨(y, r), hS⟩
    calc (Φ x' y : EReal) - envelope Φ S x' ≤ (Φ x' y : EReal) - ((Φ x' y - r : ℝ) : EReal) :=
          EReal.sub_le_sub le_rfl h2
      _ = (r : EReal) := by
          rw [← EReal.coe_sub]
          congr 1
          ring
  calc ((Φ x y - r : ℝ) : EReal) = (Φ x y : EReal) - (r : EReal) := EReal.coe_sub _ _
    _ ≤ (Φ x y : EReal) - leftConj Φ (envelope Φ S) y := EReal.sub_le_sub le_rfl h1
    _ ≤ rightConj Φ (leftConj Φ (envelope Φ S)) x :=
        le_iSup (fun y => (Φ x y : EReal) - leftConj Φ (envelope Φ S) y) y

theorem is_env {X Y : Type} (Φ : X → Y → ℝ) (f : X → EReal) (x : X) :
    rightConj Φ (leftConj Φ f) x =
      envelope Φ {p : Y × ℝ | leftConj Φ f p.1 ≤ (p.2 : EReal)} x := by
  apply le_antisymm
  · refine iSup_le fun y => ?_
    generalize hc : leftConj Φ f y = c
    induction c using EReal.rec with
    | bot =>
      rw [EReal.coe_sub_bot, top_le_iff, EReal.eq_top_iff_forall_lt]
      intro M
      have mem : (y, Φ x y - M - 1) ∈ {p : Y × ℝ | leftConj Φ f p.1 ≤ (p.2 : EReal)} := by
        show leftConj Φ f y ≤ _
        rw [hc]
        exact bot_le
      have h2 : ((Φ x y - (Φ x y - M - 1) : ℝ) : EReal) ≤
          envelope Φ {p : Y × ℝ | leftConj Φ f p.1 ≤ (p.2 : EReal)} x :=
        le_iSup (fun p : {p : Y × ℝ | leftConj Φ f p.1 ≤ (p.2 : EReal)} =>
          ((Φ x p.val.1 - p.val.2 : ℝ) : EReal)) ⟨_, mem⟩
      refine lt_of_lt_of_le ?_ h2
      exact_mod_cast (by linarith : M < Φ x y - (Φ x y - M - 1))
    | coe r =>
      have mem : (y, r) ∈ {p : Y × ℝ | leftConj Φ f p.1 ≤ (p.2 : EReal)} := by
        show leftConj Φ f y ≤ _
        rw [hc]
      rw [← EReal.coe_sub]
      exact le_iSup (fun p : {p : Y × ℝ | leftConj Φ f p.1 ≤ (p.2 : EReal)} =>
          ((Φ x p.val.1 - p.val.2 : ℝ) : EReal)) ⟨_, mem⟩
    | top =>
      rw [EReal.sub_top]
      exact bot_le
  · refine iSup_le fun p => ?_
    obtain ⟨⟨y, r⟩, hmem⟩ := p
    have hmem' : leftConj Φ f y ≤ (r : EReal) := hmem
    calc ((Φ x y - r : ℝ) : EReal) = (Φ x y : EReal) - (r : EReal) := EReal.coe_sub _ _
      _ ≤ (Φ x y : EReal) - leftConj Φ f y := EReal.sub_le_sub le_rfl hmem'
      _ ≤ rightConj Φ (leftConj Φ f) x := le_iSup (fun y => (Φ x y : EReal) - leftConj Φ f y) y

end Fab4AU

open Fab4AU OMA.S_arxiv_2112_08886 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2112_08886.main := by
  intro X Y _ _ Φ f
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨S, rfl⟩
    funext x
    exact le_antisymm (cc_le Φ _ x) (env_le Φ S x)
  · intro h
    refine ⟨{p : Y × ℝ | leftConj Φ f p.1 ≤ (p.2 : EReal)}, ?_⟩
    funext x
    rw [← is_env Φ f x, h]
  · intro h
    exact ⟨leftConj Φ f, h.symm⟩
  · rintro ⟨g, rfl⟩
    exact of_right Φ g
