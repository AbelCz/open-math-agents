import OMAStatements.S_mo_71789
open CategoryTheory Limits Filter

noncomputable def instY : AddCommGroup (ZMod 2) := Equiv.addCommGroup (Equiv.swap (0 : ZMod 2) 1)

def XX : AddCommGrpCat.{0} := AddCommGrpCat.of (ZMod 2)
noncomputable def YY : AddCommGrpCat.{0} := @AddCommGrpCat.of (ZMod 2) instY

open Classical in
noncomputable def Ψ (H : AddCommGrpCat.{0}) : ZMod 2 :=
  if h : H.carrier = ZMod 2 then cast h (0 : H.carrier) else 0

lemma ne_XY : XX ≠ YY := by
  intro h
  have := congrArg Ψ h
  have h1 : Ψ XX = 0 := by
    unfold Ψ
    have hc : XX.carrier = ZMod 2 := rfl
    rw [dif_pos hc]
    rfl
  have h2 : Ψ YY = 1 := by
    unfold Ψ
    have hc : YY.carrier = ZMod 2 := rfl
    rw [dif_pos hc]
    show (instY.toZero.zero : ZMod 2) = 1
    rfl
  rw [h1, h2] at this
  exact absurd this (by decide)

noncomputable def eq : YY ≃+ XX :=
  { Equiv.swap (0 : ZMod 2) 1 with
    map_add' := fun x y => by
      show (Equiv.swap (0 : ZMod 2) 1) ((Equiv.swap (0 : ZMod 2) 1).symm
        ((Equiv.swap (0 : ZMod 2) 1) x + (Equiv.swap (0 : ZMod 2) 1) y)) = _
      simp
      rfl }

noncomputable def isoAB : XX ≅ YY :=
  AddEquiv.toAddCommGrpIso eq.symm

noncomputable abbrev FF : ℕ ⥤ AddCommGrpCat.{0} := (Functor.const ℕ).obj XX

noncomputable abbrev cc : Cocone FF where
  pt := YY
  ι := { app := fun _ => isoAB.hom, naturality := by intros; simp [FF] }

noncomputable def hcc : IsColimit cc where
  desc s := isoAB.inv ≫ s.ι.app 0
  fac s j := by
    have h := s.w (homOfLE (Nat.zero_le j))
    simp only [FF, Functor.const_obj_map] at h
    have h' : s.ι.app j = s.ι.app 0 := by simpa using h
    show isoAB.hom ≫ isoAB.inv ≫ s.ι.app 0 = s.ι.app j
    rw [Iso.hom_inv_id_assoc, h']
  uniq s m hm := by
    have h0 : isoAB.hom ≫ m = s.ι.app 0 := hm 0
    rw [← h0]
    simp

theorem OMA.solution : type_of% @OMA.S_mo_71789.main := by
  intro T hT h
  have h1 := h FF cc hcc
  letI := T
  exact ne_XY (by simpa [FF, cc] using h1)
