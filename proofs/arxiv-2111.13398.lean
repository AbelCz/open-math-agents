import OMAStatements.S_arxiv_2111_13398

namespace OMA.Fab

open OMA.S_arxiv_2111_13398

noncomputable def phi (b : ℤ) : (AddMonoidHom.mulLeft b).ker →+ ZMod 2 :=
  (Int.castAddHom (ZMod 2)).comp (AddMonoidHom.mulLeft b).ker.subtype

lemma lemA (a b : ℤ) (ha : a = 2) (hb : b = 0) : periodicHomologyIs a b 2 := by
  subst ha hb
  have hsurj : Function.Surjective (phi 0) := by
    intro z
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective z
    exact ⟨⟨k, by simp [AddMonoidHom.mem_ker]⟩, rfl⟩
  have hN : (AddMonoidHom.mulLeft (2 : ℤ)).range.comap
      (AddMonoidHom.mulLeft (0 : ℤ)).ker.subtype = (phi 0).ker := by
    ext x
    rw [AddSubgroup.mem_comap, AddMonoidHom.mem_range, AddMonoidHom.mem_ker]
    show (∃ y : ℤ, 2 * y = x.val) ↔ ((x.val : ℤ) : ZMod 2) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨y, hy⟩; exact ⟨y, by rw [← hy]; rfl⟩
    · rintro ⟨y, hy⟩; exact ⟨y, by rw [hy]; rfl⟩
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hN).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (phi 0) hsurj)⟩

lemma lemB (a b : ℤ) (ha : a = 0) (hb : b = 2) : periodicHomologyIs a b 1 := by
  subst ha hb
  have hK : Subsingleton (AddMonoidHom.mulLeft (2 : ℤ)).ker := by
    refine ⟨fun x y => Subtype.ext ?_⟩
    have hx : (2 : ℤ) * x.val = 0 := x.property
    have hy : (2 : ℤ) * y.val = 0 := y.property
    omega
  have hS : Subsingleton (periodicHomology 0 2) := by
    refine ⟨fun x y => ?_⟩
    induction x using QuotientAddGroup.induction_on with
    | H x =>
      induction y using QuotientAddGroup.induction_on with
      | H y => rw [Subsingleton.elim x y]
  have hZ : Subsingleton (ZMod 1) := inferInstanceAs (Subsingleton (Fin 1))
  exact ⟨{ toFun := fun _ => 0
           invFun := fun _ => 0
           left_inv := fun x => Subsingleton.elim _ _
           right_inv := fun x => Subsingleton.elim _ _
           map_add' := fun x y => Subsingleton.elim _ _ }⟩

end OMA.Fab

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_13398.main := by
  intro n
  have h0 : Even (0 : ℤ) := ⟨0, rfl⟩
  have h1 : ¬ Even (-1 : ℤ) := by decide
  by_cases h : Even n
  · constructor
    · simp only [OMA.S_arxiv_2111_13398.tateRealPlaceIs, OMA.S_arxiv_2111_13398.conjugationSign,
        h, h0, if_true]
      exact OMA.Fab.lemA _ _ (by norm_num) (by norm_num)
    · simp only [OMA.S_arxiv_2111_13398.tateRealPlaceIs, OMA.S_arxiv_2111_13398.conjugationSign,
        h, h1, if_true, if_false]
      exact OMA.Fab.lemB _ _ (by norm_num) (by norm_num)
  · constructor
    · simp only [OMA.S_arxiv_2111_13398.tateRealPlaceIs, OMA.S_arxiv_2111_13398.conjugationSign,
        h, h0, if_true, if_false]
      exact OMA.Fab.lemB _ _ (by norm_num) (by norm_num)
    · simp only [OMA.S_arxiv_2111_13398.tateRealPlaceIs, OMA.S_arxiv_2111_13398.conjugationSign,
        h, h1, if_false]
      exact OMA.Fab.lemA _ _ (by norm_num) (by norm_num)
