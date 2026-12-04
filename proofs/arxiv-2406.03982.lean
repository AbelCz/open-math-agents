import OMAStatements.S_arxiv_2406_03982

namespace OMA.Fab

open OMA.S_arxiv_2406_03982 ContinuousLinearMap
open scoped NNReal

lemma mem_pb {Y Z W : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (Q : Y →L[ℝ] Z) (T : W →L[ℝ] Z) (z : Y × W) :
    z ∈ pullback Q T ↔ Q z.1 = T z.2 := by
  show (Q.comp (fst ℝ Y W) - T.comp (snd ℝ Y W)) z = 0 ↔ _
  simp [sub_eq_zero]

end OMA.Fab

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_03982.main := by
  intro X Y Z W _ _ _ _ _ _ _ _ _ _ _ _ d Q T hd hQ hex
  have hker : ∀ x, Q (d x) = 0 := fun x => by
    have h : d x ∈ d.range := ⟨x, rfl⟩
    rw [← hex] at h
    exact h
  have hrange : ∀ y, Q y = 0 → ∃ x, d x = y := fun y hy => by
    have h : y ∈ Q.ker := hy
    rw [hex] at h
    exact h
  refine ⟨?_, ?_⟩
  · exact completeSpace_coe_iff_isComplete.mpr
      (ContinuousLinearMap.isClosed_ker (Q.comp (ContinuousLinearMap.fst ℝ Y W) -
        T.comp (ContinuousLinearMap.snd ℝ Y W))).isComplete
  · refine ⟨(d.prod (0 : X →L[ℝ] W)).codRestrict (OMA.S_arxiv_2406_03982.pullback Q T)
        (fun x => (OMA.Fab.mem_pb Q T _).mpr (by simp [hker x])),
      (ContinuousLinearMap.snd ℝ Y W).comp (OMA.S_arxiv_2406_03982.pullback Q T).subtypeL, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b h
      have h1 := congrArg (fun z : OMA.S_arxiv_2406_03982.pullback Q T => z.val.1) h
      exact hd h1
    · intro w
      obtain ⟨y, hy⟩ := hQ (T w)
      exact ⟨⟨(y, w), (OMA.Fab.mem_pb Q T _).mpr hy⟩, rfl⟩
    · ext z
      constructor
      · intro hz
        have hz2 : z.val.2 = 0 := hz
        have hz1 : Q z.val.1 = 0 := by
          rw [(OMA.Fab.mem_pb Q T _).mp z.property, hz2, map_zero]
        obtain ⟨x, hx⟩ := hrange _ hz1
        refine ⟨x, Subtype.ext (Prod.ext hx hz2.symm)⟩
      · rintro ⟨x, rfl⟩
        rfl
    · intro x; rfl
    · intro z
      exact ⟨rfl, (OMA.Fab.mem_pb Q T _).mp z.property⟩
    · rintro ⟨K, f, hf, hfQ⟩
      have hl : LipschitzWith (max (K * ‖T‖₊) 1) (fun w : W => (f (T w), w)) :=
        (hf.comp T.lipschitz).prodMk LipschitzWith.id
      refine ⟨max (K * ‖T‖₊) 1,
        fun w => ⟨(f (T w), w), (OMA.Fab.mem_pb Q T _).mpr (hfQ (T w))⟩, fun a b => hl a b, ?_⟩
      intro w; rfl
    · rintro ⟨f, hfQ⟩
      refine ⟨((f.comp T).prod (ContinuousLinearMap.id ℝ W)).codRestrict
        (OMA.S_arxiv_2406_03982.pullback Q T)
        (fun w => (OMA.Fab.mem_pb Q T _).mpr (hfQ (T w))), ?_⟩
      intro w; rfl
