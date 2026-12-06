import OMAStatements.S_mo_484326
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_484326.main := by
  intro V _ _ T g hg
  constructor
  · intro h
    refine ⟨fun t => g (0, t), ?_, ?_⟩
    · have hc : ContinuousOn (fun t : ℝ => ((0:ℝ), t)) (Set.Icc 0 T) :=
        (continuousOn_const.prodMk continuousOn_id)
      refine hg.comp hc ?_
      intro t ht
      exact ⟨le_refl _, ht.1, ht.2⟩
    · intro s t hs hst htT
      have := h 0 s t le_rfl hs hst htT
      show g (s, t) = g (0, t) - g (0, s)
      have h2 : g (0, t) - g (0, s) - g (s, t) = 0 := this
      exact (sub_eq_zero.mp h2).symm
  · rintro ⟨f, -, hf⟩ s u t hs hsu hut htT
    rw [hf s t hs (hsu.trans hut) htT, hf s u hs hsu (hut.trans htT), hf u t (hs.trans hsu) hut htT]
    abel
