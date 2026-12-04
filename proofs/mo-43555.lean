import OMAStatements.S_mo_43555
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_43555.main := by
  intro n p history actual maxSize pastCost T B _ _ _ _ hne
  classical
  obtain ⟨b0, hb0⟩ := hne
  obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun b : Fin n => OMA.S_mo_43555.feasible actual b maxSize pastCost T B)
    (fun b => OMA.S_mo_43555.relativeEntropyAfter p history b)
    ⟨b0, Finset.mem_filter.2 ⟨Finset.mem_univ _, hb0⟩⟩
  exact ⟨b, (Finset.mem_filter.1 hb).2,
    fun b' hb' => hmax b' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb'⟩)⟩
