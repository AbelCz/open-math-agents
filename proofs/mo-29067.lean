import OMAStatements.S_mo_29067
import Mathlib

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_29067.main := by
  intro X _ _ _ _ f hc hs hi
  obtain ⟨a, ha⟩ := hs 0
  obtain ⟨b, hb⟩ := hs 1
  have hab : a ≠ b := by
    intro h; subst h; rw [ha] at hb; exact zero_ne_one hb
  have hopen : ({a} : Set X) ∈ 𝓝 a := by
    have : IsOpen (f ⁻¹' {0}) := hc.isOpen_preimage _ (isOpen_discrete _)
    have hset : f ⁻¹' {0} = {a} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro h; exact hi (h.trans ha.symm)
      · intro h; subst h; exact ha
    rw [hset] at this
    exact this.mem_nhds rfl
  rcases lt_or_gt_of_ne hab with h | h
  · have : (𝓝[>] a).NeBot := nhdsGT_neBot_of_exists_gt ⟨b, h⟩
    obtain ⟨x, hx1, hx2⟩ := Filter.nonempty_of_mem (f := 𝓝[>] a) (inter_mem (mem_nhdsWithin_of_mem_nhds hopen) self_mem_nhdsWithin)
    exact (ne_of_gt hx2) hx1
  · have : (𝓝[<] a).NeBot := nhdsLT_neBot_of_exists_lt ⟨b, h⟩
    obtain ⟨x, hx1, hx2⟩ := Filter.nonempty_of_mem (f := 𝓝[<] a) (inter_mem (mem_nhdsWithin_of_mem_nhds hopen) self_mem_nhdsWithin)
    exact (ne_of_lt hx2) hx1
