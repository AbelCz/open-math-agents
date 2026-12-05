import OMAStatements.S_mo_358276
import Mathlib

open OMA.S_mo_358276 Set in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_358276.main) := by
  intro h
  have hd := h 1 1 le_rfl le_rfl
  have hset : uncutInterior 1 1 = openCube 1 1 := by
    ext x
    constructor
    · exact fun hx => hx.1
    · intro hx
      refine ⟨hx, fun p hp _ hxp => ?_⟩
      have hr : range p = {p 0} := Set.range_unique
      rw [hr, AffineSubspace.mem_affineSpan_singleton] at hxp
      have hx0 : x 0 = p 0 0 := by rw [hxp]
      obtain ⟨a, ha, i, hi⟩ := hp 0
      have hi0 : i = 0 := Subsingleton.elim _ _
      subst hi0
      have hxa := (ha 0).2
      have hx1 := hx 0 (mem_univ _)
      simp only [Nat.cast_one, mem_Ioo] at hx1
      rw [← hx0] at hxa
      rcases hi with h0 | h1
      · rw [h0] at hxa; simp at hxa; linarith [hx1.1]
      · rw [h1] at hxa; simp at hxa; linarith [hx1.2]
  have hconn : ConnectedSpace (uncutInterior 1 1) := by
    rw [← isConnected_iff_connectedSpace, hset]
    refine ⟨⟨fun _ => (1/2 : ℝ), ?_⟩, ?_⟩
    · intro i _; simp only [mem_Ioo, Nat.cast_one]; norm_num
    · exact (convex_pi fun _ _ => convex_Ioo (0:ℝ) ((1:ℕ):ℝ)).isPreconnected
  have h1 : regionCount 1 1 = 1 := by
    unfold regionCount
    haveI : Subsingleton (ConnectedComponents (uncutInterior 1 1)) := inferInstance
    haveI : Nonempty (ConnectedComponents (uncutInterior 1 1)) := inferInstance
    exact Nat.card_unique
  rw [h1] at hd
  norm_num at hd
