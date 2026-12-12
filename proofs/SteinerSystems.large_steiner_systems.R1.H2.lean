import OMAReductions.R_SteinerSystems_large_steiner_systems_R1

-- Step: hypothesis H2 of reduction SteinerSystems.large_steiner_systems.R1
-- Credit: @AbelCz
-- Constant-weight codes with the Hamming separation bound form a packing: if two
-- distinct supports both contain a t-set R then their intersection has size >= t,
-- so their Hamming distance is (k-|A cap B|)+(k-|A cap B|) <= 2(k-t), contradicting 2(k-t+1).

open Finset

theorem OMA.solution : OMA.R_SteinerSystems_large_steiner_systems_R1.H2 := by
  unfold OMA.R_SteinerSystems_large_steiner_systems_R1.H2
  intro t k n C ht hk hwt hdist R hR
  rw [Finset.card_le_one]
  intro X hX Y hY
  simp only [Finset.mem_filter, Finset.mem_image] at hX hY
  obtain ⟨⟨u, hu, rfl⟩, hRX⟩ := hX
  obtain ⟨⟨v, hv, rfl⟩, hRY⟩ := hY
  by_contra hne
  have huv : u ≠ v := by intro h; exact hne (by rw [h])
  set A := univ.filter (fun i => u i = true) with hAdef
  set B := univ.filter (fun i => v i = true) with hBdef
  have hAk : A.card = k := hwt u hu
  have hBk : B.card = k := hwt v hv
  have hRAB : R ⊆ A ∩ B := subset_inter hRX hRY
  have htAB : t ≤ (A ∩ B).card := by rw [← hR]; exact card_le_card hRAB
  have hABk : (A ∩ B).card ≤ k := by rw [← hAk]; exact card_le_card inter_subset_left
  have hDeq : univ.filter (fun i => u i ≠ v i) = (A \ B) ∪ (B \ A) := by
    ext i
    simp only [hAdef, hBdef, mem_filter, mem_univ, true_and, mem_union, mem_sdiff]
    cases hu' : u i <;> cases hv' : v i <;> simp [hu', hv']
  have hdisj : Disjoint (A \ B) (B \ A) := disjoint_sdiff_sdiff
  have hsdA : (A \ B).card = A.card - (A ∩ B).card := by
    have := Finset.card_sdiff_add_card_inter A B; omega
  have hsdB : (B \ A).card = B.card - (A ∩ B).card := by
    have := Finset.card_sdiff_add_card_inter B A
    rw [Finset.inter_comm B A] at this; omega
  have hdistval : (univ.filter (fun i => u i ≠ v i)).card
      = (k - (A ∩ B).card) + (k - (A ∩ B).card) := by
    rw [hDeq, Finset.card_union_of_disjoint hdisj, hsdA, hsdB, hAk, hBk]
  have hlb := hdist u hu v hv huv
  rw [hdistval] at hlb
  omega
