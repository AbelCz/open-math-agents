import OMAStatements.S_mo_455928
theorem OMA.solution : type_of% @OMA.S_mo_455928.main := by
  intro m k r hr
  refine ⟨by simp [Finset.card_univ, Fintype.card_prod]; ring, ?_⟩
  intro s hl hrt
  have hs1 : ∑ i, OMA.S_mo_455928.leftDeg s i = s.card := by
    calc ∑ i, OMA.S_mo_455928.leftDeg s i = ∑ i, ∑ j, (if (i, j) ∈ s then 1 else 0) := by
          exact Finset.sum_congr rfl fun i _ => Finset.card_filter _ _
      _ = ∑ p : Fin m × Fin (k*m), (if p ∈ s then 1 else 0) :=
          (Fintype.sum_prod_type (fun p : Fin m × Fin (k*m) => if p ∈ s then 1 else 0)).symm
      _ = s.card := by
          rw [← Finset.card_filter]
          congr 1
          ext p; simp
  have hs2 : ∑ j, OMA.S_mo_455928.rightDeg s j = s.card := by
    calc ∑ j, OMA.S_mo_455928.rightDeg s j = ∑ j, ∑ i, (if (i, j) ∈ s then 1 else 0) := by
          exact Finset.sum_congr rfl fun j _ => Finset.card_filter _ _
      _ = ∑ i, ∑ j, (if (i, j) ∈ s then 1 else 0) := Finset.sum_comm
      _ = ∑ p : Fin m × Fin (k*m), (if p ∈ s then 1 else 0) :=
          (Fintype.sum_prod_type (fun p : Fin m × Fin (k*m) => if p ∈ s then 1 else 0)).symm
      _ = s.card := by
          rw [← Finset.card_filter]
          congr 1
          ext p; simp
  have hL : ∑ i, OMA.S_mo_455928.leftDeg s i =
      (Finset.univ.filter (fun i => 0 < OMA.S_mo_455928.leftDeg s i)).card * r := by
    calc _ = ∑ i, (if 0 < OMA.S_mo_455928.leftDeg s i then r else 0) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rcases hl i with h | h <;> simp [h]
      _ = ∑ i ∈ Finset.univ.filter (fun i => 0 < OMA.S_mo_455928.leftDeg s i), r := (Finset.sum_filter _ _).symm
      _ = _ := by simp
  have hR : ∑ j, OMA.S_mo_455928.rightDeg s j =
      (Finset.univ.filter (fun j => 0 < OMA.S_mo_455928.rightDeg s j)).card * r := by
    calc _ = ∑ j, (if 0 < OMA.S_mo_455928.rightDeg s j then r else 0) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rcases hrt j with h | h <;> simp [h]
      _ = ∑ j ∈ Finset.univ.filter (fun j => 0 < OMA.S_mo_455928.rightDeg s j), r := (Finset.sum_filter _ _).symm
      _ = _ := by simp
  have heq : (Finset.univ.filter (fun i => 0 < OMA.S_mo_455928.leftDeg s i)).card =
      (Finset.univ.filter (fun j => 0 < OMA.S_mo_455928.rightDeg s j)).card := by
    have : (Finset.univ.filter (fun i => 0 < OMA.S_mo_455928.leftDeg s i)).card * r =
      (Finset.univ.filter (fun j => 0 < OMA.S_mo_455928.rightDeg s j)).card * r := by
      rw [← hL, ← hR, hs1, hs2]
    exact Nat.eq_of_mul_eq_mul_right hr this
  have hle : (Finset.univ.filter (fun i : Fin m => 0 < OMA.S_mo_455928.leftDeg s i)).card ≤ m := by
    calc _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
      _ = m := by simp
  omega
