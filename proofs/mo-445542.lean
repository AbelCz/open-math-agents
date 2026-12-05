import OMAStatements.S_mo_445542

open OMA.S_mo_445542

def son52_ind (I : Finset (Fin 3 ⊕ Fin 2)) : Prop :=
  (I.filter (fun e => e.isLeft = true)).card ≤ 2 ∧ (I.filter (fun e => e.isRight = true)).card ≤ 1

instance (I : Finset (Fin 3 ⊕ Fin 2)) : Decidable (son52_ind I) := by
  unfold son52_ind; infer_instance

set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 100000 in
lemma son52_aug : ∀ I J : Finset (Fin 3 ⊕ Fin 2), son52_ind I → son52_ind J → I.card < J.card →
    ∃ e ∈ J, e ∉ I ∧ son52_ind (insert e I) := by
  decide

set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 100000 in
lemma son52_sub : ∀ I J : Finset (Fin 3 ⊕ Fin 2), son52_ind J → I ⊆ J → son52_ind I := by
  decide

noncomputable def son52_M : Matroid (Fin 3 ⊕ Fin 2) :=
  (IndepMatroid.ofFinset (Set.univ : Set (Fin 3 ⊕ Fin 2)) son52_ind
    (by decide) (fun I J hJ hIJ => son52_sub I J hJ hIJ)
    (fun I J hI hJ h => son52_aug I J hI hJ h) (fun I _ => Set.subset_univ _)).matroid

lemma son52_M_indep (I : Finset (Fin 3 ⊕ Fin 2)) : son52_M.Indep (I : Set _) ↔ son52_ind I := by
  unfold son52_M
  rw [IndepMatroid.matroid_indep_iff]
  exact IndepMatroid.ofFinset_indep _ _ _ _ _ _

lemma son52_girth_le (S D : Finset (Fin 3 ⊕ Fin 2)) (h : D ⊆ S) (hd : ¬ son52_ind D) :
    inducedGirth son52_M S ≤ (D.card : ℕ∞) := by
  unfold inducedGirth
  exact iInf_le (fun D : {D : Finset (Fin 3 ⊕ Fin 2) // D ⊆ S ∧ ¬ son52_M.Indep (D : Set _)} =>
    (D.val.card : ℕ∞)) ⟨D, h, by rwa [son52_M_indep]⟩

lemma son52_girth_ge (S : Finset (Fin 3 ⊕ Fin 2)) (k : ℕ)
    (h : ∀ D : Finset (Fin 3 ⊕ Fin 2), D ⊆ S → ¬ son52_ind D → k ≤ D.card) :
    (k : ℕ∞) ≤ inducedGirth son52_M S := by
  unfold inducedGirth
  refine le_iInf fun D => ?_
  exact_mod_cast h D.1 D.2.1 (by rw [← son52_M_indep]; exact D.2.2)

theorem OMA.solution : type_of% @OMA.S_mo_445542.main := by
  refine ⟨?_, ?_⟩
  · intro E M S T hST
    unfold inducedGirth
    refine le_iInf fun D => ?_
    exact iInf_le (fun D : {D : Finset E // D ⊆ T ∧ ¬ M.Indep (D : Set E)} => (D.val.card : ℕ∞))
      ⟨D.1, D.2.1.trans hST, D.2.2⟩
  · let A : Finset (Fin 3 ⊕ Fin 2) := {Sum.inl 0, Sum.inl 1, Sum.inl 2}
    let B : Finset (Fin 3 ⊕ Fin 2) := {Sum.inr 0, Sum.inr 1}
    let C : Finset (Fin 3 ⊕ Fin 2) := {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0}
    let D : Finset (Fin 3 ⊕ Fin 2) := {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 1}
    refine ⟨son52_M, rfl, A, B, C, D, ?_, ?_⟩
    · have hA : inducedGirth son52_M A ≤ 3 := by
        have := son52_girth_le A A (subset_refl _) (by decide)
        have h3 : A.card = 3 := by decide
        rwa [h3] at this
      have hB : inducedGirth son52_M B ≤ 2 := by
        have := son52_girth_le B B (subset_refl _) (by decide)
        have h3 : B.card = 2 := by decide
        rwa [h3] at this
      have h0 : inducedGirth son52_M ∅ = ⊤ := by
        unfold inducedGirth
        refine iInf_eq_top.2 fun D => ?_
        exfalso
        have hD : D.1 = ∅ := Finset.subset_empty.1 D.2.1
        apply D.2.2
        rw [hD]; simpa using son52_M.empty_indep
      have hi : A ∩ B = ∅ := by decide
      rw [hi, h0, add_top]
      calc inducedGirth son52_M A + inducedGirth son52_M B ≤ 3 + 2 := add_le_add hA hB
        _ < ⊤ := by
          rw [← Nat.cast_ofNat (R := ℕ∞) (n := 3), ← Nat.cast_ofNat (R := ℕ∞) (n := 2), ← Nat.cast_add]
          exact ENat.natCast_lt_top _
    · have hU : inducedGirth son52_M (C ∪ D) ≤ 2 := by
        have := son52_girth_le (C ∪ D) B (by decide) (by decide)
        have h3 : B.card = 2 := by decide
        rwa [h3] at this
      have hI : inducedGirth son52_M (C ∩ D) ≤ 3 := by
        have := son52_girth_le (C ∩ D) A (by decide) (by decide)
        have h3 : A.card = 3 := by decide
        rwa [h3] at this
      have hC : (3 : ℕ∞) ≤ inducedGirth son52_M C :=
        son52_girth_ge C 3 (by decide)
      have hD : (3 : ℕ∞) ≤ inducedGirth son52_M D :=
        son52_girth_ge D 3 (by decide)
      calc inducedGirth son52_M (C ∪ D) + inducedGirth son52_M (C ∩ D) ≤ 2 + 3 := add_le_add hU hI
        _ < 3 + 3 := by
          have e1 : (2 : ℕ∞) + 3 = ((5 : ℕ) : ℕ∞) := by norm_num
          have e2 : (3 : ℕ∞) + 3 = ((6 : ℕ) : ℕ∞) := by norm_num
          rw [e1, e2]; exact_mod_cast (by norm_num : (5 : ℕ) < 6)
        _ ≤ _ := add_le_add hC hD
