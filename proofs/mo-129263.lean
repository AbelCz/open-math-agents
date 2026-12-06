import OMAStatements.S_mo_129263
import Mathlib

-- Problem: pairwise independent mixture
-- Upstream: formal-conjectures statements/mo-129263.lean:0 (declaration OMA.S_mo_129263.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_129263

lemma son56_card (s : Finset ℕ) (i : ℕ) (hi : i ∈ s) (k : ℕ) (R Q : Finset ℕ → Prop)
    [DecidablePred R] [DecidablePred Q] (hRQ : ∀ B, i ∉ B → (Q B ↔ R (insert i B))) :
    (((s.powersetCard (k + 1)).filter (fun A => i ∈ A ∧ R A))).card =
      (((s.erase i).powersetCard k).filter Q).card := by
  symm
  apply Finset.card_bij (fun B _ => insert i B)
  · intro B hB
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hB ⊢
    obtain ⟨⟨hsub, hcard⟩, hq⟩ := hB
    have hiB : i ∉ B := fun h => by simpa using hsub h
    refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self _ _, (hRQ B hiB).1 hq⟩
    · exact Finset.insert_subset hi (hsub.trans (Finset.erase_subset _ _))
    · rw [Finset.card_insert_of_notMem hiB, hcard]
  · intro B hB C hC h
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hB hC
    have hiB : i ∉ B := fun h => by simpa using hB.1.1 h
    have hiC : i ∉ C := fun h => by simpa using hC.1.1 h
    have := congrArg (fun D => D.erase i) h
    simpa [Finset.erase_insert hiB, Finset.erase_insert hiC] using this
  · intro A hA
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hA
    obtain ⟨⟨hsub, hcard⟩, hiA, hr⟩ := hA
    refine ⟨A.erase i, ?_, Finset.insert_erase hiA⟩
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    have hiB : i ∉ A.erase i := Finset.notMem_erase _ _
    refine ⟨⟨Finset.erase_subset_erase _ hsub, ?_⟩, ?_⟩
    · rw [Finset.card_erase_of_mem hiA, hcard]; rfl
    · rw [hRQ _ hiB, Finset.insert_erase hiA]; exact hr

theorem OMA.solution : type_of% @OMA.S_mo_129263.main := by
  intro i hi j hj hij
  have hUc : U.card = 100 := by simp [U]
  have hcard : ((U.powersetCard 33).card : ℚ) = (Nat.choose 100 33 : ℚ) := by
    rw [Finset.card_powersetCard, hUc]
  have hj' : j ∈ U.erase i := Finset.mem_erase.2 ⟨hij.symm, hj⟩
  have hi100 : i < 100 := by simpa [U] using hi
  have hj100 : j < 100 := by simpa [U] using hj
  have h1 : (((U.powersetCard 33).filter (fun A => i ∈ A))).card = Nat.choose 99 32 := by
    have := son56_card U i hi 32 (fun _ => True) (fun _ => True) (by simp)
    simp only [and_true] at this
    rw [this, Finset.filter_true_of_mem (fun _ _ => trivial), Finset.card_powersetCard,
      Finset.card_erase_of_mem hi, hUc]
  have h2 : (((U.powersetCard 33).filter (fun A => i ∈ A ∧ j ∈ A))).card = Nat.choose 98 31 := by
    have := son56_card U i hi 32 (fun A => j ∈ A) (fun A => j ∈ A)
      (by intro B _; simp [Finset.mem_insert, hij.symm])
    rw [this]
    have := son56_card (U.erase i) j hj' 31 (fun _ => True) (fun _ => True) (by simp)
    simp only [and_true] at this
    rw [this, Finset.filter_true_of_mem (fun _ _ => trivial), Finset.card_powersetCard,
      Finset.card_erase_of_mem hj', Finset.card_erase_of_mem hi, hUc]
  have e1 : (Nat.choose 100 33) * 33 = 100 * Nat.choose 99 32 := (Nat.add_one_mul_choose_eq 99 32).symm
  have e2 : (Nat.choose 99 32) * 32 = 99 * Nat.choose 98 31 := (Nat.add_one_mul_choose_eq 98 31).symm
  have e1' : (Nat.choose 100 33 : ℚ) * 33 = 100 * Nat.choose 99 32 := by exact_mod_cast e1
  have e2' : (Nat.choose 99 32 : ℚ) * 32 = 99 * Nat.choose 98 31 := by exact_mod_cast e2
  have hpos : (0 : ℚ) < Nat.choose 100 33 := by exact_mod_cast Nat.choose_pos (by norm_num)
  have hb : (Nat.choose 99 32 : ℚ) = 33 / 100 * Nat.choose 100 33 := by linarith
  have hc : (Nat.choose 98 31 : ℚ) = 8 / 75 * Nat.choose 100 33 := by linarith
  constructor
  · unfold prob
    simp only [h1, hcard, hi, if_true]
    rw [hb]; field_simp; norm_num
  · unfold prob
    simp only [h2, hcard, hi, hj, and_self, if_true]
    rw [hc]; field_simp; norm_num
