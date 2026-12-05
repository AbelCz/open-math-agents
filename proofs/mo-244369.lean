import OMAStatements.S_mo_244369
import Mathlib

open Filter Finset
open scoped Topology
open OMA.S_mo_244369

private lemma growth (β : ℝ) (hβ : 0 < β) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ β) := by
  have h := (isLittleO_log_rpow_atTop hβ).bound (c := Real.log 2) (Real.log_pos (by norm_num))
  have h2 : ∀ᶠ n : ℕ in atTop, ‖Real.log (n : ℝ)‖ ≤ Real.log 2 * ‖(n : ℝ) ^ β‖ :=
    tendsto_natCast_atTop_atTop.eventually h
  filter_upwards [h2, eventually_ge_atTop 1] with n hn hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hp : 0 ≤ (n : ℝ) ^ β := Real.rpow_nonneg hn0.le _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hp] at hn
  have := le_trans (le_abs_self _) hn
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc (n : ℝ) = Real.exp (Real.log n) := (Real.exp_log hn0).symm
    _ ≤ Real.exp (Real.log 2 * (n : ℝ) ^ β) := Real.exp_le_exp.mpr this

theorem OMA.solution : type_of% @OMA.S_mo_244369.main := by
  intro α β hβ hβα hα1
  refine ⟨ZMod 2, inferInstance, inferInstance, fun t => t + 1, fun t => ⊤, fun t => 1, ?_⟩
  refine ⟨?_, 1, 1, 1, 1, one_pos, le_rfl, one_pos, one_pos, one_pos, ?_⟩
  · exact tendsto_add_atTop_nat 1
  · filter_upwards [(tendsto_add_atTop_nat 1).eventually (growth β hβ)] with t ht
    intro n
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [n]
    · refine ⟨⟨Pi.single 0 1, Submodule.mem_top, ?_, ?_⟩, ?_⟩
      · intro h
        have := congrFun h 0
        simp at this
      · classical
        unfold weight support
        rw [Finset.card_eq_one]
        exact ⟨0, by ext j; simp [Pi.single_apply]⟩
      · intro w _ hw
        classical
        have : ∃ i, w i ≠ 0 := by
          by_contra hc
          push_neg at hc
          exact hw (funext hc)
        obtain ⟨i, hi⟩ := this
        unfold weight support
        exact Finset.card_pos.mpr ⟨i, by simp [hi]⟩
    · simp only [Nat.cast_one]
      have : (1 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) ^ α :=
        Real.one_le_rpow (by exact_mod_cast Nat.succ_pos t) (by linarith)
      linarith
    · classical
      have hsub : {w : Word (ZMod 2) (t + 1) | w ∈ (⊤ : Code (ZMod 2) (t + 1)) ∧ weight w = 1}
          ⊆ ↑(Finset.univ.image (fun i : Fin (t + 1) => (Pi.single i 1 : Word (ZMod 2) (t + 1)))) := by
        rintro w ⟨_, hw⟩
        unfold weight support at hw
        obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hw
        have hwi : w i ≠ 0 := by
          have := Finset.ext_iff.mp hi i
          simp at this
          exact this
        have hw1 : w i = 1 := by
          revert hwi; generalize w i = a; revert a; decide
        have hz : ∀ j, j ≠ i → w j = 0 := by
          intro j hj
          by_contra hne
          have := Finset.ext_iff.mp hi j
          simp at this
          exact hj (this.mp hne)
        simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
        refine ⟨i, ?_⟩
        funext j
        by_cases hj : j = i
        · subst hj; simp [hw1]
        · simp [hj, hz j hj]
      have h1 : S_mo_244369.multiplicity (⊤ : Code (ZMod 2) (t + 1)) 1 ≤ t + 1 := by
        unfold S_mo_244369.multiplicity
        calc _ ≤ (↑(Finset.univ.image (fun i : Fin (t + 1) => (Pi.single i 1 : Word (ZMod 2) (t + 1)))) : Set (Word (ZMod 2) (t + 1))).ncard :=
              Set.ncard_le_ncard hsub (Finset.finite_toSet _)
          _ = (Finset.univ.image (fun i : Fin (t + 1) => (Pi.single i 1 : Word (ZMod 2) (t + 1)))).card :=
              Set.ncard_coe_finset _
          _ ≤ (Finset.univ : Finset (Fin (t + 1))).card := Finset.card_image_le
          _ = t + 1 := by simp
      refine le_trans (b := ((t + 1 : ℕ) : ℝ)) (by exact_mod_cast h1) ?_
      rw [one_mul]
      exact ht
    · have hset : {σ : Equiv.Perm (Fin (t + 1)) | ∀ w : Word (ZMod 2) (t + 1),
          w ∈ (⊤ : Code (ZMod 2) (t + 1)) ↔ w ∘ σ ∈ (⊤ : Code (ZMod 2) (t + 1))} = Set.univ := by
        ext σ; simp
      have : symmetries (⊤ : Code (ZMod 2) (t + 1)) = (t + 1).factorial := by
        unfold symmetries
        rw [hset, Set.ncard_univ]
        simp [Nat.card_eq_fintype_card, Fintype.card_perm]
      rw [this, one_mul]
      exact_mod_cast Nat.factorial_le (Nat.sub_le _ _)
