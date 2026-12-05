import OMAStatements.S_mo_428037
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_428037.main := by
  intro σ
  have hpos : ∀ k, 1 ≤ OMA.S_mo_428037.f σ k := by
    intro k
    unfold OMA.S_mo_428037.f
    refine Nat.one_le_iff_ne_zero.2 ?_
    rw [← Nat.pos_iff_ne_zero]
    refine Set.ncard_pos (Set.toFinite _) |>.2 ⟨fun i => σ (0 + i), 0, fun i => rfl⟩
  have hsub : ∀ k l, OMA.S_mo_428037.f σ (k + l) ≤ OMA.S_mo_428037.f σ k * OMA.S_mo_428037.f σ l := by
    intro k l
    unfold OMA.S_mo_428037.f
    rw [← Set.ncard_prod]
    refine Set.ncard_le_ncard_of_injOn
      (fun w => (fun i : Fin k => w (Fin.castAdd l i), fun j : Fin l => w (Fin.natAdd k j))) ?_ ?_
      (Set.toFinite _)
    · rintro w ⟨n, hn⟩
      refine ⟨⟨n, fun i => ?_⟩, ⟨n + k, fun j => ?_⟩⟩
      · simpa using hn (Fin.castAdd l i)
      · have := hn (Fin.natAdd k j)
        simpa [add_assoc] using this
    · intro w _ w' _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      funext i
      refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · exact congrFun h1 i
      · exact congrFun h2 j
  have hsa : Subadditive (fun k : ℕ => Real.logb 2 (OMA.S_mo_428037.f σ k : ℝ)) := by
    intro k l
    have h1 : (0 : ℝ) < OMA.S_mo_428037.f σ k := by exact_mod_cast hpos k
    have h2 : (0 : ℝ) < OMA.S_mo_428037.f σ l := by exact_mod_cast hpos l
    have h3 : (0 : ℝ) < OMA.S_mo_428037.f σ (k + l) := by exact_mod_cast hpos (k + l)
    rw [← Real.logb_mul h1.ne' h2.ne']
    exact Real.logb_le_logb_of_le one_lt_two h3 (by exact_mod_cast hsub k l)
  refine ⟨hsa.lim, hsa.tendsto_lim ⟨0, ?_⟩⟩
  rintro _ ⟨n, rfl⟩
  have : (1 : ℝ) ≤ OMA.S_mo_428037.f σ n := by exact_mod_cast hpos n
  exact div_nonneg (Real.logb_nonneg one_lt_two this) (Nat.cast_nonneg _)
