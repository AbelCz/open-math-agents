import OMAStatements.S_mo_426750
import Mathlib

open OMA.S_mo_426750 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_426750.main) := by
  intro h
  obtain ⟨δ, hδ, H⟩ := h 1 one_pos
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / δ)
  have hn2 : 2 < δ * n := by rwa [div_lt_iff₀ hδ, mul_comm] at hn
  have hnpos : 0 < n := by
    by_contra h0; have : n = 0 := by omega
    subst this; norm_num at hn2
  haveI : NeZero n := ⟨by omega⟩
  let K : Complex 1 (Fin (n+1)) (Fin n) :=
    { vertices := fun s => ⟨![s.castSucc, s.succ], by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp [Fin.ext_iff] at hab ⊢⟩
      distinct := by
        intro s t hst
        have e := Set.ext_iff.mp hst
        obtain ⟨i, hi⟩ : ∃ i : Fin 2, (![t.castSucc, t.succ] : Fin 2 → Fin (n+1)) i = s.castSucc :=
          (e s.castSucc).mp ⟨0, rfl⟩
        obtain ⟨j, hj⟩ : ∃ j : Fin 2, (![t.castSucc, t.succ] : Fin 2 → Fin (n+1)) j = s.succ :=
          (e s.succ).mp ⟨1, rfl⟩
        fin_cases i <;> fin_cases j <;> simp [Fin.ext_iff] at hi hj ⊢ <;> omega }
  have hov := H (Fin (n+1)) (Fin n) K (fun _ => 0) 0 (by
    intro f hf; simp) (by simp)
  unfold OMA.S_mo_426750.Complex.HasOverlap at hov
  classical
  let F : C(K.Realization, Fin 1 → ℝ) :=
    ⟨fun x => fun _ => ∑ v : Fin (n+1), ((v.val : ℕ) : ℝ) * x.1 v, by
      refine continuous_pi fun _ => ?_
      refine continuous_finsetSum _ fun v _ => ?_
      exact continuous_const.mul ((continuous_apply v).comp continuous_subtype_val)⟩
  obtain ⟨y, hy⟩ := hov F
  have hc : (Finset.univ.filter fun s : Fin n => ∃ x : K.Realization, K.InFace s x.val ∧ F x = y).card ≤ 2 := by
    have hmap : ∀ s ∈ (Finset.univ.filter fun s : Fin n => ∃ x : K.Realization, K.InFace s x.val ∧ F x = y),
        s.val ∈ Finset.Icc (⌈y 0⌉₊ - 1) ⌊y 0⌋₊ := by
      intro s hs
      obtain ⟨x, hxf, hxy⟩ := (Finset.mem_filter.mp hs).2
      obtain ⟨hnn, hsum, -⟩ := x.2
      have hsup : ∀ v : Fin (n+1), x.1 v ≠ 0 → (s.val ≤ v.val ∧ v.val ≤ s.val + 1) := by
        intro v hv
        have hr : v ∈ Set.range (K.vertices s) := by
          by_contra hnr; exact hv (hxf v hnr)
        obtain ⟨i, hi⟩ := hr
        have hi' : (![s.castSucc, s.succ] : Fin 2 → Fin (n+1)) i = v := hi
        fin_cases i <;> simp at hi' <;> subst hi' <;> simp
      have hyt : y 0 = ∑ v : Fin (n+1), ((v.val : ℕ) : ℝ) * x.1 v := by
        rw [← hxy]; rfl
      have hlo : (s.val : ℝ) ≤ y 0 := by
        have : ∑ v : Fin (n+1), (s.val : ℝ) * x.1 v ≤ ∑ v : Fin (n+1), ((v.val : ℕ) : ℝ) * x.1 v := by
          refine Finset.sum_le_sum fun v _ => ?_
          by_cases h0 : x.1 v = 0
          · simp [h0]
          · have := (hsup v h0).1
            have h1 : (s.val : ℝ) ≤ v.val := by exact_mod_cast this
            exact mul_le_mul_of_nonneg_right h1 (hnn v)
        rw [← Finset.mul_sum, hsum] at this
        linarith
      have hhi : y 0 ≤ (s.val : ℝ) + 1 := by
        have : ∑ v : Fin (n+1), ((v.val : ℕ) : ℝ) * x.1 v ≤ ∑ v : Fin (n+1), ((s.val : ℝ) + 1) * x.1 v := by
          refine Finset.sum_le_sum fun v _ => ?_
          by_cases h0 : x.1 v = 0
          · simp [h0]
          · have := (hsup v h0).2
            have h1 : (v.val : ℝ) ≤ s.val + 1 := by exact_mod_cast this
            exact mul_le_mul_of_nonneg_right h1 (hnn v)
        rw [← Finset.mul_sum, hsum] at this
        linarith
      have h1 : s.val ≤ ⌊y 0⌋₊ := Nat.le_floor hlo
      have h2 : ⌈y 0⌉₊ ≤ s.val + 1 := Nat.ceil_le.mpr (by exact_mod_cast hhi)
      simp only [Finset.mem_Icc]; omega
    calc _ ≤ (Finset.Icc (⌈y 0⌉₊ - 1) ⌊y 0⌋₊).card :=
          Finset.card_le_card_of_injOn (fun s => s.val) (fun s hs => hmap s (by simpa using hs)) (fun a _ b _ h => Fin.ext h)
      _ ≤ 2 := by
          rw [Nat.card_Icc]; have := Nat.ceil_le_floor_add_one (y 0); have := Nat.floor_le_ceil (y 0); omega
  have hc' : ((Finset.univ.filter fun s : Fin n => ∃ x : K.Realization, K.InFace s x.val ∧ F x = y).card : ℝ) ≤ 2 := by
    exact_mod_cast hc
  simp only [Fintype.card_fin] at hy
  linarith
