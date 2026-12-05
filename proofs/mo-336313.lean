import OMAStatements.S_mo_336313
import Mathlib
open Cardinal

private lemma padicLow (p : ℕ) [Fact p.Prime] : 𝔠 ≤ #(Padic p) := by
  obtain ⟨f, _, _, hf⟩ := (PerfectSpace.univ_perfect (α := Padic p)).exists_nat_bool_injection
    ⟨0, Set.mem_univ _⟩
  have := Cardinal.mk_le_of_injective hf
  simpa [Cardinal.mk_pi] using this

private lemma padicUp (p : ℕ) [Fact p.Prime] : #(Padic p) ≤ 𝔠 := by
  have hs : Function.Surjective (fun s : CauSeq ℚ (padicNorm p) => (Padic.mk s : Padic p)) := by
    intro x
    obtain ⟨s, hs⟩ := Quotient.exists_rep x
    exact ⟨s, hs⟩
  have h1 := Cardinal.mk_le_of_surjective hs
  have h2 : #(CauSeq ℚ (padicNorm p)) ≤ #(ℕ → ℚ) :=
    Cardinal.mk_le_of_injective (f := fun s : CauSeq ℚ (padicNorm p) => (s : ℕ → ℚ)) (fun a b h => CauSeq.ext (fun n => congrFun h n))
  have h3 : #(ℕ → ℚ) = 𝔠 := by
    simp [Cardinal.mk_arrow, Cardinal.power_def]
  exact h1.trans (h2.trans h3.le)

private lemma padicEmbed (p : ℕ) [Fact p.Prime] : Nonempty (Padic p →+* ℂ) := by
  let K := AlgebraicClosure (Padic p)
  have hlow := padicLow p
  have hup := padicUp p
  have hKle : #K ≤ 𝔠 := by
    have := Algebra.IsAlgebraic.cardinalMk_le_max (Padic p) K
    refine this.trans (max_le hup ?_)
    exact Cardinal.aleph0_le_continuum
  have hKge : 𝔠 ≤ #K :=
    hlow.trans (Cardinal.mk_le_of_injective (algebraMap (Padic p) K).injective)
  have hK : #K = 𝔠 := le_antisymm hKle hKge
  have hC : #ℂ = 𝔠 := Cardinal.mk_complex
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero (K := K) (L := ℂ)
    (by rw [hK]; exact Cardinal.aleph0_lt_continuum) (Cardinal.eq.mp (hK.trans hC.symm))
  exact ⟨e.toRingHom.comp (algebraMap (Padic p) K)⟩

private lemma irrFromHom (p : ℕ) [Fact p.Prime] (σ : Padic p →+* ℂ) :
    ∃ ρ : Representation ℂ (Matrix.SpecialLinearGroup (Fin 2) (Padic p)) (Fin 2 → ℂ),
      ρ.IsIrreducible := by
  let ρ : Representation ℂ (Matrix.SpecialLinearGroup (Fin 2) (Padic p)) (Fin 2 → ℂ) :=
    { toFun := fun g => Matrix.toLin' (σ.mapMatrix (g : Matrix (Fin 2) (Fin 2) (Padic p)))
      map_one' := by simp; rfl
      map_mul' := by
        intro g h
        simp [Matrix.toLin'_mul]; rfl }
  refine ⟨ρ, ?_⟩
  let u : Matrix.SpecialLinearGroup (Fin 2) (Padic p) := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩
  let l : Matrix.SpecialLinearGroup (Fin 2) (Padic p) := ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩
  have hu : ∀ v : Fin 2 → ℂ, ρ u v = ![v 0 + v 1, v 1] := by
    intro v
    ext i
    fin_cases i <;> simp [ρ, u, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hl : ∀ v : Fin 2 → ℂ, ρ l v = ![v 0, v 0 + v 1] := by
    intro v
    ext i
    fin_cases i <;> simp [ρ, l, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine { exists_pair_ne := ⟨⊥, ⊤, ?_⟩, eq_bot_or_eq_top := ?_ }
  · intro h
    have h1 : (![1, 0] : Fin 2 → ℂ) ∈ (⊤ : Subrepresentation ρ) := by
      show (![1, 0] : Fin 2 → ℂ) ∈ (⊤ : Subrepresentation ρ).toSubmodule
      exact Submodule.mem_top
    rw [← h] at h1
    have : (![1, 0] : Fin 2 → ℂ) = 0 := h1
    have := congrFun this 0
    simp at this
  · intro W
    by_cases hv : ∃ v ∈ W, v ≠ 0
    · right
      obtain ⟨v, hvW, hv0⟩ := hv
      have he1 : (![1, 0] : Fin 2 → ℂ) ∈ W := by
        by_cases h1 : v 1 = 0
        · have h0 : v 0 ≠ 0 := by
            intro h0; apply hv0; ext i; fin_cases i <;> simp [h0, h1]
          have : (![1, 0] : Fin 2 → ℂ) = (v 0)⁻¹ • v := by
            ext i; fin_cases i <;> simp [h0, h1]
          rw [this]
          exact W.toSubmodule.smul_mem _ hvW
        · have hw : (![v 1, 0] : Fin 2 → ℂ) ∈ W := by
            have := W.toSubmodule.sub_mem (W.apply_mem_toSubmodule u hvW) hvW
            have e : ρ u v - v = ![v 1, 0] := by
              rw [hu]; ext i; fin_cases i <;> simp
            rwa [e] at this
          have : (![1, 0] : Fin 2 → ℂ) = (v 1)⁻¹ • ![v 1, 0] := by
            ext i; fin_cases i <;> simp [h1]
          rw [this]
          exact W.toSubmodule.smul_mem _ hw
      have he2 : (![0, 1] : Fin 2 → ℂ) ∈ W := by
        have := W.toSubmodule.sub_mem (W.apply_mem_toSubmodule l he1) he1
        have e : ρ l ![1, 0] - ![1, 0] = ![0, 1] := by
          rw [hl]; ext i; fin_cases i <;> simp
        rwa [e] at this
      apply Subrepresentation.toSubmodule_injective
      apply eq_top_iff.mpr
      intro x _
      have : x = x 0 • (![1, 0] : Fin 2 → ℂ) + x 1 • (![0, 1] : Fin 2 → ℂ) := by
        ext i; fin_cases i <;> simp
      rw [this]
      exact W.toSubmodule.add_mem (W.toSubmodule.smul_mem _ he1) (W.toSubmodule.smul_mem _ he2)
    · left
      push_neg at hv
      apply Subrepresentation.toSubmodule_injective
      apply eq_bot_iff.mpr
      intro x hx
      exact hv x hx

theorem OMA.solution : type_of% @OMA.S_mo_336313.main := by
  intro p _
  obtain ⟨σ⟩ := padicEmbed p
  exact irrFromHom p σ
