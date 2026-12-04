import OMAStatements.S_arxiv_2407_15222

namespace OMA.Fab

open OMA.S_arxiv_2407_15222 Matrix
open scoped Matrix.Norms.Elementwise

noncomputable def aC : SpMatrix (Genus 1 1) ℚ → Square (Genus 1 1) ℚ → ℂ :=
  fun _ T => if T = 0 then 1 else 0

lemma aC_ne {g : SpMatrix (Genus 1 1) ℚ} {T : Square (Genus 1 1) ℚ} (h : aC g T ≠ 0) : T = 0 := by
  by_contra hne
  exact h (by simp [aC, hne])

lemma not_posDef_zero : ¬ (0 : Square (Genus 1 1) ℚ).PosDef := by
  intro h
  have h2 := (posDef_iff_dotProduct_mulVec.mp h).2
    (x := fun _ => (1 : ℚ)) (Function.ne_iff.mpr ⟨Sum.inl 0, one_ne_zero⟩)
  simp at h2

lemma hMF : IsModularForm 1 0 (⊤ : Subgroup (symplecticGroup (Genus 1 1) ℤ))
    (fun _ _ => 0) (fun _ => 1) aC := by
  refine ⟨fun h => absurd h (by decide), analyticOnNhd_const, ?_, ?_⟩
  · intro g Z hZ γ
    simp [factor]
  · intro g hg
    refine ⟨1, one_pos, fun _ => rfl, ?_, ?_⟩
    · intro T ha
      rw [aC_ne ha, smul_zero]
      refine ⟨⟨isHermitian_zero, fun x => by simp⟩, fun a => ⟨0, by simp⟩, fun a b => ⟨0, by simp⟩⟩
    · intro Z hZ
      have h1 := hasSum_single (0 : Square (Genus 1 1) ℚ)
        (f := fun T => aC g T * exponential T Z) (fun T hT => by simp [aC, hT])
      convert h1 using 1
      simp [factor, aC, exponential]

lemma hE : ∃ E : Finset (Square (Fin 1) ℚ), ∀ M, HalfIntegral M →
    (∀ B ∈ E, ¬ SameIndexClass B M) → JacobiCuspidal (s := 1) (r := 1) 1 aC M := by
  refine ⟨{0}, fun M _ hB g _ T hT ha => ?_⟩
  exfalso
  apply hB 0 (Finset.mem_singleton_self 0)
  have hM : M = 0 := by
    rw [← hT, aC_ne ha]
    ext i j
    simp [Matrix.toBlocks₂₂]
  rw [hM]
  exact ⟨1, by simp, by simp⟩

end OMA.Fab

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2407_15222.main) := by
  intro h
  have hc := h 1 1 1 0 one_pos one_pos one_pos ⊤ (fun g _ => Subgroup.mem_top g)
    (fun _ _ => 0) (fun _ => 1) OMA.Fab.aC OMA.Fab.hMF OMA.Fab.hE
  exact OMA.Fab.not_posDef_zero (hc 1 (one_mem _) 0 (by simp [OMA.Fab.aC]))
