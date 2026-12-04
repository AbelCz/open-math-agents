import OMAStatements.S_arxiv_2502_03310

namespace Fab4N
open OMA.S_arxiv_2502_03310

variable {G : Type*} [Group G]

def desc (σ : G →* G) (H : Subgroup G) (hH : ∀ g ∈ H, σ g ∈ H) : G ⧸ H → G ⧸ H :=
  Quotient.map' σ (fun a b hab => by
    rw [QuotientGroup.leftRel_apply] at hab ⊢
    have := hH _ hab
    rwa [map_mul, map_inv] at this)

def incl (σ : G →* G) (H : Subgroup G) :
    fixedSubgroup σ ⧸ H.comap (fixedSubgroup σ).subtype → G ⧸ H :=
  Quotient.map' (fun g => (g : G)) (fun a b hab => by
    rw [QuotientGroup.leftRel_apply] at hab ⊢
    exact hab)

theorem cob_inv (σ : G →* G) (g : G) : (coboundary σ g)⁻¹ = (σ g)⁻¹ * g := by
  unfold coboundary
  rw [mul_inv_rev, inv_inv]

theorem fix_iff (σ : G →* G) (H : Subgroup G) (hH : ∀ g ∈ H, σ g ∈ H) (g : G) :
    desc σ H hH (QuotientGroup.mk g) = QuotientGroup.mk g ↔ coboundary σ g ∈ H := by
  have : desc σ H hH (QuotientGroup.mk g) = QuotientGroup.mk (σ g) := rfl
  rw [this, QuotientGroup.eq, ← cob_inv, inv_mem_iff]

theorem thm (σ : G →* G) (hσ : Function.Involutive σ) (H : Subgroup G)
    (hH : ∀ g ∈ H, σ g ∈ H) :
    ∃ descend : G ⧸ H → G ⧸ H,
      ∃ includeFixed : fixedSubgroup σ ⧸ H.comap (fixedSubgroup σ).subtype → G ⧸ H,
        (∀ g : G, descend (QuotientGroup.mk g) = QuotientGroup.mk (σ g)) ∧
        Function.Involutive descend ∧
        (∀ g : fixedSubgroup σ, includeFixed (QuotientGroup.mk g) =
          QuotientGroup.mk (g : G)) ∧
        Function.Injective includeFixed ∧
        (Set.range includeFixed = {q | descend q = q} ↔
          coboundary σ '' (H : Set G) = (H : Set G) ∩ Set.range (coboundary σ)) := by
  refine ⟨desc σ H hH, incl σ H, fun g => rfl, ?_, fun g => rfl, ?_, ?_⟩
  · intro q
    refine QuotientGroup.induction_on q ?_
    intro g
    show (QuotientGroup.mk (σ (σ g)) : G ⧸ H) = QuotientGroup.mk g
    rw [hσ g]
  · intro a b
    refine QuotientGroup.induction_on a ?_
    intro a
    refine QuotientGroup.induction_on b ?_
    intro b h
    have h' : (QuotientGroup.mk (a : G) : G ⧸ H) = QuotientGroup.mk (b : G) := h
    rw [QuotientGroup.eq] at h' ⊢
    exact h'
  · constructor
    · intro hr
      ext x
      constructor
      · rintro ⟨h, hh, rfl⟩
        exact ⟨H.mul_mem (H.inv_mem hh) (hH h hh), ⟨h, rfl⟩⟩
      · rintro ⟨hx, g, rfl⟩
        have hfix : (QuotientGroup.mk g : G ⧸ H) ∈ {q | desc σ H hH q = q} :=
          (fix_iff σ H hH g).mpr hx
        rw [← hr] at hfix
        obtain ⟨q, hq⟩ := hfix
        revert hq
        refine QuotientGroup.induction_on q ?_
        intro f hq
        have hq' : (QuotientGroup.mk (f : G) : G ⧸ H) = QuotientGroup.mk g := hq
        rw [QuotientGroup.eq] at hq'
        refine ⟨(f : G)⁻¹ * g, hq', ?_⟩
        have hf : σ (f : G) = f := f.2
        unfold coboundary
        rw [map_mul, map_inv, hf]
        simp [mul_assoc]
    · intro hc
      ext q
      constructor
      · rintro ⟨p, rfl⟩
        refine QuotientGroup.induction_on p ?_
        intro f
        have hf : σ (f : G) = f := f.2
        show (QuotientGroup.mk (σ (f : G)) : G ⧸ H) = QuotientGroup.mk (f : G)
        rw [hf]
      · refine QuotientGroup.induction_on q ?_
        intro g hq
        have hx : coboundary σ g ∈ (H : Set G) ∩ Set.range (coboundary σ) :=
          ⟨(fix_iff σ H hH g).mp hq, g, rfl⟩
        rw [← hc] at hx
        obtain ⟨h, hh, hhg⟩ := hx
        have e : σ h = h * (g⁻¹ * σ g) := by
          unfold coboundary at hhg
          rw [← hhg, mul_inv_cancel_left]
        have hf : σ (g * h⁻¹) = g * h⁻¹ := by
          rw [map_mul, map_inv, e]
          simp [mul_assoc]
        refine ⟨QuotientGroup.mk ⟨g * h⁻¹, hf⟩, ?_⟩
        show (QuotientGroup.mk (g * h⁻¹) : G ⧸ H) = QuotientGroup.mk g
        rw [QuotientGroup.eq]
        simpa using hh

end Fab4N

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_03310.main := by
  intro G _ σ hσ H hH
  exact Fab4N.thm σ hσ H hH
