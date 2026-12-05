import OMAStatements.S_mo_251956
import Mathlib

open Matrix

lemma son18_common {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (s : Finset (Module.End ℂ V)) (hc : ∀ f ∈ s, ∀ g ∈ s, f * g = g * f) :
    ∀ W : Submodule ℂ V, W ≠ ⊥ → (∀ f ∈ s, ∀ w ∈ W, f w ∈ W) →
      ∃ v ∈ W, v ≠ 0 ∧ ∀ f ∈ s, ∃ μ : ℂ, f v = μ • v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro W hW _
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    exact ⟨v, hv, hv0, by simp⟩
  | insert a s has ih =>
    intro W hW hinv
    have hca : ∀ f ∈ s, f * a = a * f := fun f hf =>
      hc f (Finset.mem_insert_of_mem hf) a (Finset.mem_insert_self a s)
    haveI : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW
    have haW : ∀ w ∈ W, a w ∈ W := hinv a (Finset.mem_insert_self a s)
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (a.restrict haW)
    obtain ⟨w, hw⟩ := hμ.exists_hasEigenvector
    have hwa : a (w : V) = μ • (w : V) := by
      have := hw.apply_eq_smul
      have h2 := congrArg Subtype.val this
      simpa using h2
    have hw0 : (w : V) ≠ 0 := by
      intro h; exact hw.2 (Subtype.ext h)
    let W' : Submodule ℂ V := W ⊓ LinearMap.ker (a - μ • (1 : Module.End ℂ V))
    have hW' : W' ≠ ⊥ := by
      intro h
      have : (w : V) ∈ W' := ⟨w.2, by simp [hwa, sub_eq_zero]⟩
      rw [h] at this
      exact hw0 (by simpa using this)
    have hinv' : ∀ f ∈ s, ∀ x ∈ W', f x ∈ W' := by
      intro f hf x hx
      refine ⟨hinv f (Finset.mem_insert_of_mem hf) x hx.1, ?_⟩
      have hx2 : (a - μ • (1 : Module.End ℂ V)) x = 0 := hx.2
      have : (a - μ • (1 : Module.End ℂ V)) (f x) = f ((a - μ • (1 : Module.End ℂ V)) x) := by
        have := congrArg (fun T => T x) (hca f hf)
        simp only [Module.End.mul_apply] at this
        simp [this]
      show (a - μ • (1 : Module.End ℂ V)) (f x) = 0
      rw [this, hx2, map_zero]
    obtain ⟨v, hvW', hv0, hv⟩ := ih (fun f hf g hg => hc f (Finset.mem_insert_of_mem hf) g
      (Finset.mem_insert_of_mem hg)) W' hW' hinv'
    refine ⟨v, hvW'.1, hv0, ?_⟩
    intro f hf
    rcases Finset.mem_insert.mp hf with rfl | hf
    · exact ⟨μ, by have := hvW'.2; simpa [sub_eq_zero] using this⟩
    · exact hv f hf

theorem OMA.solution : type_of% @OMA.S_mo_251956.main := by
  intro n hn G hGfin hcomm hfree
  classical
  haveI : Fintype G := Fintype.ofFinite G
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let V := Fin n → ℂ
  let L : G → Module.End ℂ V := fun g => Matrix.mulVecLin ((g : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ)
  have hL : ∀ g h : G, L g * L h = L h * L g := by
    intro g h
    have := congrArg (fun x : Matrix.GeneralLinearGroup (Fin n) ℂ =>
      (x : Matrix (Fin n) (Fin n) ℂ)) (hcomm g g.2 h h.2)
    simp only [Units.val_mul] at this
    change Matrix.mulVecLin _ ∘ₗ Matrix.mulVecLin _ = Matrix.mulVecLin _ ∘ₗ Matrix.mulVecLin _
    rw [← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul]
    exact congrArg _ this
  obtain ⟨v, -, hv0, hv⟩ := son18_common (Finset.univ.image L)
    (by
      intro f hf g hg
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hf
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hg
      exact hL a b) ⊤ (by
        intro h
        have : (Pi.single ⟨0, hn⟩ (1 : ℂ) : V) ∈ (⊤ : Submodule ℂ V) := trivial
        rw [h] at this
        have h2 := congrFun (show (Pi.single ⟨0, hn⟩ (1 : ℂ) : V) = 0 by simpa using this) ⟨0, hn⟩
        simp at h2) (fun _ _ _ _ => trivial)
  have hv' : ∀ g : G, ∃ μ : ℂ, ((g : Matrix.GeneralLinearGroup (Fin n) ℂ) :
      Matrix (Fin n) (Fin n) ℂ) *ᵥ v = μ • v := by
    intro g
    obtain ⟨μ, hμ⟩ := hv (L g) (Finset.mem_image_of_mem _ (Finset.mem_univ g))
    exact ⟨μ, hμ⟩
  choose μ hμ using hv'
  have uniq : ∀ (A : Matrix (Fin n) (Fin n) ℂ) (c d : ℂ), A *ᵥ v = c • v → A *ᵥ v = d • v → c = d := by
    intro A c d h1 h2
    have : (c - d) • v = 0 := by rw [sub_smul, ← h1, ← h2, sub_self]
    rcases smul_eq_zero.mp this with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h hv0
  let φ : G →* ℂ :=
    { toFun := μ
      map_one' := by
        refine uniq 1 _ _ (hμ 1) ?_
        simp
      map_mul' := by
        intro g h
        have e : ((g * h : G) : Matrix.GeneralLinearGroup (Fin n) ℂ) = (g : Matrix.GeneralLinearGroup (Fin n) ℂ) * h := rfl
        refine uniq _ _ _ (hμ (g * h)) ?_
        rw [e, Units.val_mul, ← Matrix.mulVec_mulVec, hμ h, Matrix.mulVec_smul, hμ g, smul_smul, mul_comm] }
  refine isCyclic_of_injective_ringHom φ ?_
  rw [injective_iff_map_eq_one]
  intro g hg
  by_contra hne
  have hg1 : ((g : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *ᵥ v = v := by
    have : μ g = 1 := hg
    rw [hμ g, this, one_smul]
  have hgne : (g : Matrix.GeneralLinearGroup (Fin n) ℂ) ≠ 1 := fun h => hne (Subtype.ext h)
  obtain ⟨u, hu⟩ := hfree g g.2 hgne
  have h0 : (((g : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1) *ᵥ v = 0 := by
    rw [Matrix.sub_mulVec, hg1, Matrix.one_mulVec, sub_self]
  apply hv0
  have : v = ((↑u⁻¹ : Matrix (Fin n) (Fin n) ℂ)) *ᵥ ((((g : Matrix.GeneralLinearGroup (Fin n) ℂ) :
      Matrix (Fin n) (Fin n) ℂ) - 1) *ᵥ v) := by
    rw [← hu, Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  rw [this, h0, Matrix.mulVec_zero]
