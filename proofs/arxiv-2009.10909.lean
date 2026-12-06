import OMAStatements.S_arxiv_2009_10909
import Mathlib

open Module OMA.S_arxiv_2009_10909

namespace Son68

lemma schur {U W : Type*} [AddCommGroup U] [AddCommGroup W] [Module ℂ U] [Module ℂ W]
    [FiniteDimensional ℂ U] [FiniteDimensional ℂ W]
    (a : Fin 2 → U →ₗ[ℂ] W) (b : Fin 2 → W →ₗ[ℂ] U) (c : End ℂ U) (d : End ℂ W) (s t : ℝ)
    (hst : Stable a b c d s t) (X : End ℂ U) (Y : End ℂ W)
    (hXa : ∀ i x, Y (a i x) = a i (X x)) (hXb : ∀ j y, X (b j y) = b j (Y y))
    (hXc : ∀ x, X (c x) = c (X x)) (hYd : ∀ y, Y (d y) = d (Y y))
    (hne : Nontrivial U ∨ Nontrivial W) : ∃ μ : ℂ, X = μ • 1 ∧ Y = μ • 1 := by
  have hex : ∃ μ : ℂ, LinearMap.ker (X - μ • (1 : End ℂ U)) ≠ ⊥ ∨ LinearMap.ker (Y - μ • (1 : End ℂ W)) ≠ ⊥ := by
    rcases hne with h | h
    · obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue X
      obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
      refine ⟨μ, Or.inl ((Submodule.ne_bot_iff _).mpr ⟨v, ?_, hv.2⟩)⟩
      have := Module.End.mem_eigenspace_iff.mp hv.1
      simp [sub_eq_zero, this]
    · obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue Y
      obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
      refine ⟨μ, Or.inr ((Submodule.ne_bot_iff _).mpr ⟨v, ?_, hv.2⟩)⟩
      have := Module.End.mem_eigenspace_iff.mp hv.1
      simp [sub_eq_zero, this]
  obtain ⟨μ, hμ⟩ := hex
  set X' : End ℂ U := X - μ • (1 : End ℂ U) with hX'
  set Y' : End ℂ W := Y - μ • (1 : End ℂ W) with hY'
  have hX'x : ∀ x, X' x = X x - μ • x := by intro x; simp [hX']
  have hY'y : ∀ y, Y' y = Y y - μ • y := by intro y; simp [hY']
  by_cases hall : LinearMap.ker X' = ⊤ ∧ LinearMap.ker Y' = ⊤
  · refine ⟨μ, ?_, ?_⟩
    · ext x
      have := LinearMap.ker_eq_top.mp hall.1
      have h := congrArg (fun f => f x) this
      simp only [hX'x, LinearMap.zero_apply] at h
      simp [sub_eq_zero.mp h]
    · ext y
      have := LinearMap.ker_eq_top.mp hall.2
      have h := congrArg (fun f => f y) this
      simp only [hY'y, LinearMap.zero_apply] at h
      simp [sub_eq_zero.mp h]
  · exfalso
    have hk := hst.2 (LinearMap.ker X') (LinearMap.ker Y')
      (by
        intro i x hx
        simp only [LinearMap.mem_ker, hX'x, hY'y] at hx ⊢
        rw [hXa, sub_eq_zero.mp hx, map_smul, sub_self])
      (by
        intro i y hy
        simp only [LinearMap.mem_ker, hX'x, hY'y] at hy ⊢
        rw [hXb, sub_eq_zero.mp hy, map_smul, sub_self])
      (by
        intro x hx
        simp only [LinearMap.mem_ker, hX'x] at hx ⊢
        rw [hXc, sub_eq_zero.mp hx, map_smul, sub_self])
      (by
        intro y hy
        simp only [LinearMap.mem_ker, hY'y] at hy ⊢
        rw [hYd, sub_eq_zero.mp hy, map_smul, sub_self])
      hμ
      (by
        by_contra hcon
        push Not at hcon
        exact hall hcon)
    have hr := hst.2 (LinearMap.range X') (LinearMap.range Y')
      (by
        rintro i x ⟨z, rfl⟩
        refine ⟨a i z, ?_⟩
        simp only [hX'x, hY'y, hXa, map_sub, map_smul])
      (by
        rintro i y ⟨z, rfl⟩
        refine ⟨b i z, ?_⟩
        simp only [hX'x, hY'y, hXb, map_sub, map_smul])
      (by
        rintro x ⟨z, rfl⟩
        refine ⟨c z, ?_⟩
        simp only [hX'x, hXc, map_sub, map_smul])
      (by
        rintro y ⟨z, rfl⟩
        refine ⟨d z, ?_⟩
        simp only [hY'y, hYd, map_sub, map_smul])
      (by
        by_contra hcon
        push Not at hcon
        apply hall
        constructor
        · rw [LinearMap.ker_eq_top]; exact LinearMap.range_eq_bot.mp hcon.1
        · rw [LinearMap.ker_eq_top]; exact LinearMap.range_eq_bot.mp hcon.2)
      (by
        by_contra hcon
        push Not at hcon
        have h1 : Function.Surjective X' := LinearMap.range_eq_top.mp hcon.1
        have h2 : Function.Surjective Y' := LinearMap.range_eq_top.mp hcon.2
        have h1' := LinearMap.injective_iff_surjective.mpr h1
        have h2' := LinearMap.injective_iff_surjective.mpr h2
        rw [← LinearMap.ker_eq_bot] at h1' h2'
        rcases hμ with h | h
        · exact h h1'
        · exact h h2')
    have e1 := LinearMap.finrank_range_add_finrank_ker X'
    have e2 := LinearMap.finrank_range_add_finrank_ker Y'
    have e1' : (finrank ℂ (LinearMap.range X') : ℝ) + finrank ℂ (LinearMap.ker X') = finrank ℂ U := by
      exact_mod_cast e1
    have e2' : (finrank ℂ (LinearMap.range Y') : ℝ) + finrank ℂ (LinearMap.ker Y') = finrank ℂ W := by
      exact_mod_cast e2
    have h3 : (s * (finrank ℂ (LinearMap.range X') : ℝ) + t * (finrank ℂ (LinearMap.range Y') : ℝ)) +
        (s * (finrank ℂ (LinearMap.ker X') : ℝ) + t * (finrank ℂ (LinearMap.ker Y') : ℝ)) =
        s * finrank ℂ U + t * finrank ℂ W := by
      rw [← e1', ← e2']; ring
    have := hst.1
    linarith

end Son68
namespace Son68

theorem mainpf : ∀ {U W : Type*} [AddCommGroup U] [AddCommGroup W]
    [Module ℂ U] [Module ℂ W] [FiniteDimensional ℂ U] [FiniteDimensional ℂ W]
    (a : Fin 2 → U →ₗ[ℂ] W) (b : Fin 2 → W →ₗ[ℂ] U)
    (c : End ℂ U) (d : End ℂ W) (s t : ℝ)
    (aba : ∀ i j j' x, a i (b j (a j' x)) = a j' (b j (a i x)))
    (bab : ∀ i j j' y, b i (a j (b j' y)) = b j' (a j (b i y)))
    (ca : ∀ i x, d (a i x) = a i (c x))
    (db : ∀ j y, c (b j y) = b j (d y)),
    Stable a b c d s t →
    (finrank ℂ U = 1 ∧ finrank ℂ W = 1) ∨ a = 0 ∨ b = 0 := by
  intro U W _ _ _ _ _ _ a b c d s t aba bab ca db hst
  by_contra hcon
  push Not at hcon
  obtain ⟨hdim, ha, hb⟩ := hcon
  have hU : Nontrivial U := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact ha (funext fun i => LinearMap.ext fun x => by simp [Subsingleton.elim x 0])
  have hW : Nontrivial W := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hb (funext fun i => LinearMap.ext fun x => by simp [Subsingleton.elim x 0])
  have hS : ∀ i j, ∃ μ : ℂ, (∀ x, b j (a i x) = μ • x) ∧ (∀ y, a i (b j y) = μ • y) := by
    intro i j
    obtain ⟨μ, h1, h2⟩ := schur a b c d s t hst (b j ∘ₗ a i) (a i ∘ₗ b j)
      (fun k x => by simp only [LinearMap.comp_apply]; exact aba i j k x)
      (fun k y => by simp only [LinearMap.comp_apply]; exact (bab j i k y))
      (fun x => by simp only [LinearMap.comp_apply]; rw [← ca, db])
      (fun y => by simp only [LinearMap.comp_apply]; rw [← db j y]; exact (ca i _).symm)
      (Or.inl hU)
    refine ⟨μ, fun x => ?_, fun y => ?_⟩
    · have := congrArg (fun f => f x) h1
      simpa using this
    · have := congrArg (fun f => f y) h2
      simpa using this
  choose μ hμ1 hμ2 using hS
  have hdpos : 0 < (finrank ℂ U : ℝ) := by exact_mod_cast Module.finrank_pos
  have hdposW : 0 < (finrank ℂ W : ℝ) := by exact_mod_cast Module.finrank_pos
  by_cases hnz : ∃ i j, μ i j ≠ 0
  · obtain ⟨i, j, hij⟩ := hnz
    -- a i is an isomorphism
    have hinj : Function.Injective (a i) := by
      intro x y hxy
      have h1 : μ i j • x = μ i j • y := by rw [← hμ1 i j x, ← hμ1 i j y, hxy]
      exact smul_right_injective U hij h1
    have hsurj : Function.Surjective (a i) := by
      intro y
      refine ⟨(μ i j)⁻¹ • b j y, ?_⟩
      rw [map_smul, hμ2, smul_smul, inv_mul_cancel₀ hij, one_smul]
    have hrank : finrank ℂ U = finrank ℂ W :=
      LinearEquiv.finrank_eq (LinearEquiv.ofBijective (a i) ⟨hinj, hsurj⟩)
    have hst0 : s + t = 0 := by
      have := hst.1
      rw [hrank] at this
      have h2 : (s + t) * (finrank ℂ W : ℝ) = 0 := by linarith
      rcases mul_eq_zero.mp h2 with h | h
      · exact h
      · exact absurd h hdposW.ne'
    obtain ⟨l, hc, hd⟩ := schur a b c d s t hst c d
      (fun k x => ca k x) (fun k y => db k y) (fun x => rfl) (fun y => rfl) (Or.inl hU)
    -- the other index
    set i' : Fin 2 := if i = 0 then 1 else 0 with hi'
    have hcover : ∀ k : Fin 2, k = i ∨ k = i' := by
      intro k; fin_cases i <;> fin_cases k <;> simp [hi']
    set M : End ℂ U := (μ i j)⁻¹ • (b j ∘ₗ a i') with hM
    obtain ⟨ν, hν⟩ := Module.End.exists_eigenvalue M
    obtain ⟨u, hu⟩ := hν.exists_hasEigenvector
    have hu0 : u ≠ 0 := hu.2
    have hMu : M u = ν • u := Module.End.mem_eigenspace_iff.mp hu.1
    have hai' : a i' u = ν • a i u := by
      have h1 : a i (M u) = a i' u := by
        simp only [hM, LinearMap.smul_apply, LinearMap.comp_apply, map_smul, hμ2, smul_smul,
          inv_mul_cancel₀ hij, one_smul]
      rw [← h1, hMu, map_smul]
    have hau0 : a i u ≠ 0 := by
      intro h; exact hu0 (hinj (by rw [h, map_zero]))
    have hk := hst.2 (Submodule.span ℂ {u}) (Submodule.span ℂ {a i u})
      (by
        intro k x hx
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
        rcases hcover k with rfl | rfl
        · rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
        · rw [map_smul, hai', smul_smul, mul_comm, ← smul_smul]
          exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
      (by
        intro k y hy
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
        rw [map_smul, hμ1]
        exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
      (by
        intro x hx
        rw [hc]; simp only [LinearMap.smul_apply, Module.End.one_apply]
        exact Submodule.smul_mem _ _ hx)
      (by
        intro y hy
        rw [hd]; simp only [LinearMap.smul_apply, Module.End.one_apply]
        exact Submodule.smul_mem _ _ hy)
      (Or.inl (by rw [Ne, Submodule.span_singleton_eq_bot]; exact hu0))
      (by
        by_contra hh
        push Not at hh
        exact hdim (by rw [← finrank_top ℂ U, ← hh.1, finrank_span_singleton hu0])
          (by rw [← finrank_top ℂ W, ← hh.2, finrank_span_singleton hau0]))
    rw [finrank_span_singleton hu0, finrank_span_singleton hau0] at hk
    push_cast at hk
    linarith
  · push Not at hnz
    have h0a : ∀ i j x, b j (a i x) = 0 := by
      intro i j x; rw [hμ1, hnz, zero_smul]
    have h0b : ∀ i j y, a i (b j y) = 0 := by
      intro i j y; rw [hμ2, hnz, zero_smul]
    obtain ⟨c0, hc0⟩ := schur a b c d s t hst c d
      (fun k x => ca k x) (fun k y => db k y) (fun x => rfl) (fun y => rfl) (Or.inl hU)
    -- P1 = joint range of b
    set P1 : Submodule ℂ U := ⨆ j, LinearMap.range (b j) with hP1
    set Q1 : Submodule ℂ W := ⨆ i, LinearMap.range (a i) with hQ1
    have hP1ne : P1 ≠ ⊥ := by
      intro h
      apply hb
      funext j
      ext y
      have : b j y ∈ P1 := (le_iSup (fun j => LinearMap.range (b j)) j) ⟨y, rfl⟩
      rw [h] at this
      simpa using this
    have hQ1ne : Q1 ≠ ⊥ := by
      intro h
      apply ha
      funext i
      ext y
      have : a i y ∈ Q1 := (le_iSup (fun i => LinearMap.range (a i)) i) ⟨y, rfl⟩
      rw [h] at this
      simpa using this
    have hP1ker : ∀ i, P1 ≤ LinearMap.ker (a i) := by
      intro i
      refine iSup_le fun j => ?_
      rintro _ ⟨y, rfl⟩
      simp [h0b]
    have hQ1ker : ∀ j, Q1 ≤ LinearMap.ker (b j) := by
      intro j
      refine iSup_le fun i => ?_
      rintro _ ⟨y, rfl⟩
      simp [h0a]
    have hk1 := hst.2 P1 ⊥
      (by intro i x hx; have := hP1ker i hx; simpa using this)
      (by intro i y hy; rw [Submodule.mem_bot] at hy; subst hy; simp)
      (by
        intro x hx
        have : P1 ≤ P1.comap c := by
          refine iSup_le fun j => ?_
          rintro _ ⟨y, rfl⟩
          rw [Submodule.mem_comap, db]
          exact (le_iSup (fun j => LinearMap.range (b j)) j) ⟨_, rfl⟩
        exact this hx)
      (by intro y hy; rw [Submodule.mem_bot] at hy; subst hy; simp)
      (Or.inl hP1ne)
      (Or.inr bot_ne_top)
    have hk2 := hst.2 ⊥ Q1
      (by intro i x hx; rw [Submodule.mem_bot] at hx; subst hx; simp)
      (by intro i y hy; have := hQ1ker i hy; simpa using this)
      (by intro x hx; rw [Submodule.mem_bot] at hx; subst hx; simp)
      (by
        intro y hy
        have : Q1 ≤ Q1.comap d := by
          refine iSup_le fun i => ?_
          rintro _ ⟨x, rfl⟩
          rw [Submodule.mem_comap, ca]
          exact (le_iSup (fun i => LinearMap.range (a i)) i) ⟨_, rfl⟩
        exact this hy)
      (Or.inr hQ1ne)
      (Or.inl bot_ne_top)
    rw [finrank_bot] at hk1 hk2
    push_cast at hk1 hk2
    have hs : s < 0 := by
      by_contra h
      push Not at h
      have : 0 ≤ s * (finrank ℂ P1 : ℝ) := mul_nonneg h (Nat.cast_nonneg _)
      linarith
    have ht : t < 0 := by
      by_contra h
      push Not at h
      have : 0 ≤ t * (finrank ℂ Q1 : ℝ) := mul_nonneg h (Nat.cast_nonneg _)
      linarith
    have := hst.1
    nlinarith

end Son68

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_10909.main := @Son68.mainpf
