import OMAStatements.S_arxiv_2001_00904

-- Problem: Optimization of Mean-field Spin Glasses
-- Upstream: formal-conjectures statements/arxiv-2001.00904.lean:0 (declaration OMA.S_arxiv_2001_00904.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Set in
theorem OMA.solution : type_of% @OMA.S_arxiv_2001_00904.main := by
  intro γ hγ
  obtain ⟨U, hUdef⟩ : ∃ U : Set ℝ, U = {x ∈ Ico (0 : ℝ) 1 | 0 < γ x} := ⟨_, rfl⟩
  rw [← hUdef]
  have hUsub : U ⊆ Ico (0 : ℝ) 1 := by
    intro x hx; rw [hUdef] at hx; exact hx.1
  have hRU : ∀ y ∈ U, ∃ ε > 0, Ico y (y + ε) ⊆ U := by
    intro y hy
    have hy' := hy
    rw [hUdef] at hy'
    have h1 : ∀ᶠ z in nhdsWithin y (Ici y), 0 < γ z :=
      Filter.Tendsto.eventually_const_lt hy'.2 (hγ y hy'.1)
    obtain ⟨u, hu, hsub⟩ := (mem_nhdsGE_iff_exists_Ico_subset).1 h1
    have hy1 : y < 1 := hy'.1.2
    refine ⟨min (u - y) (1 - y), lt_min (by simpa using hu) (by linarith), ?_⟩
    intro z hz
    have hz1 : z < u := by
      have := hz.2; have := min_le_left (u - y) (1 - y); linarith
    have hz2 : z < 1 := by
      have := hz.2; have := min_le_right (u - y) (1 - y); linarith
    rw [hUdef]
    exact ⟨⟨by linarith [hy'.1.1, hz.1], hz2⟩, hsub ⟨hz.1, hz1⟩⟩
  have hR : ∀ y ∈ U, ∃ ε > 0, Ico y (y + ε) ⊆ ordConnectedComponent U y := by
    intro y hy
    obtain ⟨ε, hε, hsub⟩ := hRU y hy
    refine ⟨ε, hε, fun z hz => ?_⟩
    rw [mem_ordConnectedComponent, uIcc_of_le hz.1]
    intro w hw
    exact hsub ⟨hw.1, lt_of_le_of_lt hw.2 hz.2⟩
  have hbb : ∀ x, BddBelow (ordConnectedComponent U x) := fun x =>
    ⟨0, fun y hy => (hUsub (ordConnectedComponent_subset hy)).1⟩
  have hba : ∀ x, BddAbove (ordConnectedComponent U x) := fun x =>
    ⟨1, fun y hy => (hUsub (ordConnectedComponent_subset hy)).2.le⟩
  have hkey : ∀ x1 ∈ U, ∀ x2 ∈ U, x1 ≤ x2 →
      sInf (ordConnectedComponent U x1) = sInf (ordConnectedComponent U x2) →
      ordConnectedComponent U x1 = ordConnectedComponent U x2 := by
    intro x1 h1 x2 h2 hle heq
    by_contra hne
    have hx2 : x2 ∉ ordConnectedComponent U x1 := by
      intro h
      exact hne (ordConnectedComponent_eq (mem_ordConnectedComponent.1 h))
    rw [mem_ordConnectedComponent] at hx2
    obtain ⟨z, hz, hzU⟩ := not_subset.1 hx2
    rw [uIcc_of_le hle] at hz
    have hlt : ∀ y ∈ ordConnectedComponent U x2, z < y := by
      intro y hy
      by_contra hyz
      replace hyz := not_lt.1 hyz
      apply hzU
      have := mem_ordConnectedComponent.1 hy
      apply this
      rw [uIcc_comm, uIcc_of_le (hyz.trans hz.2)]
      exact ⟨hyz, hz.2⟩
    have h3 : z ≤ sInf (ordConnectedComponent U x2) :=
      le_csInf ⟨x2, self_mem_ordConnectedComponent.2 h2⟩ (fun y hy => (hlt y hy).le)
    have h4 : sInf (ordConnectedComponent U x1) ≤ x1 :=
      csInf_le (hbb x1) (self_mem_ordConnectedComponent.2 h1)
    have : z = x1 := by linarith [hz.1]
    exact hzU (this ▸ h1)
  have hU : ∀ x1 ∈ U, ∀ x2 ∈ U,
      sInf (ordConnectedComponent U x1) = sInf (ordConnectedComponent U x2) →
      ordConnectedComponent U x1 = ordConnectedComponent U x2 := by
    intro x1 h1 x2 h2 heq
    rcases le_total x1 x2 with h | h
    · exact hkey x1 h1 x2 h2 h heq
    · exact (hkey x2 h2 x1 h1 h heq.symm).symm
  have hS : ∀ x ∈ U, sInf (ordConnectedComponent U x) < sSup (ordConnectedComponent U x) ∧
      (ordConnectedComponent U x = Ioo (sInf (ordConnectedComponent U x)) (sSup (ordConnectedComponent U x)) ∨
       ordConnectedComponent U x = Ico (sInf (ordConnectedComponent U x)) (sSup (ordConnectedComponent U x))) := by
    intro x hx
    have hxS : x ∈ ordConnectedComponent U x := self_mem_ordConnectedComponent.2 hx
    obtain ⟨ε, hε, hsub⟩ := hR x hx
    have hlt : sInf (ordConnectedComponent U x) < sSup (ordConnectedComponent U x) := by
      have h1 : x + ε / 2 ≤ sSup (ordConnectedComponent U x) :=
        le_csSup (hba x) (hsub ⟨by linarith, by linarith⟩)
      have h2 : sInf (ordConnectedComponent U x) ≤ x := csInf_le (hbb x) hxS
      linarith
    have hIoo : Ioo (sInf (ordConnectedComponent U x)) (sSup (ordConnectedComponent U x)) ⊆
        ordConnectedComponent U x := by
      intro y hy
      obtain ⟨s1, hs1, hs1y⟩ := exists_lt_of_csInf_lt ⟨x, hxS⟩ hy.1
      obtain ⟨s2, hs2, hs2y⟩ := exists_lt_of_lt_csSup ⟨x, hxS⟩ hy.2
      exact (OrdConnected.out inferInstance hs1 hs2) ⟨hs1y.le, hs2y.le⟩
    have hbS : sSup (ordConnectedComponent U x) ∉ ordConnectedComponent U x := by
      intro hb
      have hbU := ordConnectedComponent_subset hb
      obtain ⟨ε', hε', hsub'⟩ := hR _ hbU
      have h1 := mem_ordConnectedComponent_trans hb (hsub' (⟨by linarith, by linarith⟩ : sSup (ordConnectedComponent U x) + ε' / 2 ∈ Ico (sSup (ordConnectedComponent U x)) (sSup (ordConnectedComponent U x) + ε')))
      have := le_csSup (hba x) h1
      linarith
    refine ⟨hlt, ?_⟩
    by_cases ha : sInf (ordConnectedComponent U x) ∈ ordConnectedComponent U x
    · right
      ext y
      constructor
      · intro hy
        exact ⟨csInf_le (hbb x) hy, lt_of_le_of_ne (le_csSup (hba x) hy) (fun h => hbS (h ▸ hy))⟩
      · intro hy
        rcases eq_or_lt_of_le hy.1 with h | h
        · exact h ▸ ha
        · exact hIoo ⟨h, hy.2⟩
    · left
      ext y
      constructor
      · intro hy
        exact ⟨lt_of_le_of_ne (csInf_le (hbb x) hy) (fun h => ha (h ▸ hy)),
          lt_of_le_of_ne (le_csSup (hba x) hy) (fun h => hbS (h ▸ hy))⟩
      · exact fun hy => hIoo hy
  classical
  let A : Set ℝ := {r | ∃ x ∈ U, sInf (ordConnectedComponent U x) = r}
  let rep : ℝ → ℝ := fun r => if h : ∃ x ∈ U, sInf (ordConnectedComponent U x) = r then h.choose else 0
  have hrep : ∀ r ∈ A, rep r ∈ U ∧ sInf (ordConnectedComponent U (rep r)) = r := by
    intro r hr
    have : rep r = hr.choose := dif_pos hr
    rw [this]
    exact hr.choose_spec
  have hdisj : ∀ r ∈ A, ∀ r' ∈ A, r ≠ r' →
      Disjoint (ordConnectedComponent U (rep r)) (ordConnectedComponent U (rep r')) := by
    intro r hr r' hr' hne
    rw [Set.disjoint_left]
    intro z h1 h2
    apply hne
    have e1 := ordConnectedComponent_eq (mem_ordConnectedComponent.1 h1)
    have e2 := ordConnectedComponent_eq (mem_ordConnectedComponent.1 h2)
    rw [← (hrep r hr).2, ← (hrep r' hr').2, e1, e2]
  have hAc : A.Countable := by
    refine Set.PairwiseDisjoint.countable_of_Ioo
      (y := fun r => sSup (ordConnectedComponent U (rep r))) ?_ ?_
    · intro r hr r' hr' hne
      refine Disjoint.mono ?_ ?_ (hdisj r hr r' hr' hne)
      · have := (hS _ (hrep r hr).1).2
        have h0 := (hrep r hr).2
        intro y hy
        have hI : y ∈ Ioo (sInf (ordConnectedComponent U (rep r))) (sSup (ordConnectedComponent U (rep r))) := by
          rw [h0]; exact hy
        rcases this with h | h
        · rw [h]; exact hI
        · rw [h]; exact ⟨hI.1.le, hI.2⟩
      · have := (hS _ (hrep r' hr').1).2
        have h0 := (hrep r' hr').2
        intro y hy
        have hI : y ∈ Ioo (sInf (ordConnectedComponent U (rep r'))) (sSup (ordConnectedComponent U (rep r'))) := by
          rw [h0]; exact hy
        rcases this with h | h
        · rw [h]; exact hI
        · rw [h]; exact ⟨hI.1.le, hI.2⟩
    · intro r hr
      have := (hS _ (hrep r hr).1).1
      rwa [(hrep r hr).2] at this
  refine ⟨A, hAc.to_subtype, fun r => ordConnectedComponent U (rep r.1), ?_, ?_, ?_⟩
  · intro i j hij
    exact hdisj i.1 i.2 j.1 j.2 (fun h => hij (Subtype.ext h))
  · intro i
    obtain ⟨hlt, hsh⟩ := hS _ (hrep i.1 i.2).1
    exact ⟨_, _, hlt, hsh⟩
  · ext x
    simp only [mem_iUnion]
    constructor
    · intro hx
      refine ⟨⟨sInf (ordConnectedComponent U x), x, hx, rfl⟩, ?_⟩
      have hr : sInf (ordConnectedComponent U x) ∈ A := ⟨x, hx, rfl⟩
      have := hU _ (hrep _ hr).1 x hx (hrep _ hr).2
      show x ∈ ordConnectedComponent U (rep (sInf (ordConnectedComponent U x)))
      rw [this]
      exact self_mem_ordConnectedComponent.2 hx
    · rintro ⟨i, hi⟩
      exact ordConnectedComponent_subset hi


