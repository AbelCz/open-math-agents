import OMAStatements.S_mo_374627

-- Problem: mo-374627
-- Upstream: formal-conjectures statements/mo-374627.lean:0 (declaration OMA.S_mo_374627.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- A dense open U contains the isolated points 0 and 1. Under a dense embedding into a T1 space K
-- the image of 0 is an isolated point of K, hence clopen, so a connected K is a single point,
-- contradicting injectivity.

theorem OMA.solution : type_of% @OMA.S_mo_374627.main := by
  rintro ⟨U, hUo, hUd, K, tK, t2, cK, conn, e, he, hd⟩
  have hopen : ∀ n : ℕ, IsOpen ({(n : OnePoint ℕ)} : Set (OnePoint ℕ)) := by
    intro n
    have h := OnePoint.isOpenEmbedding_coe.isOpenMap ({n} : Set ℕ) (isOpen_discrete _)
    simpa using h
  have hmem : ∀ n : ℕ, (n : OnePoint ℕ) ∈ U := by
    intro n
    obtain ⟨x, hx1, hx2⟩ := hUd.inter_open_nonempty _ (hopen n) ⟨_, rfl⟩
    rw [Set.mem_singleton_iff] at hx1
    rw [← hx1]
    exact hx2
  let u0 : U := ⟨((0 : ℕ) : OnePoint ℕ), hmem 0⟩
  let u1 : U := ⟨((1 : ℕ) : OnePoint ℕ), hmem 1⟩
  have hne : u1 ≠ u0 := by
    intro h
    have h' := congrArg Subtype.val h
    have h2 : ((1 : ℕ) : OnePoint ℕ) = ((0 : ℕ) : OnePoint ℕ) := h'
    rw [OnePoint.coe_eq_coe] at h2
    exact one_ne_zero h2
  have hu0 : IsOpen ({u0} : Set U) := by
    have h := (hopen 0).preimage (continuous_subtype_val : Continuous (Subtype.val : U → OnePoint ℕ))
    have h2 : (Subtype.val : U → OnePoint ℕ) ⁻¹' {((0 : ℕ) : OnePoint ℕ)} = {u0} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro hx
        exact Subtype.ext hx
      · intro hx
        rw [hx]
    rw [h2] at h
    exact h
  obtain ⟨V, hVo, hV⟩ := he.isInducing.isOpen_iff.mp hu0
  have hV0 : e u0 ∈ V := by
    have : u0 ∈ e ⁻¹' V := by rw [hV]; rfl
    exact this
  have hVeq : V = {e u0} := by
    apply Set.eq_singleton_iff_unique_mem.mpr
    refine ⟨hV0, ?_⟩
    intro y hy
    by_contra hyne
    have hW : IsOpen (V ∩ {e u0}ᶜ) := hVo.inter isClosed_singleton.isOpen_compl
    obtain ⟨z, hz, u, rfl⟩ :=
      Dense.inter_open_nonempty (s := Set.range e) hd _ hW ⟨y, hy, hyne⟩
    have hu : u ∈ e ⁻¹' V := hz.1
    rw [hV] at hu
    rw [Set.mem_singleton_iff] at hu
    exact hz.2 (by rw [hu]; rfl)
  have hclopen : IsClopen ({e u0} : Set K) := ⟨isClosed_singleton, hVeq ▸ hVo⟩
  rcases isClopen_iff.mp hclopen with h | h
  · exact (Set.singleton_ne_empty _) h
  · have h1 : e u1 ∈ ({e u0} : Set K) := by rw [h]; exact Set.mem_univ _
    rw [Set.mem_singleton_iff] at h1
    exact hne (he.injective h1)
