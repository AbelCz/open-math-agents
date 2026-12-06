import OMAStatements.S_arxiv_2211_00438

-- Problem: Multivariable ($\varphi$,$\mathcal{O}_K^\times$)-modules and local-global compatibility
-- Upstream: formal-conjectures statements/arxiv-2211.00438.lean:0 (declaration OMA.S_arxiv_2211_00438.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_2211_00438.main := by
  intro G Q D _ _ _ _ _ π φG φ hsurj hφ hne hdec
  classical
  obtain ⟨r0⟩ := hne
  have hex : ∀ x : D, ∃ c : Q → D, (∑ q, r0.val q • φ (c q)) = x := fun x => (hdec r0 x).exists
  choose coef hcoef using hex
  have huniq : ∀ (x : D) (c : Q → D), (∑ q, r0.val q • φ (c q)) = x → c = coef x :=
    fun x c hc => (hdec r0 x).unique hc (hcoef x)
  have hadd : ∀ x y : D, coef (x + y) = coef x + coef y := by
    intro x y
    symm
    apply huniq
    simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib, hcoef x, hcoef y]
  let ψ0 : D →+ D := AddMonoidHom.mk' (fun x => coef x 1) (fun x y => by simp [hadd])
  have hψ0 : ∀ x, ψ0 x = coef x 1 := fun x => rfl
  have hone : r0.val 1 = 1 := r0.2.2
  have hpi : ∀ q, π (r0.val q) = q := r0.2.1
  -- single decomposition
  have hsingle : ∀ (q : Q) (y : D), (∑ q', r0.val q' • φ ((Pi.single q y : Q → D) q')) = r0.val q • φ y := by
    intro q y
    rw [Finset.sum_eq_single q]
    · simp
    · intro q' _ hq'
      simp [Pi.single_eq_of_ne hq']
    · intro h; exact absurd (Finset.mem_univ q) h
  have Kφ : ∀ x, ψ0 (φ x) = x := by
    intro x
    have := huniq (φ x) (Pi.single 1 x) (by rw [hsingle, hone, one_smul])
    rw [hψ0, ← this]
    simp
  have K2 : ∀ g x, π g ≠ 1 → ψ0 (g • φ x) = 0 := by
    intro g x hg
    have hh : π ((r0.val (π g))⁻¹ * g) = 1 := by
      rw [map_mul, map_inv, hpi]; simp
    obtain ⟨h', hh'⟩ := hsurj _ hh
    have hgeq : g • φ x = r0.val (π g) • φ (h' • x) := by
      rw [hφ, hh']
      rw [← mul_smul, mul_inv_cancel_left]
    have := huniq (g • φ x) (Pi.single (π g) (h' • x)) (by rw [hsingle, hgeq])
    rw [hψ0, ← this]
    simp [Pi.single_eq_of_ne (Ne.symm hg)]
  have K3 : ∀ (r : OMA.S_arxiv_2211_00438.Transversal π) (x : D),
      (∑ q, r.val q • φ (ψ0 ((r.val q)⁻¹ • x))) = x := by
    intro r x
    obtain ⟨c, hc⟩ := (hdec r x).exists
    have hq : ∀ q, ψ0 ((r.val q)⁻¹ • x) = c q := by
      intro q
      have e1 : (r.val q)⁻¹ • x = ∑ q', ((r.val q)⁻¹ * r.val q') • φ (c q') := by
        conv_lhs => rw [← hc]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl (fun q' _ => ?_)
        rw [mul_smul]
      rw [e1, map_sum, Finset.sum_eq_single q]
      · simp [Kφ]
      · intro q' _ hq'
        apply K2
        rw [map_mul, map_inv, r.2.1, r.2.1]
        intro h
        apply hq'
        have := congrArg (fun z => q * z) h
        simpa using this
      · intro h; exact absurd (Finset.mem_univ q) h
    simp only [hq]
    exact hc
  have K4 : ∀ (aG : G ≃* G) (a : D ≃+ D), (∀ g, π (aG g) = 1 ↔ π g = 1) →
      (∀ g x, a (g • x) = aG g • a x) → (∀ x, a (φ x) = φ (a x)) → ∀ x, ψ0 (a x) = a (ψ0 x) := by
    intro aG a hπ hact hcomm x
    have e1 : a x = ∑ q, aG (r0.val q) • φ (a (coef x q)) := by
      conv_lhs => rw [← hcoef x]
      rw [map_sum]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      rw [hact, hcomm]
    rw [e1, map_sum, Finset.sum_eq_single 1]
    · rw [hone, map_one, one_smul, Kφ, hψ0]
    · intro q _ hq
      apply K2
      intro h
      apply hq
      have := (hπ _).1 h
      rw [hpi] at this
      exact this
    · intro h; exact absurd (Finset.mem_univ 1) h
  refine ⟨ψ0, ⟨Kφ, K2, K3, K4⟩, ?_⟩
  rintro ψ' ⟨_, _, h3, _⟩
  ext x
  have := huniq x (fun q => ψ' ((r0.val q)⁻¹ • x)) (h3 r0 x)
  have h1 := congrFun this 1
  simp only [hone, inv_one, one_smul] at h1
  rw [hψ0, ← h1]


