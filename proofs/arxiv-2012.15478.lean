import OMAStatements.S_arxiv_2012_15478

-- Problem: N-quandles of links
-- Upstream: formal-conjectures statements/arxiv-2012.15478.lean:0 (declaration OMA.S_arxiv_2012_15478.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_arxiv_2012_15478 in
lemma OMA.fab_hit {Q : Type} [Rack Q] (u v : Q) (n : ℕ) : ∀ x : Q,
    exIter u v n x = ((Rack.act' v * Rack.act' u) ^ n) x := by
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    have h1 : exIter u v (n + 1) x = exIter u v n (ex (ex x u) v) := by
      unfold exIter
      rw [Function.iterate_succ_apply]
    rw [h1, ih, pow_succ]
    rfl

lemma OMA.fab_conjpow {Q : Type} [Rack Q] (g : Equiv.Perm Q)
    (hg : ∀ x, Rack.act' (g x) = g * Rack.act' x * g⁻¹) (n : ℕ) :
    ∀ x, Rack.act' ((g ^ n) x) = g ^ n * Rack.act' x * (g ^ n)⁻¹ := by
  induction n with
  | zero => intro x; simp
  | succ n ih =>
    intro x
    rw [pow_succ, Equiv.Perm.mul_apply, ih, hg]
    simp [mul_assoc]

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_15478.main := by
  intro Q _ a b c t hA hB h3 h4 h5
  rw [OMA.fab_hit] at h4 h5
  rw [OMA.fab_hit, OMA.fab_hit]
  have hAA : Rack.act' a * Rack.act' a = 1 := Equiv.ext hA
  have hBB : Rack.act' b * Rack.act' b = 1 := Equiv.ext hB
  generalize hAd : Rack.act' a = A at *
  generalize hBd : Rack.act' b = B at *
  generalize hCd : Rack.act' c = C at *
  have hBA : B * A = (A * B)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    calc A * B * (B * A) = A * (B * B) * A := by simp [mul_assoc]
      _ = 1 := by rw [hBB, mul_one, hAA]
  rw [hBA, inv_pow] at h5
  generalize hW : (A * B) ^ t = W at *
  have hconj1 : ∀ x, Rack.act' ((B * A) x) = (B * A) * Rack.act' x * (B * A)⁻¹ := by
    intro x
    have e1 : (B * A) x = Shelf.act b (Shelf.act a x) := by rw [← hAd, ← hBd]; rfl
    rw [e1, Rack.ad_conj, Rack.ad_conj, hAd, hBd]
    simp [mul_assoc]
  have hconjW : ∀ x, Rack.act' (W⁻¹ x) = W⁻¹ * Rack.act' x * W := by
    intro x
    have := OMA.fab_conjpow (B * A) hconj1 t x
    rw [hBA, inv_pow, hW, inv_inv] at this
    exact this
  have h3' : (B * A) c = c := by rw [← hAd, ← hBd]; exact h3
  have hc : Commute (B * A) C := by
    have := hconj1 c
    rw [h3', hCd] at this
    have h2 : C * (B * A) = B * A * C := by
      rw [eq_mul_inv_iff_mul_eq] at this; exact this
    exact h2.symm
  have hcW' : Commute W⁻¹ C := by
    have := hc.pow_left t
    rw [hBA, inv_pow, hW] at this
    exact this
  have hcW : Commute W C := by
    have := hcW'.inv_left
    rwa [inv_inv] at this
  have h4' : C (B (W a)) = b := by rw [← hCd, ← hBd]; exact h4
  have h5' : C (W⁻¹ b) = a := by rw [← hCd]; exact h5
  have hAeq : A = C * (W⁻¹ * B * W) * C⁻¹ := by
    have e : a = Shelf.act c (W⁻¹ b) := by rw [← h5', ← hCd]; rfl
    rw [← hAd, e, Rack.ad_conj, hconjW, hCd, hBd]
  have ap : ∀ {f g : Equiv.Perm Q}, f = g → ∀ y, f y = g y := fun h y => by rw [h]
  -- G4
  have g4 : C (B (C b)) = b := by
    have e : C * B * C = C * B * W * C * W⁻¹ := by
      have : W * C * W⁻¹ = C := by rw [hcW.eq]; simp
      calc C * B * C = C * B * (W * C * W⁻¹) := by rw [this]
        _ = C * B * W * C * W⁻¹ := by simp [mul_assoc]
    have := ap e b
    simp only [Equiv.Perm.mul_apply] at this
    rw [this, h5', h4']
  have g3 : C (A (C a)) = a := by
    have e3 : C * A * C = C * (W⁻¹ * (C * (B * W))) := by
      rw [hAeq, ← mul_assoc W⁻¹ C, hcW'.eq]; simp [mul_assoc]
    have := ap e3 a
    simp only [Equiv.Perm.mul_apply] at this
    rw [this, h4', h5']
  have hWa : W a = C b := by
    apply B.injective
    apply C.injective
    rw [h4', g4]
  have g2 : C⁻¹ (W a) = b := by rw [hWa]; simp
  have g1 : W (C⁻¹ a) = b := by
    have e : W * C⁻¹ = C⁻¹ * W := (hcW.inv_right).eq
    have := ap e a
    simp only [Equiv.Perm.mul_apply] at this
    rw [this, g2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hCd] at g1; exact g1
  · rw [← hCd] at g2; exact g2
  · rw [← hCd, ← hAd] at g3; exact g3
  · rw [← hCd, ← hBd] at g4; exact g4
