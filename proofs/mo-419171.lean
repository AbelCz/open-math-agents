import OMAStatements.S_mo_419171

lemma aux1 (c K : ℝ) (h : ∀ t : ℝ, 0 ≤ t → c * t < K) : c ≤ 0 := by
  by_contra hc
  push Not at hc
  have := h ((|K| + 1) / c) (by positivity)
  rw [mul_div_cancel₀ _ hc.ne'] at this
  have := le_abs_self K
  linarith

lemma aux2 (A B : ℝ) (hB : 0 ≤ B) (h : ∀ ε : ℝ, 0 < ε → A < ε * B) : A ≤ 0 := by
  by_contra hA
  push Not at hA
  have := h (A / (B + 1)) (by positivity)
  rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)] at this
  nlinarith

lemma P1 {X : Type} [AddCommGroup X] [Module ℝ X] (f g : X → ℝ) (a b : X →ₗ[ℝ] ℝ) (c d p : ℝ)
    (hf : ConvexOn ℝ Set.univ f) (hg : ConvexOn ℝ Set.univ g) (x0 : X)
    (h0g : g x0 < 0) (h0a : a x0 + c ≤ 0) (h0b : b x0 + d = 0)
    (hyp : ∀ x, g x ≤ 0 → a x + c ≤ 0 → b x + d = 0 → p ≤ f x)
    (x1 : X) (h1b : b x1 + d = 0) (h1a : a x1 + c ≠ 0) :
    ∃ l m : ℝ, 0 ≤ l ∧ 0 ≤ m ∧ ∀ x, b x + d = 0 → p ≤ f x + l * g x + m * (a x + c) := by
  let T : Set (ℝ × ℝ × ℝ) := {z | ∃ x, b x + d = 0 ∧ f x ≤ z.1 ∧ g x ≤ z.2.1 ∧ a x + c ≤ z.2.2}
  let Q : Set (ℝ × ℝ × ℝ) := {z | z.1 < p ∧ z.2.1 < 0 ∧ z.2.2 < 0}
  have hTc : Convex ℝ T := by
    rintro z ⟨x, hx1, hx2, hx3, hx4⟩ z' ⟨x', hx1', hx2', hx3', hx4'⟩ θ θ' hθ hθ' hsum
    have e1 := hf.2 (Set.mem_univ x) (Set.mem_univ x') hθ hθ' hsum
    have e2 := hg.2 (Set.mem_univ x) (Set.mem_univ x') hθ hθ' hsum
    simp only [smul_eq_mul] at e1 e2
    refine ⟨θ • x + θ' • x', ?_, ?_, ?_, ?_⟩
    · have hbx : b x = -d := by linarith
      have hbx' : b x' = -d := by linarith
      simp only [map_add, map_smul, smul_eq_mul, hbx, hbx']
      linear_combination (-d) * hsum
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_left hx2 hθ, mul_le_mul_of_nonneg_left hx2' hθ']
    · simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_left hx3 hθ, mul_le_mul_of_nonneg_left hx3' hθ']
    · have e3 : a (θ • x + θ' • x') + c = θ * (a x + c) + θ' * (a x' + c) := by
        simp only [map_add, map_smul, smul_eq_mul]
        linear_combination (-c) * hsum
      simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_left hx4 hθ, mul_le_mul_of_nonneg_left hx4' hθ']
  have hQc : Convex ℝ Q := by
    rintro z ⟨h1, h2, h3⟩ z' ⟨h1', h2', h3'⟩ θ θ' hθ hθ' hsum
    simp only [Q, Set.mem_setOf_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    have hp : θ * p + θ' * p = p := by rw [← add_mul, hsum, one_mul]
    have h0 : θ * 0 + θ' * 0 = (0:ℝ) := by ring
    refine ⟨?_, ?_, ?_⟩
    · rcases hθ.eq_or_lt with h | h
      · subst h; have : θ' = 1 := by linarith
        subst this; simpa using h1'
      · nlinarith [mul_le_mul_of_nonneg_left h1'.le hθ', mul_lt_mul_of_pos_left h1 h]
    · rcases hθ.eq_or_lt with h | h
      · subst h; have : θ' = 1 := by linarith
        subst this; simpa using h2'
      · nlinarith [mul_le_mul_of_nonneg_left h2'.le hθ', mul_lt_mul_of_pos_left h2 h]
    · rcases hθ.eq_or_lt with h | h
      · subst h; have : θ' = 1 := by linarith
        subst this; simpa using h3'
      · nlinarith [mul_le_mul_of_nonneg_left h3'.le hθ', mul_lt_mul_of_pos_left h3 h]
  have hQo : IsOpen Q := by
    have h1 : IsOpen {z : ℝ × ℝ × ℝ | z.1 < p} := isOpen_lt continuous_fst continuous_const
    have h2 : IsOpen {z : ℝ × ℝ × ℝ | z.2.1 < 0} :=
      isOpen_lt (continuous_fst.comp continuous_snd) continuous_const
    have h3 : IsOpen {z : ℝ × ℝ × ℝ | z.2.2 < 0} :=
      isOpen_lt (continuous_snd.comp continuous_snd) continuous_const
    exact h1.inter (h2.inter h3)
  have hdisj : Disjoint Q T := by
    rw [Set.disjoint_left]
    rintro z ⟨h1, h2, h3⟩ ⟨x, hx1, hx2, hx3, hx4⟩
    have := hyp x (by linarith) (by linarith) hx1
    linarith
  obtain ⟨φ, u, hφQ, hφT⟩ := geometric_hahn_banach_open hQc hQo hTc hdisj
  have hφ : ∀ z : ℝ × ℝ × ℝ, φ z = φ (1,0,0) * z.1 + φ (0,1,0) * z.2.1 + φ (0,0,1) * z.2.2 := by
    intro z
    have : z = z.1 • ((1:ℝ),(0:ℝ),(0:ℝ)) + z.2.1 • ((0:ℝ),(1:ℝ),(0:ℝ)) +
        z.2.2 • ((0:ℝ),(0:ℝ),(1:ℝ)) := by
      ext <;> simp
    conv_lhs => rw [this]
    simp only [map_add, map_smul, smul_eq_mul]; ring
  generalize φ (1,0,0) = l0 at hφ
  generalize φ (0,1,0) = l1 at hφ
  generalize φ (0,0,1) = l2 at hφ
  have hQ : ∀ q : ℝ × ℝ × ℝ, q.1 < p → q.2.1 < 0 → q.2.2 < 0 →
      l0 * q.1 + l1 * q.2.1 + l2 * q.2.2 < u := fun q h1 h2 h3 => by
    rw [← hφ]; exact hφQ q ⟨h1, h2, h3⟩
  have hT : ∀ x, b x + d = 0 → u ≤ l0 * f x + l1 * g x + l2 * (a x + c) := by
    intro x hx
    have := hφT (f x, g x, a x + c) ⟨x, hx, le_rfl, le_rfl, le_rfl⟩
    rw [hφ] at this; exact this
  have hl0 : 0 ≤ l0 := by
    have := aux1 (-l0) (u - l0 * (p - 1) + l1 + l2) (fun t ht => by
      have := hQ (p - 1 - t, -1, -1) (by simp; linarith) (by simp) (by simp)
      simp only at this; nlinarith)
    linarith
  have hl1 : 0 ≤ l1 := by
    have := aux1 (-l1) (u - l0 * (p - 1) + l1 + l2) (fun t ht => by
      have := hQ (p - 1, -1 - t, -1) (by simp) (by simp; linarith) (by simp)
      simp only at this; nlinarith)
    linarith
  have hl2 : 0 ≤ l2 := by
    have := aux1 (-l2) (u - l0 * (p - 1) + l1 + l2) (fun t ht => by
      have := hQ (p - 1, -1, -1 - t) (by simp) (by simp) (by simp; linarith)
      simp only at this; nlinarith)
    linarith
  have hu : l0 * p ≤ u := by
    have := aux2 (l0 * p - u) (l0 + l1 + l2) (by linarith) (fun ε hε => by
      have := hQ (p - ε, -ε, -ε) (by simp; linarith) (by simp; linarith) (by simp; linarith)
      simp only at this; nlinarith)
    linarith
  have nz : 0 < l0 ∨ 0 < l1 ∨ 0 < l2 := by
    by_contra hh
    push Not at hh
    have e0 : l0 = 0 := le_antisymm hh.1 hl0
    have e1 : l1 = 0 := le_antisymm hh.2.1 hl1
    have e2 : l2 = 0 := le_antisymm hh.2.2 hl2
    have h1 := hQ (p - 1, -1, -1) (by simp) (by simp) (by simp)
    have h2 := hT x1 h1b
    simp only [e0, e1, e2] at h1 h2
    linarith
  rcases hl0.eq_or_lt with h0 | hpos
  · exfalso
    rw [← h0] at hu
    have hx0 := hT x0 h0b
    rcases hl1.eq_or_lt with h1 | hl1pos
    · have hl2pos : 0 < l2 := by
        rcases nz with h | h | h
        · linarith
        · linarith
        · exact h
      have key : ∀ x, b x + d = 0 → 0 ≤ a x + c := by
        intro x hx
        have := hT x hx
        rw [← h0, ← h1] at this
        by_contra hneg
        push Not at hneg
        nlinarith
      have hx1' := key x1 h1b
      have hx0' := key x0 h0b
      have hx2 := key (2 • x0 - x1) (by
        simp only [map_sub, map_nsmul, nsmul_eq_mul]; push_cast; linarith)
      simp only [map_sub, map_nsmul, nsmul_eq_mul] at hx2
      push_cast at hx2
      have : a x1 + c ≠ 0 := h1a
      have : 0 < a x1 + c := lt_of_le_of_ne hx1' (Ne.symm this)
      linarith
    · rw [← h0] at hx0
      nlinarith [mul_nonneg hl2 (neg_nonneg.2 h0a), mul_pos hl1pos (neg_pos.2 h0g)]
  · refine ⟨l1 / l0, l2 / l0, by positivity, by positivity, fun x hx => ?_⟩
    have h := hT x hx
    have key : l0 * p ≤ l0 * (f x + l1 / l0 * g x + l2 / l0 * (a x + c)) := by
      have : l0 * (f x + l1 / l0 * g x + l2 / l0 * (a x + c)) =
          l0 * f x + l1 * g x + l2 * (a x + c) := by field_simp
      rw [this]; linarith
    exact le_of_mul_le_mul_left key hpos

lemma P3 {X : Type} [AddCommGroup X] [Module ℝ X] (h : X → ℝ) (hh : ConvexOn ℝ Set.univ h)
    (b : X →ₗ[ℝ] ℝ) (d : ℝ) (x0 : X) (h0b : b x0 + d = 0)
    (hE : ∀ x, b x + d = 0 → 0 ≤ h x) : ∃ v : ℝ, ∀ x, 0 ≤ h x + v * (b x + d) := by
  by_cases hb : ∀ y, b y = 0
  · refine ⟨0, fun x => ?_⟩
    have := hE x (by rw [hb x]; have := hb x0; linarith)
    simpa using this
  push Not at hb
  obtain ⟨y, hy⟩ := hb
  set u0 : X := (b y)⁻¹ • y with hu0
  have hbu0 : b u0 = 1 := by rw [hu0, map_smul, smul_eq_mul, inv_mul_cancel₀ hy]
  let A : Set (ℝ × ℝ) := {z | ∃ x, b x + d = z.1 ∧ h x ≤ z.2}
  let B : Set (ℝ × ℝ) := {z | z.1 = 0 ∧ z.2 < 0}
  have hAc : Convex ℝ A := by
    rintro z ⟨x, hx1, hx2⟩ z' ⟨x', hx1', hx2'⟩ θ θ' hθ hθ' hsum
    have e1 := hh.2 (Set.mem_univ x) (Set.mem_univ x') hθ hθ' hsum
    simp only [smul_eq_mul] at e1
    refine ⟨θ • x + θ' • x', ?_, ?_⟩
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, map_add, map_smul]
      have hbx : b x = z.1 - d := by linarith
      have hbx' : b x' = z'.1 - d := by linarith
      linear_combination θ * hbx + θ' * hbx' + (-d) * hsum
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_left hx2 hθ, mul_le_mul_of_nonneg_left hx2' hθ']
  have hBc : Convex ℝ B := by
    rintro z ⟨h1, h2⟩ z' ⟨h1', h2'⟩ θ θ' hθ hθ' hsum
    simp only [B, Set.mem_setOf_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul]
    refine ⟨by rw [h1, h1']; ring, ?_⟩
    rcases hθ.eq_or_lt with h | h
    · subst h; have : θ' = 1 := by linarith
      subst this; simpa using h2'
    · nlinarith [mul_le_mul_of_nonneg_left h2'.le hθ', mul_lt_mul_of_pos_left h2 h]
  set M : ℝ := max (h (x0 + u0)) (h (x0 - u0)) with hM
  let O : Set (ℝ × ℝ) := {z | z.1 < 1 ∧ -1 < z.1 ∧ M < z.2}
  have hOo : IsOpen O := by
    have h1 : IsOpen {z : ℝ × ℝ | z.1 < 1} := isOpen_lt continuous_fst continuous_const
    have h2 : IsOpen {z : ℝ × ℝ | -1 < z.1} := isOpen_lt continuous_const continuous_fst
    have h3 : IsOpen {z : ℝ × ℝ | M < z.2} := isOpen_lt continuous_const continuous_snd
    exact h1.inter (h2.inter h3)
  have hOA : O ⊆ A := by
    rintro z ⟨h1, h2, h3⟩
    refine ⟨x0 + z.1 • u0, ?_, ?_⟩
    · simp only [map_add, map_smul, smul_eq_mul, hbu0]; linarith
    · have hθ : 0 ≤ (1 + z.1) / 2 := by linarith
      have hθ' : 0 ≤ (1 - z.1) / 2 := by linarith
      have hs : (1 + z.1) / 2 + (1 - z.1) / 2 = 1 := by ring
      have e := hh.2 (Set.mem_univ (x0 + u0)) (Set.mem_univ (x0 - u0)) hθ hθ' hs
      have hx : x0 + z.1 • u0 = ((1 + z.1) / 2) • (x0 + u0) + ((1 - z.1) / 2) • (x0 - u0) := by
        module
      rw [hx]
      simp only [smul_eq_mul] at e
      have m1 : h (x0 + u0) ≤ M := le_max_left _ _
      have m2 : h (x0 - u0) ≤ M := le_max_right _ _
      nlinarith [mul_le_mul_of_nonneg_left m1 hθ, mul_le_mul_of_nonneg_left m2 hθ']
  have hOint : O ⊆ interior A := interior_maximal hOA hOo
  have hne : (interior A).Nonempty := ⟨(0, M + 1), hOint ⟨by simp, by simp, by simp⟩⟩
  have hdisj : Disjoint (interior A) B := by
    rw [Set.disjoint_left]
    intro z hz ⟨h1, h2⟩
    obtain ⟨x, hx1, hx2⟩ := interior_subset hz
    have := hE x (by rw [hx1, h1])
    linarith
  obtain ⟨ψ, u, hψA, hψB⟩ := geometric_hahn_banach_open hAc.interior isOpen_interior hBc hdisj
  have hψ : ∀ z : ℝ × ℝ, ψ z = ψ (1, 0) * z.1 + ψ (0, 1) * z.2 := by
    intro z
    have : z = z.1 • ((1:ℝ), (0:ℝ)) + z.2 • ((0:ℝ), (1:ℝ)) := by ext <;> simp
    conv_lhs => rw [this]
    simp only [map_add, map_smul, smul_eq_mul]
    ring
  have hcl : ∀ z ∈ A, ψ z ≤ u := by
    intro z hz
    have hcl : z ∈ closure (interior A) := by
      rw [hAc.closure_interior_eq_closure_of_nonempty_interior hne]
      exact subset_closure hz
    have hclosed : IsClosed {z : ℝ × ℝ | ψ z ≤ u} := isClosed_le ψ.continuous continuous_const
    exact closure_minimal (fun w hw => (hψA w hw).le) hclosed hcl
  generalize ψ (1, 0) = α at hψ
  generalize ψ (0, 1) = β at hψ
  have hBt : ∀ t : ℝ, t < 0 → u ≤ β * t := by
    intro t ht
    have := hψB (0, t) ⟨rfl, ht⟩
    rw [hψ] at this; simpa using this
  have hu0' : u ≤ 0 := by
    have := aux2 u (|β| + 1) (by positivity) (fun ε hε => by
      have := hBt (-ε) (by linarith)
      have := neg_abs_le β
      nlinarith [abs_nonneg β, le_abs_self β, neg_abs_le β])
    exact this
  have hOA' : ∀ w t : ℝ, -1 < w → w < 1 → M < t → α * w + β * t ≤ u := by
    intro w t h1 h2 h3
    have := hcl (w, t) (hOA ⟨h2, h1, h3⟩)
    rw [hψ] at this; simpa using this
  have hβle : β ≤ 0 := by
    refine aux1 β (u - β * (M + 1) + 1) (fun t ht => ?_)
    have := hOA' 0 (M + 1 + t) (by norm_num) (by norm_num) (by linarith)
    nlinarith
  have hβ : β < 0 := by
    rcases hβle.lt_or_eq with h | h
    · exact h
    · exfalso
      have := hψA (0, M + 1) (hOint ⟨by simp, by simp, by simp⟩)
      rw [hψ, h] at this
      simp at this
      linarith
  refine ⟨α / β, fun x => ?_⟩
  have hx := hcl (b x + d, h x) ⟨x, rfl, le_rfl⟩
  rw [hψ] at hx
  simp only at hx
  by_contra hneg
  push Not at hneg
  have hβ' : β ≠ 0 := hβ.ne
  have : α / β * (b x + d) * β = α * (b x + d) := by field_simp
  nlinarith [mul_pos_of_neg_of_neg hneg hβ]

theorem OMA.solution : type_of% @OMA.S_mo_419171.main := by
  intro X _ _ f g a b c d p hf hg ⟨x0, h0g, h0a, h0b⟩ hyp
  have hE : ∃ l m : ℝ, 0 ≤ l ∧ 0 ≤ m ∧
      ∀ x, b x + d = 0 → p ≤ f x + l * g x + m * (a x + c) := by
    by_cases hnz : ∃ x1, b x1 + d = 0 ∧ a x1 + c ≠ 0
    · obtain ⟨x1, h1b, h1a⟩ := hnz
      exact P1 f g a b c d p hf hg x0 h0g h0a h0b hyp x1 h1b h1a
    · push Not at hnz
      obtain ⟨l, m, hl, hm, hh⟩ := P1 f g (0 : X →ₗ[ℝ] ℝ) b (-1) d p hf hg x0 h0g (by simp) h0b
        (fun x hgx _ hbx => hyp x hgx (by rw [hnz x hbx]) hbx) x0 h0b (by simp)
      refine ⟨l, 0, hl, le_rfl, fun x hx => ?_⟩
      have := hh x hx
      simp only [LinearMap.zero_apply] at this
      nlinarith
  obtain ⟨l, m, hl, hm, hh⟩ := hE
  have hconv : ConvexOn ℝ Set.univ (fun x => f x + l * g x + m * (a x + c) - p) := by
    refine ⟨convex_univ, fun x _ y _ θ θ' hθ hθ' hs => ?_⟩
    have e1 := hf.2 (Set.mem_univ x) (Set.mem_univ y) hθ hθ' hs
    have e2 := hg.2 (Set.mem_univ x) (Set.mem_univ y) hθ hθ' hs
    simp only [smul_eq_mul] at e1 e2 ⊢
    have e3 : a (θ • x + θ' • y) = θ * a x + θ' * a y := by
      simp only [map_add, map_smul, smul_eq_mul]
    rw [e3]
    have hc : m * (θ * c + θ' * c) = m * c := by rw [← add_mul, hs, one_mul]
    have hp : θ * p + θ' * p = p := by rw [← add_mul, hs, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left e2 hl]
  obtain ⟨v, hv⟩ := P3 _ hconv b d x0 h0b (fun x hx => by
    have := hh x hx; linarith)
  refine ⟨l, m, v, hl, hm, fun x => ?_⟩
  have := hv x
  linarith
