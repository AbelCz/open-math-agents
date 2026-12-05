import OMAStatements.S_arxiv_1905_03369

open scoped ContDiff

namespace Son16M

noncomputable def Dx (g : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := fun p => fderiv ℝ g p (1, 0)
noncomputable def Dt (g : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := fun p => fderiv ℝ g p (0, 1)

lemma Dx_smooth {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (Dx g) :=
  (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma Dt_smooth {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (Dt g) :=
  (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma hasDerivAt_x {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (x t : ℝ) :
    HasDerivAt (fun y => g (y, t)) (Dx g (x, t)) x := by
  have h := ((hg.differentiable (by simp)) (x, t)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x t))
  simpa [Dx, Function.comp_def] using h

lemma hasDerivAt_t {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (x t : ℝ) :
    HasDerivAt (fun s => g (x, s)) (Dt g (x, t)) t := by
  have h := ((hg.differentiable (by simp)) (x, t)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
  simpa [Dt, Function.comp_def] using h

lemma deriv_x {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (t : ℝ) :
    deriv (fun y => g (y, t)) = fun y => Dx g (y, t) := by
  funext y; exact (hasDerivAt_x hg y t).deriv

lemma it3 {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (t x : ℝ) :
    iteratedDeriv 3 (fun y => g (y, t)) x = Dx (Dx (Dx g)) (x, t) := by
  rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_zero,
    deriv_x hg, deriv_x (Dx_smooth hg), deriv_x (Dx_smooth (Dx_smooth hg))]

lemma Dx_add {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    Dx (fun p => f p + g p) = fun p => Dx f p + Dx g p := by
  funext p
  have := ((hf.differentiable (by simp)) p).hasFDerivAt.add ((hg.differentiable (by simp)) p).hasFDerivAt
  simp only [Dx]
  refine (congrArg (fun L => L (1, 0)) this.fderiv).trans ?_
  simp

lemma Dx_sub {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    Dx (fun p => f p - g p) = fun p => Dx f p - Dx g p := by
  funext p
  have := ((hf.differentiable (by simp)) p).hasFDerivAt.sub ((hg.differentiable (by simp)) p).hasFDerivAt
  simp only [Dx]
  refine (congrArg (fun L => L (1, 0)) this.fderiv).trans ?_
  simp

lemma Dx_mul {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    Dx (fun p => f p * g p) = fun p => f p * Dx g p + g p * Dx f p := by
  funext p
  have := ((hf.differentiable (by simp)) p).hasFDerivAt.mul ((hg.differentiable (by simp)) p).hasFDerivAt
  simp only [Dx]
  refine (congrArg (fun L => L (1, 0)) this.fderiv).trans ?_
  simp

lemma Dx_cmul {f : ℝ × ℝ → ℝ} (c : ℝ) (hf : ContDiff ℝ ∞ f) :
    Dx (fun p => c * f p) = fun p => c * Dx f p := by
  funext p
  have := ((hf.differentiable (by simp)) p).hasFDerivAt.const_mul c
  simp only [Dx]
  refine (congrArg (fun L => L (1, 0)) this.fderiv).trans ?_
  simp

lemma Dt_add {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    Dt (fun p => f p + g p) = fun p => Dt f p + Dt g p := by
  funext p
  have := ((hf.differentiable (by simp)) p).hasFDerivAt.add ((hg.differentiable (by simp)) p).hasFDerivAt
  simp only [Dt]
  refine (congrArg (fun L => L (0, 1)) this.fderiv).trans ?_
  simp

lemma Dt_sub {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    Dt (fun p => f p - g p) = fun p => Dt f p - Dt g p := by
  funext p
  have := ((hf.differentiable (by simp)) p).hasFDerivAt.sub ((hg.differentiable (by simp)) p).hasFDerivAt
  simp only [Dt]
  refine (congrArg (fun L => L (0, 1)) this.fderiv).trans ?_
  simp

lemma Dt_cmul {f : ℝ × ℝ → ℝ} (c : ℝ) (hf : ContDiff ℝ ∞ f) :
    Dt (fun p => c * f p) = fun p => c * Dt f p := by
  funext p
  have := ((hf.differentiable (by simp)) p).hasFDerivAt.const_mul c
  simp only [Dt]
  refine (congrArg (fun L => L (0, 1)) this.fderiv).trans ?_
  simp

lemma Dt_mul {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    Dt (fun p => f p * g p) = fun p => f p * Dt g p + g p * Dt f p := by
  funext p
  have := ((hf.differentiable (by simp)) p).hasFDerivAt.mul ((hg.differentiable (by simp)) p).hasFDerivAt
  simp only [Dt]
  refine (congrArg (fun L => L (0, 1)) this.fderiv).trans ?_
  simp

lemma mixed {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (p : ℝ × ℝ) :
    Dt (Dx f) p = Dx (Dt f) p := by
  have h2 : ContDiffAt ℝ 2 f p := (hf.of_le (by first | exact_mod_cast (le_top : (2:ℕ∞) ≤ ⊤) | simp | norm_cast | exact WithTop.coe_le_coe.2 le_top)).contDiffAt
  have := h2.isSymmSndFDerivAt (by simp)
  have h := this (1, 0) (0, 1)
  show fderiv ℝ (fun q => fderiv ℝ f q (1, 0)) p (0, 1) = fderiv ℝ (fun q => fderiv ℝ f q (0, 1)) p (1, 0)
  have e1 : fderiv ℝ (fun q => fderiv ℝ f q (1, 0)) p (0, 1) = fderiv ℝ (fderiv ℝ f) p (0, 1) (1, 0) := by
    have hd : DifferentiableAt ℝ (fderiv ℝ f) p :=
      ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) p
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  have e2 : fderiv ℝ (fun q => fderiv ℝ f q (0, 1)) p (1, 0) = fderiv ℝ (fderiv ℝ f) p (1, 0) (0, 1) := by
    have hd : DifferentiableAt ℝ (fderiv ℝ f) p :=
      ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) p
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [e1, e2]; exact h.symm

end Son16M

open Son16M in
theorem OMA.solution : type_of% @OMA.S_arxiv_1905_03369.main := by
  intro q hq hM
  set F : ℝ × ℝ → ℝ := fun p => q p.1 p.2 with hF
  have hFs : ContDiff ℝ ∞ F := hq
  have hdx : ∀ x t, OMA.S_arxiv_1905_03369.dx q x t = Dx F (x, t) := fun x t =>
    (hasDerivAt_x hFs x t).deriv
  have hdt : ∀ g : ℝ → ℝ → ℝ, ∀ G : ℝ × ℝ → ℝ, ContDiff ℝ ∞ G → (∀ x t, g x t = G (x, t)) →
      ∀ x t, OMA.S_arxiv_1905_03369.dt g x t = Dt G (x, t) := by
    intro g G hG hg x t
    have : (fun s => g x s) = fun s => G (x, s) := funext fun s => hg x s
    simp only [OMA.S_arxiv_1905_03369.dt, this]; exact (hasDerivAt_t hG x t).deriv
  have hdx3 : ∀ g : ℝ → ℝ → ℝ, ∀ G : ℝ × ℝ → ℝ, ContDiff ℝ ∞ G → (∀ x t, g x t = G (x, t)) →
      ∀ x t, OMA.S_arxiv_1905_03369.dxxx g x t = Dx (Dx (Dx G)) (x, t) := by
    intro g G hG hg x t
    have : (fun y => g y t) = fun y => G (y, t) := funext fun y => hg y t
    simp only [OMA.S_arxiv_1905_03369.dxxx, this]; exact it3 hG t x
  have hdxg : ∀ g : ℝ → ℝ → ℝ, ∀ G : ℝ × ℝ → ℝ, ContDiff ℝ ∞ G → (∀ x t, g x t = G (x, t)) →
      ∀ x t, OMA.S_arxiv_1905_03369.dx g x t = Dx G (x, t) := by
    intro g G hG hg x t
    have : (fun y => g y t) = fun y => G (y, t) := funext fun y => hg y t
    simp only [OMA.S_arxiv_1905_03369.dx, this]; exact (hasDerivAt_x hG x t).deriv
  have hMF : ∀ p : ℝ × ℝ, Dt F p - 6 * (F p ^ 2 * Dx F p) + Dx (Dx (Dx F)) p = 0 := by
    rintro ⟨x, t⟩
    have := hM x t
    rw [hdt q F hFs (fun _ _ => rfl), hdx, hdx3 q F hFs (fun _ _ => rfl)] at this
    simpa [hF, mul_assoc] using this
  have F1 := hFs
  have F2 := Dx_smooth hFs
  have F3 := Dx_smooth F2
  have F4 := Dx_smooth F3
  have Ft := Dt_smooth hFs
  have Fsq : ContDiff ℝ ∞ (fun p => F p * F p) := F1.mul F1
  have Fsq2 : ContDiff ℝ ∞ (fun p => F p * F p * Dx F p) := Fsq.mul F2
  -- derivative of the mKdV expression is zero
  have hMx : ∀ p, Dx (Dt F) p - 6 * (F p * F p * Dx (Dx F) p + Dx F p * (F p * Dx F p + F p * Dx F p))
      * 1 + Dx (Dx (Dx (Dx F))) p = 0 := by
    intro p
    have e : (fun p => Dt F p - 6 * (F p ^ 2 * Dx F p) + Dx (Dx (Dx F)) p) = fun _ => 0 :=
      funext hMF
    have hd := congrArg (fun h => Dx h p) e
    have hz : Dx (fun _ : ℝ × ℝ => (0 : ℝ)) p = 0 := by simp [Dx]
    simp only [hz] at hd
    have a1 : ContDiff ℝ ∞ (fun p => F p ^ 2 * Dx F p) := by
      simpa [pow_two] using Fsq2
    have h1 : (fun p => Dt F p - 6 * (F p ^ 2 * Dx F p) + Dx (Dx (Dx F)) p) =
        fun p => (Dt F p - 6 * (F p ^ 2 * Dx F p)) + Dx (Dx (Dx F)) p := rfl
    try simp only [h1] at hd
    try beta_reduce at hd
    rw [Dx_add (Ft.sub (contDiff_const.mul a1)) F4, Dx_sub Ft (contDiff_const.mul a1),
      Dx_cmul 6 a1] at hd
    have h2 : (fun p => F p ^ 2 * Dx F p) = fun p => (F p * F p) * Dx F p := by
      funext p; ring
    rw [h2, Dx_mul Fsq F2, Dx_mul F1 F1] at hd
    try simp only at hd
    have : Dx (Dt F) p = Dt (Dx F) p := (mixed hFs p).symm
    linarith [hd]
  have hxt : ∀ p, Dt (Dx F) p = 6 * (F p * F p * Dx (Dx F) p + Dx F p * (F p * Dx F p + F p * Dx F p))
      - Dx (Dx (Dx (Dx F))) p := by
    intro p
    have := hMx p
    have m : Dx (Dt F) p = Dt (Dx F) p := (mixed hFs p).symm
    linarith
  have key : ∀ s : ℝ, s * s = 1 → OMA.S_arxiv_1905_03369.IsKdV (fun x t => q x t ^ 2 - s * OMA.S_arxiv_1905_03369.dx q x t) := by
    intro s hs x t
    have hU : ContDiff ℝ ∞ (fun p => F p * F p - s * Dx F p) := Fsq.sub (contDiff_const.mul F2)
    have hUe : ∀ x t, (fun x t => q x t ^ 2 - s * OMA.S_arxiv_1905_03369.dx q x t) x t
        = (fun p : ℝ × ℝ => F p * F p - s * Dx F p) (x, t) := by
      intro x t; simp only [hdx, hF, pow_two]
    have hUe' : ∀ x t, q x t ^ 2 - s * OMA.S_arxiv_1905_03369.dx q x t = F (x, t) * F (x, t) - s * Dx F (x, t) := by
      intro x t; simp only [hdx, hF, pow_two]
    have A := hdt _ _ hU hUe x t
    have B := hdxg _ _ hU hUe x t
    have C := hdx3 _ _ hU hUe x t
    try simp only at A B C
    show _ - 6 * (q x t ^ 2 - s * OMA.S_arxiv_1905_03369.dx q x t) * _ + _ = 0
    rw [A, B, C, hUe' x t]
    have d1 : Dx (fun p => F p * F p - s * Dx F p) = fun p => (F p * Dx F p + F p * Dx F p) - s * Dx (Dx F) p := by
      rw [Dx_sub Fsq (contDiff_const.mul F2), Dx_mul F1 F1, Dx_cmul s F2]
    have e1 : ContDiff ℝ ∞ (fun p => (F p * Dx F p + F p * Dx F p) - s * Dx (Dx F) p) :=
      ((F1.mul F2).add (F1.mul F2)).sub (contDiff_const.mul F3)
    have d2 : Dx (fun p => (F p * Dx F p + F p * Dx F p) - s * Dx (Dx F) p) = fun p =>
        ((F p * Dx (Dx F) p + Dx F p * Dx F p) + (F p * Dx (Dx F) p + Dx F p * Dx F p)) - s * Dx (Dx (Dx F)) p := by
      rw [Dx_sub ((F1.mul F2).add (F1.mul F2)) (contDiff_const.mul F3), Dx_add (F1.mul F2) (F1.mul F2),
        Dx_mul F1 F2, Dx_cmul s F3]
    have e2 : ContDiff ℝ ∞ (fun p =>
        ((F p * Dx (Dx F) p + Dx F p * Dx F p) + (F p * Dx (Dx F) p + Dx F p * Dx F p)) - s * Dx (Dx (Dx F)) p) :=
      (((F1.mul F3).add (F2.mul F2)).add ((F1.mul F3).add (F2.mul F2))).sub (contDiff_const.mul F4)
    have d3 : Dx (fun p =>
        ((F p * Dx (Dx F) p + Dx F p * Dx F p) + (F p * Dx (Dx F) p + Dx F p * Dx F p)) - s * Dx (Dx (Dx F)) p) = fun p =>
        (((F p * Dx (Dx (Dx F)) p + Dx (Dx F) p * Dx F p) + (Dx F p * Dx (Dx F) p + Dx (Dx F) p * Dx F p)) +
         ((F p * Dx (Dx (Dx F)) p + Dx (Dx F) p * Dx F p) + (Dx F p * Dx (Dx F) p + Dx (Dx F) p * Dx F p)))
        - s * Dx (Dx (Dx (Dx F))) p := by
      rw [Dx_sub (((F1.mul F3).add (F2.mul F2)).add ((F1.mul F3).add (F2.mul F2))) (contDiff_const.mul F4),
        Dx_add ((F1.mul F3).add (F2.mul F2)) ((F1.mul F3).add (F2.mul F2)),
        Dx_add (F1.mul F3) (F2.mul F2), Dx_mul F1 F3, Dx_mul F2 F2, Dx_cmul s F4]
      funext p; beta_reduce; ring
    have dt1 : Dt (fun p => F p * F p - s * Dx F p) = fun p => (F p * Dt F p + F p * Dt F p) - s * Dt (Dx F) p := by
      rw [Dt_sub Fsq (contDiff_const.mul F2), Dt_mul F1 F1, Dt_cmul s F2]
    rw [dt1, d1, d2, d3]
    beta_reduce
    have m1 := hMF (x, t)
    have m2 := hxt (x, t)
    linear_combination (2 * F (x, t)) * m1 - s * m2 - 6 * Dx F (x, t) * Dx (Dx F) (x, t) * hs
  exact ⟨by simpa using key 1 (by norm_num), by
    have := key (-1) (by norm_num)
    simpa [sub_eq_add_neg] using this⟩
