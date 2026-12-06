import OMAStatements.S_mo_427457
import Mathlib

open scoped ContDiff Manifold
open OMA.S_mo_427457

abbrev Son18E := EuclideanSpace ℝ (Fin 2)

noncomputable def son18_d (i : Fin 2) (f : Son18E → ℝ) (p : Son18E) : ℝ :=
  fderiv ℝ f p (EuclideanSpace.single i 1)

noncomputable def son18_br (f g : Son18E → ℝ) (p : Son18E) : ℝ :=
  son18_d 0 f p * son18_d 1 g p - son18_d 1 f p * son18_d 0 g p

theorem son18_d_smooth (i : Fin 2) {f : Son18E → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (son18_d i f) := by
  unfold son18_d
  exact (hf.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

theorem son18_br_smooth {f g : Son18E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (son18_br f g) := by
  unfold son18_br
  exact ((son18_d_smooth 0 hf).mul (son18_d_smooth 1 hg)).sub
    ((son18_d_smooth 1 hf).mul (son18_d_smooth 0 hg))

theorem son18_d_add (i : Fin 2) {f g : Son18E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    son18_d i (f + g) = son18_d i f + son18_d i g := by
  funext p
  simp only [son18_d, Pi.add_apply]
  rw [fderiv_add (hf.differentiable (by simp) p) (hg.differentiable (by simp) p)]
  rfl

theorem son18_d_smul (i : Fin 2) (c : ℝ) {f : Son18E → ℝ} (hf : ContDiff ℝ ∞ f) :
    son18_d i (c • f) = c • son18_d i f := by
  funext p
  simp only [son18_d, Pi.smul_apply]
  rw [fderiv_const_smul (hf.differentiable (by simp) p)]
  rfl

theorem son18_d_mul (i : Fin 2) {f g : Son18E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (p : Son18E) :
    son18_d i (f * g) p = son18_d i f p * g p + f p * son18_d i g p := by
  simp only [son18_d]
  rw [fderiv_mul (hf.differentiable (by simp) p) (hg.differentiable (by simp) p)]
  simp
  ring

theorem son18_d_sub (i : Fin 2) {f g : Son18E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (p : Son18E) :
    son18_d i (fun q => f q - g q) p = son18_d i f p - son18_d i g p := by
  simp only [son18_d]
  rw [fderiv_fun_sub (hf.differentiable (by simp) p) (hg.differentiable (by simp) p)]
  rfl

theorem son18_d_d {f : Son18E → ℝ} (hf : ContDiff ℝ ∞ f) (i j : Fin 2) (p : Son18E) :
    son18_d i (son18_d j f) p = fderiv ℝ (fderiv ℝ f) p (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) := by
  unfold son18_d
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) p :=
    ((hf.fderiv_right (m := ∞) le_rfl).differentiable (by simp)) p
  rw [fderiv_clm_apply h1 (differentiableAt_const _)]
  simp

theorem son18_d_comm {f : Son18E → ℝ} (hf : ContDiff ℝ ∞ f) (i j : Fin 2) (p : Son18E) :
    son18_d i (son18_d j f) p = son18_d j (son18_d i f) p := by
  rw [son18_d_d hf, son18_d_d hf]
  have := (hf.contDiffAt (x := p)).isSymmSndFDerivAt (n := ∞) (by simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)
  exact this _ _

theorem son18_d_br (i : Fin 2) {g h : Son18E → ℝ} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (p : Son18E) :
    son18_d i (son18_br g h) p =
      son18_d i (son18_d 0 g) p * son18_d 1 h p + son18_d 0 g p * son18_d i (son18_d 1 h) p
      - (son18_d i (son18_d 1 g) p * son18_d 0 h p + son18_d 1 g p * son18_d i (son18_d 0 h) p) := by
  have e : son18_br g h = fun q => son18_d 0 g q * son18_d 1 h q - son18_d 1 g q * son18_d 0 h q := rfl
  have h1 := son18_d_sub i ((son18_d_smooth 0 hg).mul (son18_d_smooth 1 hh))
    ((son18_d_smooth 1 hg).mul (son18_d_smooth 0 hh)) p
  have h2 := son18_d_mul i (son18_d_smooth 0 hg) (son18_d_smooth 1 hh) p
  have h3 := son18_d_mul i (son18_d_smooth 1 hg) (son18_d_smooth 0 hh) p
  try simp only [Pi.mul_apply] at h1
  rw [e, h1]
  change son18_d i (son18_d 0 g * son18_d 1 h) p - son18_d i (son18_d 1 g * son18_d 0 h) p = _
  rw [h2, h3]

theorem son18_br_antisymm (f g : Son18E → ℝ) : son18_br f g = - son18_br g f := by
  funext p; simp only [son18_br, Pi.neg_apply]; ring

theorem son18_br_leibniz {f g h : Son18E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hh : ContDiff ℝ ∞ h) : son18_br f (g * h) = son18_br f g * h + g * son18_br f h := by
  funext p
  simp only [son18_br, Pi.add_apply, Pi.mul_apply, son18_d_mul _ hg hh]
  ring

theorem son18_br_jacobi {f g h : Son18E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hh : ContDiff ℝ ∞ h) :
    son18_br f (son18_br g h) = son18_br (son18_br f g) h + son18_br g (son18_br f h) := by
  funext p
  simp only [son18_br, Pi.add_apply]
  rw [son18_d_br 0 hg hh, son18_d_br 1 hg hh, son18_d_br 0 hf hg, son18_d_br 1 hf hg,
    son18_d_br 0 hf hh, son18_d_br 1 hf hh]
  rw [son18_d_comm hf 1 0, son18_d_comm hg 1 0, son18_d_comm hh 1 0]
  ring

noncomputable def son18_mk (g : Son18E → ℝ) (h : ContDiff ℝ ∞ g) : SmoothFun 2 Son18E :=
  ⟨g, contMDiff_iff_contDiff.mpr h⟩

theorem son18_toC (f : SmoothFun 2 Son18E) : ContDiff ℝ ∞ (f : Son18E → ℝ) :=
  contMDiff_iff_contDiff.mp f.contMDiff

theorem son18_br_add_left {f f' g : Son18E → ℝ} (hf : ContDiff ℝ ∞ f) (hf' : ContDiff ℝ ∞ f') :
    son18_br (f + f') g = son18_br f g + son18_br f' g := by
  funext p
  simp only [son18_br, Pi.add_apply, son18_d_add _ hf hf']
  ring

theorem son18_br_add_right {f g g' : Son18E → ℝ} (hg : ContDiff ℝ ∞ g) (hg' : ContDiff ℝ ∞ g') :
    son18_br f (g + g') = son18_br f g + son18_br f g' := by
  funext p
  simp only [son18_br, Pi.add_apply, son18_d_add _ hg hg']
  ring

theorem son18_br_smul_left (c : ℝ) {f g : Son18E → ℝ} (hf : ContDiff ℝ ∞ f) :
    son18_br (c • f) g = c • son18_br f g := by
  funext p
  simp only [son18_br, Pi.smul_apply, son18_d_smul _ c hf, smul_eq_mul]
  ring

theorem son18_br_smul_right (c : ℝ) {f g : Son18E → ℝ} (hg : ContDiff ℝ ∞ g) :
    son18_br f (c • g) = c • son18_br f g := by
  funext p
  simp only [son18_br, Pi.smul_apply, son18_d_smul _ c hg, smul_eq_mul]
  ring

noncomputable def son18_B :
    SmoothFun 2 Son18E →ₗ[ℝ] SmoothFun 2 Son18E →ₗ[ℝ] SmoothFun 2 Son18E :=
  LinearMap.mk₂ ℝ
    (fun f g => son18_mk (son18_br f g) (son18_br_smooth (son18_toC f) (son18_toC g)))
    (by
      intro f f' g
      apply ContMDiffMap.ext; intro p
      exact congrFun (son18_br_add_left (son18_toC f) (son18_toC f') (g := g)) p)
    (by
      intro c f g
      apply ContMDiffMap.ext; intro p
      exact congrFun (son18_br_smul_left c (son18_toC f) (g := g)) p)
    (by
      intro f g g'
      apply ContMDiffMap.ext; intro p
      exact congrFun (son18_br_add_right (son18_toC g) (son18_toC g') (f := f)) p)
    (by
      intro c f g
      apply ContMDiffMap.ext; intro p
      exact congrFun (son18_br_smul_right c (son18_toC g) (f := f)) p)

theorem son18_B_apply (f g : SmoothFun 2 Son18E) (p : Son18E) :
    son18_B f g p = son18_br f g p := rfl

theorem son18_B_poisson : IsPoissonBracket 2 Son18E son18_B where
  antisymm f g := by
    apply ContMDiffMap.ext; intro p
    exact congrFun (son18_br_antisymm f g) p
  leibniz f g h := by
    apply ContMDiffMap.ext; intro p
    exact congrFun (son18_br_leibniz (son18_toC f) (son18_toC g) (son18_toC h)) p
  jacobi f g h := by
    apply ContMDiffMap.ext; intro p
    exact congrFun (son18_br_jacobi (son18_toC f) (son18_toC g) (son18_toC h)) p

noncomputable def son18_clm (a b : ℝ) : Son18E →L[ℝ] ℝ :=
  a • EuclideanSpace.proj (0 : Fin 2) + b • EuclideanSpace.proj (1 : Fin 2)

theorem son18_clm_apply (a b : ℝ) (q : Son18E) : son18_clm a b q = a * q 0 + b * q 1 := by
  simp [son18_clm]

theorem son18_lin_smooth (a b : ℝ) : ContDiff ℝ ∞ (fun q : Son18E => a * q 0 + b * q 1) := by
  have : (fun q : Son18E => a * q 0 + b * q 1) = ⇑(son18_clm a b) := by
    funext q; rw [son18_clm_apply]
  rw [this]; exact (son18_clm a b).contDiff

theorem son18_d_lin (a b : ℝ) (i : Fin 2) (p : Son18E) :
    son18_d i (fun q : Son18E => a * q 0 + b * q 1) p = if i = 0 then a else b := by
  have : (fun q : Son18E => a * q 0 + b * q 1) = ⇑(son18_clm a b) := by
    funext q; rw [son18_clm_apply]
  rw [this]; unfold son18_d; rw [ContinuousLinearMap.fderiv]
  rw [son18_clm_apply]
  fin_cases i <;> simp

noncomputable def son18_L (a b : ℝ) : SmoothFun 2 Son18E :=
  son18_mk _ (son18_lin_smooth a b)

theorem son18_const_of_d {f : Son18E → ℝ} (hf : ContDiff ℝ ∞ f)
    (h0 : ∀ p, son18_d 0 f p = 0) (h1 : ∀ p, son18_d 1 f p = 0) (p q : Son18E) : f p = f q := by
  apply is_const_of_fderiv_eq_zero (hf.differentiable (by simp))
  intro x
  ext v
  have hv : v = v 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + v 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext i; fin_cases i <;> simp
  have e0 := h0 x
  have e1 := h1 x
  unfold son18_d at e0 e1
  rw [hv, map_add, map_smul, map_smul, e0, e1]
  simp

theorem son18_H_smooth : ContDiff ℝ ∞ (fun p : Son18E × ℝ =>
    Real.cos p.2 * p.1 0 + Real.sin p.2 * p.1 1) := by
  have h0 : ContDiff ℝ ∞ (fun p : Son18E × ℝ => p.1 0) :=
    by exact ((EuclideanSpace.proj (0 : Fin 2) : Son18E →L[ℝ] ℝ).contDiff.comp
      (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : Son18E × ℝ → Son18E)))
  have h1 : ContDiff ℝ ∞ (fun p : Son18E × ℝ => p.1 1) :=
    by exact ((EuclideanSpace.proj (1 : Fin 2) : Son18E →L[ℝ] ℝ).contDiff.comp
      (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : Son18E × ℝ → Son18E)))
  exact ((Real.contDiff_cos.comp contDiff_snd).mul h0).add
    ((Real.contDiff_sin.comp contDiff_snd).mul h1)

theorem son18_H_mdiff : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun p : Son18E × ℝ =>
    Real.cos p.2 * p.1 0 + Real.sin p.2 * p.1 1) := by
  have hp0 : ContMDiff 𝓘(ℝ, Son18E) 𝓘(ℝ) ∞ (fun x : Son18E => x 0) :=
    ((EuclideanSpace.proj (0 : Fin 2) : Son18E →L[ℝ] ℝ).contDiff).contMDiff
  have hp1 : ContMDiff 𝓘(ℝ, Son18E) 𝓘(ℝ) ∞ (fun x : Son18E => x 1) :=
    ((EuclideanSpace.proj (1 : Fin 2) : Son18E →L[ℝ] ℝ).contDiff).contMDiff
  have hc : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ Real.cos := Real.contDiff_cos.contMDiff
  have hs : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ Real.sin := Real.contDiff_sin.contMDiff
  exact ((hc.comp contMDiff_snd).mul (hp0.comp contMDiff_fst)).add
    ((hs.comp contMDiff_snd).mul (hp1.comp contMDiff_fst))

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_427457.main) := by
  intro h
  obtain ⟨H₀, B, hP, -, hB⟩ := h 2 Son18E son18_B son18_B_poisson
    (fun p : Son18E × ℝ => Real.cos p.2 * p.1 0 + Real.sin p.2 * p.1 1)
    son18_H_mdiff
  have key : ∀ t (f : SmoothFun 2 Son18E), son18_br (son18_L (Real.cos t) (Real.sin t)) f
      = B t H₀ f := by
    intro t f
    have := hB t (son18_L (Real.cos t) (Real.sin t)) (fun x => rfl) f
    funext p
    exact congrFun (congrArg (fun g : SmoothFun 2 Son18E => (g : Son18E → ℝ)) this) p
  have hself : ∀ t, B t H₀ H₀ = 0 := by
    intro t
    have := (hP t).antisymm H₀ H₀
    have h2 : B t H₀ H₀ + B t H₀ H₀ = 0 := by
      nth_rewrite 1 [this]; simp
    have h3 : (2 : ℝ) • B t H₀ H₀ = 0 := by rw [two_smul]; exact h2
    exact (smul_eq_zero.mp h3).resolve_left (by norm_num)
  have br0 : ∀ t p, Real.cos t * son18_d 1 H₀ p - Real.sin t * son18_d 0 H₀ p = 0 := by
    intro t p
    have := key t H₀
    have h5 := congrFun this p
    rw [hself t] at h5
    have h6 : son18_br (son18_L (Real.cos t) (Real.sin t)) H₀ p
        = Real.cos t * son18_d 1 H₀ p - Real.sin t * son18_d 0 H₀ p := by
      simp only [son18_br, son18_L, son18_mk]
      change son18_d 0 (fun q : Son18E => Real.cos t * q 0 + Real.sin t * q 1) p * _ -
        son18_d 1 (fun q : Son18E => Real.cos t * q 0 + Real.sin t * q 1) p * _ = _
      rw [son18_d_lin, son18_d_lin]
      simp
    rw [← h6, h5]; rfl
  have hd1 : ∀ p, son18_d 1 H₀ p = 0 := by
    intro p; have := br0 0 p; simpa using this
  have hd0 : ∀ p, son18_d 0 H₀ p = 0 := by
    intro p; have := br0 (Real.pi / 2) p; simpa using this
  have hconst : H₀ = (H₀ 0) • (1 : SmoothFun 2 Son18E) := by
    apply ContMDiffMap.ext; intro q
    have := son18_const_of_d (son18_toC H₀) hd0 hd1 q 0
    simp [this]
  have h1f : ∀ f : SmoothFun 2 Son18E, B 0 f 1 = 0 := by
    intro f
    have := (hP 0).leibniz f 1 1
    simp only [mul_one, one_mul] at this
    have h2 : B 0 f 1 = B 0 f 1 + B 0 f 1 := this
    simpa using h2
  have hzero : ∀ f : SmoothFun 2 Son18E, B 0 H₀ f = 0 := by
    intro f
    rw [(hP 0).antisymm H₀ f, hconst, map_smul, h1f]; simp
  have := key 0 (son18_L 0 1)
  have h7 := congrFun this 0
  rw [hzero] at h7
  simp only [son18_br, son18_L, son18_mk] at h7
  change son18_d 0 (fun q : Son18E => Real.cos 0 * q 0 + Real.sin 0 * q 1) 0 *
      son18_d 1 (fun q : Son18E => 0 * q 0 + 1 * q 1) 0 -
      son18_d 1 (fun q : Son18E => Real.cos 0 * q 0 + Real.sin 0 * q 1) 0 *
      son18_d 0 (fun q : Son18E => 0 * q 0 + 1 * q 1) 0 = _ at h7
  rw [son18_d_lin, son18_d_lin, son18_d_lin, son18_d_lin] at h7
  simp at h7
