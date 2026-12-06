import OMAStatements.S_mo_46870

-- Problem: Can we define spectral triples using the language of rigged Hilbert spaces?
-- Upstream: formal-conjectures statements/mo-46870.lean:0 (declaration OMA.S_mo_46870.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)

open OMA.S_mo_46870
open scoped InnerProductSpace

namespace SON4

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

lemma norm_shift (T : E →ₗ.[ℂ] E)
    (hsym : ∀ u v : T.domain, ⟪T u, (v : E)⟫_ℂ = ⟪(u : E), T v⟫_ℂ) (u : T.domain) :
    ‖shift T u‖ ^ 2 = ‖(u : E)‖ ^ 2 + ‖T u‖ ^ 2 := by
  unfold shift
  rw [norm_add_sq (𝕜 := ℂ), inner_smul_right, norm_smul]
  have h1 : ⟪T u, (u : E)⟫_ℂ = starRingEnd ℂ ⟪T u, (u : E)⟫_ℂ := by
    rw [inner_conj_symm]; exact hsym u u
  have h2 : (⟪T u, (u : E)⟫_ℂ).im = 0 := by
    have := congrArg Complex.im h1
    simp only [Complex.conj_im] at this
    linarith
  have h3 : RCLike.re (Complex.I * ⟪T u, (u : E)⟫_ℂ) = 0 := by
    simp [Complex.mul_re, h2]
  rw [h3]
  simp
  ring

lemma comm_closure (T : E →ₗ.[ℂ] E) (hT : T.IsClosable) (A C : E →L[ℂ] E)
    (h : CommutesUpTo T A C) : CommutesUpTo T.closure A C := by
  intro u
  let Ψ : E × E →L[ℂ] E × E := (A.comp (ContinuousLinearMap.fst ℂ E E)).prod
    ((A.comp (ContinuousLinearMap.snd ℂ E E)) + C.comp (ContinuousLinearMap.fst ℂ E E))
  have hmap : ∀ p ∈ T.graph, Ψ p ∈ T.graph := by
    intro p hp
    obtain ⟨u', hu'⟩ : ∃ u' : T.domain, p = ((u' : E), T u') := by
      rw [LinearPMap.mem_graph_iff] at hp
      obtain ⟨y, hy⟩ := hp
      exact ⟨y, Prod.ext hy.1.symm hy.2.symm⟩
    obtain ⟨v, hv1, hv2⟩ := h u'
    rw [hu']
    have : Ψ ((u' : E), T u') = ((v : E), T v) := by
      simp [Ψ, hv1, hv2, add_comm]
    rw [this]
    exact T.mem_graph v
  have hu : ((u : E), T.closure u) ∈ T.closure.graph := T.closure.mem_graph u
  rw [← hT.graph_closure_eq_closure_graph] at hu
  have hcl : Ψ ((u : E), T.closure u) ∈ T.graph.topologicalClosure := by
    have hu' : ((u : E), T.closure u) ∈ closure (T.graph : Set (E × E)) := hu
    show Ψ ((u : E), T.closure u) ∈ closure (T.graph : Set (E × E))
    exact map_mem_closure Ψ.continuous hu' (fun a ha => hmap a ha)
  rw [hT.graph_closure_eq_closure_graph, LinearPMap.mem_graph_iff] at hcl
  obtain ⟨v, hv1, hv2⟩ := hcl
  refine ⟨v, ?_, ?_⟩
  · simpa [Ψ] using hv1
  · rw [hv2]; simp [Ψ, add_comm]

lemma part1 (T : E →ₗ.[ℂ] E)
    (hsym : ∀ u v : T.domain, ⟪T u, (v : E)⟫_ℂ = ⟪(u : E), T v⟫_ℂ)
    (hdense : DenseRange (shift T)) :
    ∃ R : E →L[ℂ] E, (∀ u : T.domain, R (shift T u) = (u : E)) ∧
        (IsCompactOperator R ↔ TotallyBounded
          {x : E | ∃ u : T.domain, (u : E) = x ∧ ‖(u : E)‖ ^ 2 + ‖T u‖ ^ 2 < 1}) := by
  let f : T.domain →ₗ[ℂ] E := T.domain.subtype
  let e : T.domain →ₗ[ℂ] E := T.toFun + Complex.I • T.domain.subtype
  have he : ∀ u, e u = shift T u := fun u => by simp [e, shift]
  have hefun : (shift T) = ⇑e := funext fun u => (he u).symm
  have hdense' : DenseRange e := by rw [← hefun]; exact hdense
  have hnorm : ∀ u, ‖f u‖ ≤ 1 * ‖e u‖ := by
    intro u
    have h := norm_shift T hsym u
    rw [he u, one_mul]
    have h1 : ‖(u : E)‖ ^ 2 ≤ ‖shift T u‖ ^ 2 := by rw [h]; nlinarith [sq_nonneg ‖T u‖]
    by_contra hc
    push_neg at hc
    have : ‖shift T u‖ ^ 2 < ‖f u‖ ^ 2 := by
      apply pow_lt_pow_left₀ hc (norm_nonneg _) (by norm_num)
    exact absurd h1 (not_le.2 (by simpa [f] using this))
  let R : E →L[ℂ] E := f.extendOfNorm e
  have hR : ∀ u : T.domain, R (shift T u) = (u : E) := by
    intro u
    rw [← he u]
    exact LinearMap.extendOfNorm_eq hdense' ⟨1, hnorm⟩ u
  refine ⟨R, hR, ?_⟩
  set B : Set E := {x : E | ∃ u : T.domain, (u : E) = x ∧ ‖(u : E)‖ ^ 2 + ‖T u‖ ^ 2 < 1} with hB
  have hBeq : B = R '' (Metric.ball 0 1 ∩ Set.range (shift T)) := by
    ext x
    constructor
    · rintro ⟨u, rfl, hu⟩
      refine ⟨shift T u, ⟨?_, u, rfl⟩, hR u⟩
      rw [Metric.mem_ball, dist_zero_right]
      have := norm_shift T hsym u
      by_contra hc
      push_neg at hc
      nlinarith [norm_nonneg (shift T u)]
    · rintro ⟨y, ⟨hy, u, rfl⟩, rfl⟩
      refine ⟨u, (hR u).symm, ?_⟩
      rw [Metric.mem_ball, dist_zero_right] at hy
      rw [← norm_shift T hsym u]
      nlinarith [norm_nonneg (shift T u)]
  refine (isCompactOperator_iff_isCompact_closure_image_ball R.toLinearMap one_pos).trans ?_
  constructor
  · intro hc
    rw [hBeq]
    exact TotallyBounded.subset ((Set.image_mono Set.inter_subset_left).trans subset_closure)
      hc.totallyBounded
  · intro hb
    have hcl : R '' Metric.ball 0 1 ⊆ closure B := by
      rw [hBeq]
      have h1 : Metric.ball (0:E) 1 ⊆ closure (Metric.ball 0 1 ∩ Set.range (shift T)) :=
        hdense.open_subset_closure_inter Metric.isOpen_ball
      calc R '' Metric.ball 0 1 ⊆ R '' closure (Metric.ball 0 1 ∩ Set.range (shift T)) :=
            Set.image_mono h1
        _ ⊆ closure (R '' (Metric.ball 0 1 ∩ Set.range (shift T))) :=
            image_closure_subset_closure_image R.continuous
    have hcc : IsCompact (closure B) := hb.closure.isCompact_of_isClosed isClosed_closure
    exact hcc.of_isClosed_subset isClosed_closure (closure_minimal hcl isClosed_closure)

end SON4

theorem OMA.solution : type_of% @OMA.S_mo_46870.main := by
  intro E _ _ _ T hT hsym hdense
  exact ⟨SON4.part1 T hsym hdense, fun A C h => SON4.comm_closure T hT A C h⟩
