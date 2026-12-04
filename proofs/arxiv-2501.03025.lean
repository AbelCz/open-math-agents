import OMAStatements.S_arxiv_2501_03025
import Mathlib
-- Credit: @AbelCz
open scoped InnerProductSpace

theorem inner_span_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {J : Type*} (b : J → E) (x : E) (hx : ∀ j, ⟪x, b j⟫_ℝ = 0) :
    ∀ y ∈ Submodule.span ℝ (Set.range b), ⟪x, y⟫_ℝ = 0 := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem z hz => obtain ⟨j, rfl⟩ := hz; exact hx j
  | zero => simp
  | add u v _ _ hu hv => rw [inner_add_right, hu, hv, add_zero]
  | smul r u _ hu => rw [inner_smul_right, hu, mul_zero]

theorem half_equiv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {I J : Type*} (a a' : I → E) (b b' : J → E)
    (h : ∀ i j, ⟪a i, b j⟫_ℝ = ⟪a' i, b' j⟫_ℝ)
    (ha : Submodule.span ℝ (Set.range a) = ⊤) (hb : Submodule.span ℝ (Set.range b) = ⊤) :
    ∃ e : E ≃ₗ[ℝ] E, ∀ i, e (a' i) = a i := by
  classical
  set Φ := Finsupp.linearCombination ℝ a with hΦ
  set Φ' := Finsupp.linearCombination ℝ a' with hΦ'
  have K1 : LinearMap.ker Φ' ≤ LinearMap.ker Φ := by
    intro c hc
    rw [LinearMap.mem_ker] at hc ⊢
    have h0 : ∀ j, ⟪Φ c, b j⟫_ℝ = 0 := by
      intro j
      have e1 : ⟪Φ c, b j⟫_ℝ = c.sum (fun i r => r * ⟪a i, b j⟫_ℝ) := by
        simp [hΦ, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_smul_left]
      have e2 : ⟪Φ' c, b' j⟫_ℝ = c.sum (fun i r => r * ⟪a' i, b' j⟫_ℝ) := by
        simp [hΦ', Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_smul_left]
      have : ⟪Φ' c, b' j⟫_ℝ = 0 := by rw [hc]; simp
      rw [e1]; rw [e2] at this
      simpa [h] using this
    have := inner_span_zero b (Φ c) h0 (Φ c) (by rw [hb]; trivial)
    exact inner_self_eq_zero.mp this
  let H : LinearMap.range Φ' →ₗ[ℝ] E :=
    (Submodule.liftQ (LinearMap.ker Φ') Φ K1).comp (LinearMap.quotKerEquivRange Φ').symm.toLinearMap
  have hH : ∀ c, H ⟨Φ' c, LinearMap.mem_range_self _ c⟩ = Φ c := by
    intro c
    have : (LinearMap.quotKerEquivRange Φ').symm ⟨Φ' c, LinearMap.mem_range_self _ c⟩
        = Submodule.Quotient.mk c := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    simp [H, this]
  have hHs : Function.Surjective H := by
    intro x
    have : x ∈ LinearMap.range Φ := by rw [hΦ, Finsupp.range_linearCombination, ha]; trivial
    obtain ⟨c, rfl⟩ := this
    exact ⟨_, hH c⟩
  have hfr : Module.finrank ℝ (LinearMap.range Φ') = Module.finrank ℝ E := by
    apply le_antisymm (Submodule.finrank_le _)
    exact LinearMap.finrank_le_finrank_of_surjective hHs
  have htop : LinearMap.range Φ' = ⊤ := Submodule.eq_top_of_finrank_eq hfr
  let S : E →ₗ[ℝ] E := H.comp (LinearEquiv.ofTop _ htop).symm.toLinearMap
  have hS : ∀ i, S (a' i) = a i := by
    intro i
    have hm : a' i ∈ LinearMap.range Φ' := ⟨Finsupp.single i 1, by simp [hΦ']⟩
    have := hH (Finsupp.single i 1)
    have e1 : Φ (Finsupp.single i 1) = a i := by simp [hΦ]
    have e2 : (⟨Φ' (Finsupp.single i 1), LinearMap.mem_range_self _ _⟩ : LinearMap.range Φ')
        = ⟨a' i, hm⟩ := by simp [hΦ']
    rw [e1, e2] at this
    have e3 : (LinearEquiv.ofTop _ htop).symm (a' i) = ⟨a' i, hm⟩ := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    show H ((LinearEquiv.ofTop _ htop).symm (a' i)) = a i
    rw [e3]; exact this
  have hSs : Function.Surjective S := by
    intro x
    obtain ⟨y, rfl⟩ := hHs x
    refine ⟨(LinearEquiv.ofTop _ htop) y, ?_⟩
    show H ((LinearEquiv.ofTop _ htop).symm ((LinearEquiv.ofTop _ htop) y)) = H y
    rw [LinearEquiv.symm_apply_apply]
  have hSi : Function.Injective S := LinearMap.injective_iff_surjective.mpr hSs
  exact ⟨LinearEquiv.ofBijective S ⟨hSi, hSs⟩, fun i => hS i⟩

open OMA.S_arxiv_2501_03025 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2501_03025.main := by
  intro E _ _ _ C _ _ A B A' B' _ _ _ _ hA hB g q h
  obtain ⟨e1, he1⟩ := half_equiv (fun x : A => (x : E)) (fun x : A => (g x : E))
    (fun x : B => (x : E)) (fun x : B => (q x : E)) h
    (by simpa using hA) (by simpa using hB)
  obtain ⟨e2, he2⟩ := half_equiv (fun x : B => (x : E)) (fun x : B => (q x : E))
    (fun x : A => (x : E)) (fun x : A => (g x : E)) (fun i j => by rw [real_inner_comm, h j i, real_inner_comm])
    (by simpa using hB) (by simpa using hA)
  have hG : ∀ a : A, e1.symm (a : E) = g a := by
    intro a; rw [LinearEquiv.symm_apply_eq]; exact (he1 a).symm
  have hQ : ∀ b : B, e2.symm (b : E) = q b := by
    intro b; rw [LinearEquiv.symm_apply_eq]; exact (he2 b).symm
  have key : ∀ x y : E, ⟪e1.symm x, e2.symm y⟫_ℝ = ⟪x, y⟫_ℝ := by
    intro x y
    have hx : x ∈ Submodule.span ℝ A := by rw [hA]; trivial
    have hy : y ∈ Submodule.span ℝ B := by rw [hB]; trivial
    induction hx using Submodule.span_induction with
    | mem a ha =>
      induction hy using Submodule.span_induction with
      | mem b hb => rw [hG ⟨a, ha⟩, hQ ⟨b, hb⟩]; exact (h ⟨a, ha⟩ ⟨b, hb⟩).symm
      | zero => simp
      | add u v _ _ hu hv => simp only [map_add, inner_add_right, hu, hv]
      | smul r u _ hu => simp only [map_smul, inner_smul_right, hu]
    | zero => simp
    | add u v _ _ hu hv => simp only [map_add, inner_add_left, hu, hv]
    | smul r u _ hu => simp only [map_smul, inner_smul_left, hu]
  refine ⟨e1.symm, e2.symm, hG, hQ, ?_⟩
  ext y
  apply ext_inner_left ℝ
  intro x
  rw [LinearMap.adjoint_inner_right]
  simp only [LinearEquiv.coe_coe]
  have := key (e1 x) y
  simpa using this
