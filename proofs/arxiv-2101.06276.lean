import OMAStatements.S_arxiv_2101_06276
import Mathlib

-- Credit: @AbelCz

open OMA.S_arxiv_2101_06276 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2101_06276.main := by
  intro K G V _ _ _ _ _ _ _ ρ g h
  let α : V →ₗ[K] V × V × V × V :=
    LinearMap.prod LinearMap.id (LinearMap.prod LinearMap.id (LinearMap.prod LinearMap.id LinearMap.id))
  let β : V →ₗ[K] V × V × V × V :=
    LinearMap.prod LinearMap.id (LinearMap.prod (ρ g) (LinearMap.prod 0 0))
  let γ : V →ₗ[K] V × V × V × V :=
    LinearMap.prod 0 (LinearMap.prod 0 (LinearMap.prod LinearMap.id (ρ h)))
  let Φ : V × V × V →ₗ[K] V × V × V × V := α.coprod (β.coprod γ)
  have hΦ : ∀ u v w, Φ (u, v, w) = (u + v, u + ρ g v, u + w, u + ρ h w) := by
    intro u v w
    simp [Φ, α, β, γ]
  have hW : Submodule.span K (rel ρ g h) = LinearMap.range Φ := by
    apply le_antisymm
    · apply Submodule.span_le.2
      rintro x ⟨v, hx | hx | hx⟩
      · exact ⟨(v, 0, 0), by rw [hΦ]; simp [hx]⟩
      · exact ⟨(0, v, 0), by rw [hΦ]; simp [hx]⟩
      · exact ⟨(0, 0, v), by rw [hΦ]; simp [hx]⟩
    · rintro _ ⟨⟨u, v, w⟩, rfl⟩
      rw [hΦ]
      have h1 : ((u, u, u, u) : V × V × V × V) ∈ Submodule.span K (rel ρ g h) :=
        Submodule.subset_span ⟨u, Or.inl rfl⟩
      have h2 : ((v, ρ g v, 0, 0) : V × V × V × V) ∈ Submodule.span K (rel ρ g h) :=
        Submodule.subset_span ⟨v, Or.inr (Or.inl rfl)⟩
      have h3 : ((0, 0, w, ρ h w) : V × V × V × V) ∈ Submodule.span K (rel ρ g h) :=
        Submodule.subset_span ⟨w, Or.inr (Or.inr rfl)⟩
      have := Submodule.add_mem _ (Submodule.add_mem _ h1 h2) h3
      convert this using 1
      simp [Prod.ext_iff]
  -- kernel of Φ
  set Kg := LinearMap.ker (ρ g - 1) with hKg
  set Kh := LinearMap.ker (ρ h - 1) with hKh
  have memg : ∀ v, v ∈ Kg ↔ ρ g v = v := fun v => by simp [Kg, sub_eq_zero]
  have memh : ∀ v, v ∈ Kh ↔ ρ h v = v := fun v => by simp [Kh, sub_eq_zero]
  let ι : V →ₗ[K] V × V × V :=
    LinearMap.prod (-LinearMap.id) (LinearMap.prod LinearMap.id LinearMap.id)
  have hι : Function.Injective ι := fun a b hab => by
    have := congrArg (fun x => x.2.1) hab
    simpa [ι] using this
  have hkerEq : LinearMap.ker Φ = Submodule.map ι (Kg ⊓ Kh) := by
    ext ⟨u, v, w⟩
    rw [LinearMap.mem_ker, hΦ]
    constructor
    · intro h0
      simp only [Prod.ext_iff, Prod.mk_zero_zero, Prod.fst_zero, Prod.snd_zero] at h0
      obtain ⟨h1, h2, h3, h4⟩ := h0
      have hv : v = -u := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact h1
      have hw : w = -u := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact h3
      have hvw : w = v := by rw [hv, hw]
      refine ⟨v, ⟨(memg v).2 ?_, (memh v).2 ?_⟩, ?_⟩
      · have : ρ g v = -u := by
          have := h2; rw [add_comm] at this; exact eq_neg_of_add_eq_zero_left this
        rw [this, hv]
      · have : ρ h w = -u := by
          have := h4; rw [add_comm] at this; exact eq_neg_of_add_eq_zero_left this
        rw [← hvw, this, hw]
      · simp [ι, hv, hvw]
    · rintro ⟨x, ⟨hx1, hx2⟩, hx⟩
      have hx1' := (memg x).1 hx1
      have hx2' := (memh x).1 hx2
      simp only [ι, LinearMap.prod_apply, Pi.prod, LinearMap.neg_apply, LinearMap.id_apply,
        Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl, rfl⟩ := hx
      simp [hx1', hx2']
  have hker : Module.finrank K (LinearMap.ker Φ) = Module.finrank K ↥(Kg ⊓ Kh) := by
    rw [hkerEq]
    exact (Submodule.equivMapOfInjective ι hι _).finrank_eq.symm
  rw [FiniteDimensional.nonempty_linearEquiv_iff_finrank_eq]
  rw [Module.finrank_prod, Module.finrank_prod]
  have q0 := Submodule.finrank_quotient_add_finrank (Submodule.span K (rel ρ g h))
  have hΦr := LinearMap.finrank_range_add_finrank_ker Φ
  have hN3 : Module.finrank K (V × V × V) = 3 * Module.finrank K V := by
    simp [Module.finrank_prod]; ring
  have hN4 : Module.finrank K (V × V × V × V) = 4 * Module.finrank K V := by
    simp [Module.finrank_prod]; ring
  rw [hW] at q0 ⊢
  rw [hN4] at q0
  rw [hN3] at hΦr
  have rg : Module.finrank K (LinearMap.range (ρ g - 1)) + Module.finrank K Kg = Module.finrank K V :=
    LinearMap.finrank_range_add_finrank_ker (ρ g - 1)
  have rh : Module.finrank K (LinearMap.range (ρ h - 1)) + Module.finrank K Kh = Module.finrank K V :=
    LinearMap.finrank_range_add_finrank_ker (ρ h - 1)
  have q1 := Submodule.finrank_quotient_add_finrank (LinearMap.range (ρ g - 1))
  have q2 := Submodule.finrank_quotient_add_finrank (LinearMap.range (ρ h - 1))
  have q3 := Submodule.finrank_quotient_add_finrank (Kg ⊔ Kh)
  have s1 := Submodule.finrank_sup_add_finrank_inf_eq Kg Kh
  omega
