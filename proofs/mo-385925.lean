import OMAStatements.S_mo_385925
open OMA.S_mo_385925

theorem OMA.solution : type_of% @OMA.S_mo_385925.main := by
  intro k L _ _ _ h D
  have hD : D = commutators k L := rfl
  have hbr : ∀ (a : L) (d : L), d ∈ D → ⁅a, d⁆ = 0 := by
    intro a d hd
    rw [hD, commutators] at hd
    induction hd using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨⟨u, v⟩, rfl⟩ := hz
      exact h a u v
    | zero => simp
    | add u v _ _ hu hv => rw [lie_add, hu, hv, add_zero]
    | smul c u _ hu => rw [lie_smul, hu, smul_zero]
  have hbr' : ∀ (a : L) (d : L), d ∈ D → ⁅d, a⁆ = 0 := by
    intro a d hd; rw [← lie_skew, hbr a d hd, neg_zero]
  have hmem : ∀ x y : L, ⁅x, y⁆ ∈ D := fun x y => Submodule.subset_span ⟨(x, y), rfl⟩
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective D.mkQ (Submodule.range_mkQ D)
  have hs' : ∀ q, D.mkQ (s q) = q := fun q => by
    have := congrArg (fun f => f q) hs
    simpa using this
  have hmemx : ∀ x : L, x - s (D.mkQ x) ∈ D := by
    intro x
    have : D.mkQ (x - s (D.mkQ x)) = 0 := by rw [map_sub, hs']; simp
    exact (Submodule.Quotient.mk_eq_zero D).1 this
  let f : L →ₗ[k] ((L ⧸ D) × D) :=
    LinearMap.prod D.mkQ (LinearMap.codRestrict D (LinearMap.id - s ∘ₗ D.mkQ) hmemx)
  let g : ((L ⧸ D) × D) →ₗ[k] L := s ∘ₗ LinearMap.fst k (L ⧸ D) D + D.subtype ∘ₗ LinearMap.snd k (L ⧸ D) D
  have hfg : f ∘ₗ g = LinearMap.id := by
    have hd0 : ∀ d : D, D.mkQ (d : L) = 0 := fun d => (Submodule.Quotient.mk_eq_zero D).2 d.2
    refine LinearMap.ext (fun ⟨q, d⟩ => Prod.ext ?_ (Subtype.ext ?_))
    · show D.mkQ (s q + (d : L)) = q
      rw [map_add, hs', hd0, add_zero]
    · show (s q + (d : L)) - s (D.mkQ (s q + (d : L))) = d
      rw [map_add, hs', hd0, add_zero]
      abel
  have hgf : g ∘ₗ f = LinearMap.id := by
    ext x
    simp [f, g, hmemx]
  refine ⟨s, LinearEquiv.ofLinear f g hfg hgf, hs', ?_, ?_⟩
  · intro x; rfl
  · intro x y
    have key : ⁅x, y⁆ = ⁅s (D.mkQ x), s (D.mkQ y)⁆ := by
      have hx := hmemx x
      have hy := hmemx y
      set d1 := x - s (D.mkQ x) with hd1
      set d2 := y - s (D.mkQ y) with hd2
      have ex : x = s (D.mkQ x) + d1 := by rw [hd1]; abel
      have ey : y = s (D.mkQ y) + d2 := by rw [hd2]; abel
      calc ⁅x, y⁆ = ⁅s (D.mkQ x) + d1, s (D.mkQ y) + d2⁆ := by rw [← ex, ← ey]
        _ = _ := by
          rw [add_lie, lie_add, lie_add, hbr _ _ hy, hbr' _ _ hx, hbr' _ _ hx]
          simp
    have h0 : D.mkQ ⁅x, y⁆ = 0 := by
      exact (Submodule.Quotient.mk_eq_zero D).2 (hmem x y)
    refine ⟨?_, ?_⟩
    · show D.mkQ ⁅x, y⁆ = 0
      exact h0
    · show (⁅x, y⁆ - s (D.mkQ ⁅x, y⁆) : L) = _
      rw [h0, map_zero, sub_zero, key]
