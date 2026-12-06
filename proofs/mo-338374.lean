import OMAStatements.S_mo_338374
import Mathlib

open OMA.S_mo_338374

lemma series_semidirect (H : GrpCat.{0}) (hH : HasSplitSeries H) :
    ∀ K : GrpCat.{0}, HasSplitSeries K → ∀ φ : K →* MulAut H,
      HasSplitSeries (GrpCat.of (H ⋊[φ] K)) := by
  intro K hK
  induction hK with
  | simple K hfin hsimp =>
    intro φ
    refine HasSplitSeries.peel (G := GrpCat.of (H ⋊[φ] K)) (S := K)
      (SemidirectProduct.rightHom) (SemidirectProduct.inr) ?_ hfin hsimp ?_
    · intro x; exact SemidirectProduct.rightHom_inr x
    · refine HasSplitSeries.iso (G := H) ?_ hH
      exact (MonoidHom.ofInjective SemidirectProduct.inl_injective).trans
        (MulEquiv.subgroupCongr SemidirectProduct.range_inl_eq_ker_rightHom)
  | iso e _ ih =>
    intro φ'
    have := ih (φ'.comp e.toMonoidHom)
    exact HasSplitSeries.iso (SemidirectProduct.congr (MulEquiv.refl _) e
      (fun g => by ext; rfl)) this
  | peel p s hs hfin hsimp hker ih =>
    intro φ
    let P : (H ⋊[φ] _) →* _ := p.comp SemidirectProduct.rightHom
    let σ : _ →* (H ⋊[φ] _) := SemidirectProduct.inr.comp s
    refine HasSplitSeries.peel P σ ?_ hfin hsimp ?_
    · intro x
      show p (SemidirectProduct.rightHom (SemidirectProduct.inr (s x))) = x
      rw [SemidirectProduct.rightHom_inr]; exact hs x
    · let φ' : p.ker →* MulAut H := φ.comp p.ker.subtype
      have h1 := ih φ'
      let ψ : (H ⋊[φ'] p.ker) →* (H ⋊[φ] _) :=
        SemidirectProduct.map (MonoidHom.id H) p.ker.subtype (fun g => rfl)
      have hmem : ∀ x, ψ x ∈ P.ker := by
        intro x
        rw [MonoidHom.mem_ker]
        show p x.right.1 = 1
        exact x.right.2
      have hbij : Function.Bijective (ψ.codRestrict P.ker hmem) := by
        constructor
        · intro x y hxy
          have h2 := congrArg Subtype.val hxy
          have h3 : ψ x = ψ y := h2
          have hl : x.left = y.left := congrArg (fun z : H ⋊[φ] _ => z.left) h3
          have hr : x.right.1 = y.right.1 := congrArg (fun z : H ⋊[φ] _ => z.right) h3
          exact SemidirectProduct.ext hl (Subtype.ext hr)
        · rintro ⟨y, hy⟩
          have hy' : p y.right = 1 := hy
          refine ⟨⟨y.left, ⟨y.right, hy'⟩⟩, ?_⟩
          apply Subtype.ext
          rfl
      exact HasSplitSeries.iso (G := GrpCat.of (H ⋊[φ'] p.ker)) (H := GrpCat.of P.ker)
        (MulEquiv.ofBijective _ hbij) h1

theorem OMA.solution : type_of% @OMA.S_mo_338374.main := by
  intro G
  constructor
  · intro h
    induction h with
    | simple G hf hs => exact HasSplitSeries.simple G hf hs
    | iso e _ ih => exact HasSplitSeries.iso e ih
    | semidirect φ _ _ ihH ihK => exact series_semidirect _ ihH _ ihK φ
  · intro h
    induction h with
    | simple G hf hs => exact Generated.simple G hf hs
    | iso e _ ih => exact Generated.iso e ih
    | peel p s hs hfin hsimp hker ih =>
      let E : GroupExtension p.ker _ _ :=
        { inl := p.ker.subtype
          rightHom := p
          inl_injective := Subtype.val_injective
          range_inl_eq_ker_rightHom := Subgroup.range_subtype _
          rightHom_surjective := fun x => ⟨s x, hs x⟩ }
      let spl : E.Splitting := { s with rightInverse_rightHom := hs }
      exact Generated.iso (G := GrpCat.of (p.ker ⋊[spl.conjAct] _)) spl.semidirectProductMulEquiv
        (Generated.semidirect spl.conjAct ih (Generated.simple _ hfin hsimp))
