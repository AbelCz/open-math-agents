import OMAStatements.S_arxiv_2610_04634
import Mathlib

namespace OMA.S_arxiv_2610_04634

open FreeGroup

private lemma pw (w : Bool × Bool) (k : ℕ) (g : FreeGroup Bool)
    (hg : g ∉ startsWith (w.1, !w.2)) : FreeGroup.mk [w] ^ (k + 1) * g ∈ startsWith w := by
  induction k with
  | zero => rw [zero_add, pow_one]; exact startsWith_mk_mul g hg
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    apply startsWith_mk_mul
    intro hmem
    have hd : Disjoint (startsWith w) (startsWith (w.1, !w.2)) := by
      rw [startsWith.disjoint_iff_ne]
      intro h
      have := congrArg Prod.snd h
      simp at this
    exact Set.disjoint_left.mp hd ih hmem

private lemma inj (K : ℤ) (hK : K ≠ 0) :
    Function.Injective (FreeGroup.lift (fun i : Bool => if i then h ^ K else x)) := by
  let a : Bool → FreeGroup Bool := fun i => if i then h ^ K else x
  let s : Bool → Bool := fun i => if i then decide (0 < K) else true
  let m : Bool → ℕ := fun i => if i then K.natAbs - 1 else 0
  have ha : ∀ i, a i = FreeGroup.mk [(i, s i)] ^ (m i + 1) := by
    intro i
    cases i
    · show x = FreeGroup.mk [(false, true)] ^ (0 + 1)
      rw [zero_add, pow_one]; rfl
    · show h ^ K = FreeGroup.mk [(true, decide (0 < K))] ^ (K.natAbs - 1 + 1)
      have h1 : K.natAbs - 1 + 1 = K.natAbs := by omega
      rw [h1]
      by_cases hpos : 0 < K
      · have : FreeGroup.mk [(true, decide (0 < K))] = h := by simp [hpos]; rfl
        rw [this, ← zpow_natCast, Int.natCast_natAbs, abs_of_pos hpos]
      · have : FreeGroup.mk [(true, decide (0 < K))] = h⁻¹ := by simp [hpos]; rfl
        have hneg : K < 0 := by omega
        rw [this, inv_pow, ← zpow_natCast, ← zpow_neg, Int.natCast_natAbs, abs_of_neg hneg,
          neg_neg]
  have hainv : ∀ i, (a i)⁻¹ = FreeGroup.mk [(i, !s i)] ^ (m i + 1) := by
    intro i
    rw [ha, ← inv_pow]
    rfl
  refine FreeGroup.injective_lift_of_ping_pong a (fun i => startsWith (i, s i))
    (fun i => startsWith (i, !s i)) ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    exact ⟨FreeGroup.mk [(i, s i)], by simp [startsWith]⟩
  · intro i j hij
    show Disjoint (startsWith _) (startsWith _)
    rw [startsWith.disjoint_iff_ne]
    intro h
    exact hij (congrArg Prod.fst h)
  · intro i j hij
    show Disjoint (startsWith _) (startsWith _)
    rw [startsWith.disjoint_iff_ne]
    intro h
    exact hij (congrArg Prod.fst h)
  · intro i j
    rw [startsWith.disjoint_iff_ne]
    intro h
    have h1 : i = j := congrArg Prod.fst h
    subst h1
    have := congrArg Prod.snd h
    simp at this
  · intro i
    rintro _ ⟨g, hg, rfl⟩
    show a i * g ∈ _
    rw [ha]
    exact pw (i, s i) (m i) g hg
  · intro i
    rintro _ ⟨g, hg, rfl⟩
    show (a i)⁻¹ * g ∈ _
    rw [hainv]
    apply pw (i, !s i) (m i) g
    simpa using hg

end OMA.S_arxiv_2610_04634

open OMA.S_arxiv_2610_04634 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_04634.main := by
  intro p N hN
  have hK : -N ≠ 0 := neg_ne_zero.mpr hN
  have hg := inj (-N) hK
  set γ := FreeGroup.lift (fun i : Bool => if i then h ^ (-N) else x) with hγ
  let τ : FreeGroup Bool →* FreeGroup Bool := FreeGroup.lift fun i => if i then h * x ^ (-p) else x
  let τ' : FreeGroup Bool →* FreeGroup Bool := FreeGroup.lift fun i => if i then h * x ^ p else x
  let σ : FreeGroup Bool →* FreeGroup Bool := FreeGroup.lift fun i => if i then h else h * x
  let σ' : FreeGroup Bool →* FreeGroup Bool := FreeGroup.lift fun i => if i then h else h⁻¹ * x
  have hτ : τ'.comp τ = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro i
    cases i <;> simp [τ, τ', x, h]
  have hσ : σ'.comp σ = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro i
    cases i <;> simp [σ, σ', x, h]
  have hτinj : Function.Injective τ :=
    Function.LeftInverse.injective (g := τ') (fun z => DFunLike.congr_fun hτ z)
  have hσinj : Function.Injective σ :=
    Function.LeftInverse.injective (g := σ') (fun z => DFunLike.congr_fun hσ z)
  have hlow : lowerEnd p N = γ.comp τ := by
    apply FreeGroup.ext_hom
    intro i
    cases i <;> simp [lowerEnd, τ, γ, x, h]
  have hup : upperEnd N = σ.comp γ := by
    apply FreeGroup.ext_hom
    intro i
    cases i <;> simp [upperEnd, σ, γ, x, h]
  have hlinj : Function.Injective (lowerEnd p N) := by
    rw [hlow]; exact hg.comp hτinj
  have e1 : lowerEnd p N (h * x⁻¹ * h⁻¹ * x) = h ^ (-N) * x⁻¹ * h ^ N * x := by
    simp [lowerEnd, x, h]
    group
  refine ⟨hlinj, ?_, e1, ?_, ?_⟩
  · rw [hup]; exact hσinj.comp hg
  · simp [upperEnd, x, h]
    group
  · intro n hn
    by_contra hne
    rw [← e1] at hn
    have h1 : (lowerEnd p N (h * x⁻¹ * h⁻¹ * x)) ^ n.natAbs = 1 := by
      rcases Int.natAbs_eq n with h2 | h2
      · rw [h2, zpow_natCast] at hn; exact hn
      · rw [h2, zpow_neg, zpow_natCast, inv_eq_one] at hn; exact hn
    have h3 : lowerEnd p N (h * x⁻¹ * h⁻¹ * x) = 1 := by
      have := pow_left_injective (M := FreeGroup Bool) (Int.natAbs_ne_zero.mpr hne)
      apply this
      simp only [one_pow]
      exact h1
    have h4 : h * x⁻¹ * h⁻¹ * x = 1 := hlinj (h3.trans (map_one _).symm)
    revert h4
    decide
