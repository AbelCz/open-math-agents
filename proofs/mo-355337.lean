import OMAStatements.S_mo_355337
import Mathlib
open Polynomial

namespace OMA.Aux
noncomputable section

abbrev F := RatFunc ℚ

lemma amap_inj : Function.Injective (algebraMap ℚ[X] F) := IsFractionRing.injective ℚ[X] F

lemma coprime_eval {a b : ℚ[X]} (h : IsCoprime a b) (t : ℚ) (ha : a.eval t = 0) (hb : b.eval t = 0) :
    False := by
  obtain ⟨u, v, huv⟩ := h
  have := congrArg (Polynomial.eval t) huv
  simp [ha, hb] at this

lemma clear (r : F) (m e : ℚ[X]) (h : algebraMap ℚ[X] F m * r ^ 2 = algebraMap ℚ[X] F e) :
    ∃ a b : ℚ[X], IsCoprime a b ∧ b ≠ 0 ∧ r = algebraMap ℚ[X] F a / algebraMap ℚ[X] F b ∧
      m * a ^ 2 = e * b ^ 2 := by
  refine ⟨r.num, r.denom, RatFunc.isCoprime_num_denom r, RatFunc.denom_ne_zero r,
    (RatFunc.num_div_denom r).symm, ?_⟩
  have hb : algebraMap ℚ[X] F r.denom ≠ 0 := by
    intro h0
    exact RatFunc.denom_ne_zero r (amap_inj (by simpa using h0))
  apply amap_inj
  have hr : r = algebraMap ℚ[X] F r.num / algebraMap ℚ[X] F r.denom := (RatFunc.num_div_denom r).symm
  rw [hr] at h
  simp only [map_mul, map_pow]
  field_simp at h
  linear_combination h

def cA : F := -(1 + RatFunc.X ^ 2)

lemma cA_eq : cA = algebraMap ℚ[X] F (-(1 + X ^ 2)) := by
  simp [cA, RatFunc.algebraMap_X]

lemma no_sqrt (r : F) : r ^ 2 ≠ cA + 0 * r := by
  intro h
  have h' : algebraMap ℚ[X] F 1 * r ^ 2 = algebraMap ℚ[X] F (-(1 + X ^ 2)) := by
    rw [← cA_eq, h]; simp
  obtain ⟨a, b, hab, hb, -, he⟩ := clear r 1 _ h'
  have h0 := congrArg (Polynomial.eval 0) he
  simp at h0
  have ha0 : a.eval 0 = 0 := by nlinarith [sq_nonneg (a.eval 0), sq_nonneg (b.eval 0)]
  have hb0 : b.eval 0 = 0 := by nlinarith [sq_nonneg (a.eval 0), sq_nonneg (b.eval 0)]
  exact coprime_eval hab 0 ha0 hb0

lemma no_sqrt_two (q : ℚ) : q ^ 2 ≠ 2 := by
  intro h
  have h2 : Real.sqrt 2 = ((|q| : ℚ) : ℝ) := by
    have : ((q : ℝ)) ^ 2 = 2 := by exact_mod_cast h
    rw [← this, Real.sqrt_sq_eq_abs]; push_cast; rfl
  exact (irrational_sqrt_two.ne_rat _) h2

lemma im_zero (g : F) (e : ℚ) (h : (1 + RatFunc.X ^ 2) * g ^ 2 = algebraMap ℚ F e) : g = 0 := by
  have h' : algebraMap ℚ[X] F (1 + X ^ 2) * g ^ 2 = algebraMap ℚ[X] F (C e) := by
    rw [show algebraMap ℚ[X] F (C e) = algebraMap ℚ F e from
      (IsScalarTower.algebraMap_apply ℚ ℚ[X] F e).symm, ← h]
    simp [RatFunc.algebraMap_X]
  obtain ⟨a, b, hab, hb, hg, he⟩ := clear g _ _ h'
  have h0 := congrArg (Polynomial.eval 0) he
  have h1 := congrArg (Polynomial.eval 1) he
  simp at h0 h1
  by_contra hg0
  have hb0 : b.eval 0 ≠ 0 := by
    intro hb0
    refine coprime_eval hab 0 ?_ hb0
    rw [hb0] at h0; simpa using h0
  have hb1 : b.eval 1 ≠ 0 := by
    intro hb1
    refine coprime_eval hab 1 ?_ hb1
    rw [hb1] at h1; simpa using h1
  have ha1 : a.eval 1 ≠ 0 := by
    intro ha1
    rw [ha1] at h1
    have he0 : e = 0 := by
      have : e * eval 1 b ^ 2 = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd (pow_eq_zero_iff (two_ne_zero) |>.mp h) hb1
    rw [he0] at he
    have : a = 0 := by
      have h2 : (1 + X ^ 2 : ℚ[X]) * a ^ 2 = 0 := by rw [he]; simp
      rcases mul_eq_zero.mp h2 with h | h
      · exfalso
        have := congrArg (Polynomial.eval 0) h
        simp at this
      · exact pow_eq_zero_iff (two_ne_zero) |>.mp h
    apply hg0; rw [hg, this]; simp
  apply no_sqrt_two (a.eval 0 * b.eval 1 / (b.eval 0 * a.eval 1))
  field_simp
  have : e = (a.eval 0) ^ 2 / (b.eval 0) ^ 2 := by field_simp; linarith
  rw [this] at h1
  field_simp at h1
  linarith

lemma const_of_alg (r : F) (hr : IsAlgebraic ℚ r) : ∃ c : ℚ, r = algebraMap ℚ F c := by
  have hi : IsIntegral ℚ r := hr.isIntegral
  have hi' : IsIntegral ℚ[X] r := hi.tower_top
  obtain ⟨p, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi'
  have hp : IsIntegral ℚ p := (isIntegral_algebraMap_iff amap_inj).mp hi
  obtain ⟨f, hf, hfp⟩ := hp
  have hcomp : f.comp p = 0 := by
    rw [← hfp]; simp [Polynomial.eval₂_eq_eval_map, Polynomial.comp, Polynomial.eval₂_eq_eval_map]
  rcases Polynomial.comp_eq_zero_iff.mp hcomp with h | ⟨_, h⟩
  · exact absurd h hf.ne_zero
  · refine ⟨p.coeff 0, ?_⟩
    rw [h]; simp

instance factK : Fact (∀ r : F, r ^ 2 ≠ cA + 0 * r) := ⟨no_sqrt⟩

abbrev KK := QuadraticAlgebra F cA 0

lemma KK_alg_rat (u : KK) (hu : IsAlgebraic ℚ u) : ∃ q : ℚ, u = algebraMap ℚ KK q := by
  have hinj : Function.Injective (algebraMap F KK) := (algebraMap F KK).injective
  have hs : IsAlgebraic ℚ (star u) := by
    obtain ⟨p, hp0, hp⟩ := hu
    refine ⟨p, hp0, ?_⟩
    have := Polynomial.aeval_algHom_apply ((starRingEnd KK).toRatAlgHom) u p
    rw [← starRingEnd_apply]
    simpa [hp] using this
  have ht : IsAlgebraic ℚ (algebraMap F KK (QuadraticAlgebra.trace u)) := by
    rw [QuadraticAlgebra.algebraMap_trace_eq_add_star]; exact hu.add hs
  have hn : IsAlgebraic ℚ (algebraMap F KK (QuadraticAlgebra.norm u)) := by
    rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star]; exact hu.mul hs
  obtain ⟨c, hc⟩ := const_of_alg _ ((isAlgebraic_algebraMap_iff hinj).mp ht)
  obtain ⟨d, hd⟩ := const_of_alg _ ((isAlgebraic_algebraMap_iff hinj).mp hn)
  rw [QuadraticAlgebra.trace_def] at hc
  rw [QuadraticAlgebra.norm_def] at hd
  have hre : u.re = algebraMap ℚ F (c / 2) := by
    rw [map_div₀, ← hc]; simp
  have him : u.im = 0 := by
    apply im_zero u.im (d - (c / 2) ^ 2)
    rw [map_sub, map_pow, ← hre, ← hd]; simp [cA]; ring
  refine ⟨c / 2, ?_⟩
  rw [IsScalarTower.algebraMap_apply ℚ F KK (c / 2), ← hre]
  ext
  · simp
  · rw [him]; simp

def xK : KK := algebraMap F KK RatFunc.X
def yK : KK := QuadraticAlgebra.omega

lemma xy_eq : xK ^ 2 + yK ^ 2 + 1 = 0 := by
  have h : yK ^ 2 = algebraMap F KK cA := by
    rw [pow_two, yK, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]; simp
  rw [h, xK, ← map_pow, ← map_add, ← map_one (algebraMap F KK), ← map_add]
  simp [cA]

instance essK : Algebra.EssFiniteType ℚ KK := by
  have : Algebra.EssFiniteType ℚ[X] F :=
    Algebra.EssFiniteType.of_isLocalization F (nonZeroDivisors ℚ[X])
  have : Algebra.EssFiniteType ℚ F := Algebra.EssFiniteType.comp ℚ ℚ[X] F
  exact Algebra.EssFiniteType.comp ℚ F KK

lemma trdegKK : Algebra.trdeg ℚ KK = 1 := by
  have h1 : Algebra.trdeg ℚ ℚ[X] = 1 := Polynomial.trdeg_of_isDomain
  have : Algebra.IsAlgebraic ℚ[X] F := IsLocalization.isAlgebraic _ (nonZeroDivisors ℚ[X])
  have h2 : Algebra.trdeg ℚ[X] F = 0 := trdeg_eq_zero
  have h3 : Algebra.trdeg F KK = 0 := trdeg_eq_zero
  have h4 := trdeg_add_eq ℚ ℚ[X] (A := F)
  have h5 := trdeg_add_eq ℚ F (A := KK)
  rw [← h5, ← h4, h1, h2, h3]; simp

lemma sq_mem_val (V : ValuationSubring KK) (t : KK) (h : t ^ 2 ∈ V) : t ∈ V := by
  rcases V.mem_or_inv_mem t with h1 | h1
  · exact h1
  · by_cases ht : t = 0
    · rw [ht]; exact V.zero_mem
    · have : t = t ^ 2 * t⁻¹ := by field_simp
      rw [this]; exact V.mul_mem _ _ h h1

lemma place_pair (V : ValuationSubring KK) (L : Type) [Field L] (p : V →+* L) :
    ∃ α β : L, α ^ 2 + β ^ 2 + 1 = 0 := by
  have key : ∀ (a b : KK) (ha : a ∈ V) (hb : b ∈ V), a ^ 2 + b ^ 2 + 1 = 0 →
      ∃ α β : L, α ^ 2 + β ^ 2 + 1 = 0 := by
    intro a b ha hb h
    refine ⟨p ⟨a, ha⟩, p ⟨b, hb⟩, ?_⟩
    have : (⟨a, ha⟩ : V) ^ 2 + ⟨b, hb⟩ ^ 2 + 1 = 0 := Subtype.ext (by simpa using h)
    have h3 := congrArg p this
    rw [map_add, map_add, map_pow, map_pow, map_one, map_zero] at h3
    exact h3
  have hxy := xy_eq
  by_cases hy : yK ∈ V
  · by_cases hx : xK ∈ V
    · exact key _ _ hx hy hxy
    · have hx0 : xK ≠ 0 := fun h => hx (h ▸ V.zero_mem)
      have hxi : xK⁻¹ ∈ V := (V.mem_or_inv_mem xK).resolve_left hx
      have e : (xK⁻¹) ^ 2 + (yK * xK⁻¹) ^ 2 + 1 = 0 := by
        field_simp; linear_combination hxy
      have ht : yK * xK⁻¹ ∈ V := V.mul_mem _ _ hy hxi
      exact key _ _ hxi ht e
  · have hy0 : yK ≠ 0 := fun h => hy (h ▸ V.zero_mem)
    have hyi : yK⁻¹ ∈ V := (V.mem_or_inv_mem yK).resolve_left hy
    have e : (xK * yK⁻¹) ^ 2 + (yK⁻¹) ^ 2 + 1 = 0 := by
      field_simp; linear_combination hxy
    have ht : xK * yK⁻¹ ∈ V := by
      apply sq_mem_val
      have : (xK * yK⁻¹) ^ 2 = -(yK⁻¹) ^ 2 - 1 := by linear_combination e
      rw [this]
      exact sub_mem (neg_mem (pow_mem hyi 2)) (one_mem V)
    exact key _ _ ht hyi e

lemma place_root (V : ValuationSubring KK) (L : Type) [Field L] [Algebra ℚ L]
    [Algebra.IsAlgebraic ℚ L] (p : V →+* L) :
    ∃ g : ℚ[X], (∀ q : ℚ, g.eval q ≠ 0) ∧ ∃ γ : L, aeval γ g = 0 := by
  obtain ⟨α, β, h⟩ := place_pair V L p
  have hγ : ∃ γ : L, γ ∉ (algebraMap ℚ L).range := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨a, rfl⟩ := hcon α
    obtain ⟨b, rfl⟩ := hcon β
    have h2 : a ^ 2 + b ^ 2 + 1 = 0 := by
      apply (algebraMap ℚ L).injective
      rw [map_add, map_add, map_pow, map_pow, map_one, map_zero]
      exact h
    nlinarith [sq_nonneg a, sq_nonneg b]
  obtain ⟨γ, hγ⟩ := hγ
  have hint : IsIntegral ℚ γ := (Algebra.IsAlgebraic.isAlgebraic γ).isIntegral
  refine ⟨minpoly ℚ γ, fun q hq => hγ ?_, γ, minpoly.aeval ℚ γ⟩
  exact minpoly.mem_range_of_degree_eq_one ℚ γ
    (Polynomial.degree_eq_one_of_irreducible_of_root (minpoly.irreducible hint) hq)

structure JJ where
  poly : ℚ[X]
  noroot : ∀ q : ℚ, poly.eval q ≠ 0

instance decJ : DecidableEq JJ := Classical.decEq _

abbrev SS : Type := ∀ g : JJ, AdjoinRoot g.poly

def fsI : Ideal SS where
  carrier := {r : SS | {g : JJ | r g ≠ 0}.Finite}
  add_mem' := by
    intro a b ha hb
    refine (ha.union hb).subset fun g hg => ?_
    simp only [Set.mem_setOf_eq, Pi.add_apply, Set.mem_union] at hg ⊢
    by_contra hcon
    push_neg at hcon
    exact hg (by rw [hcon.1, hcon.2, add_zero])
  zero_mem' := by
    have : {g : JJ | (0 : SS) g ≠ 0} = ∅ := by ext g; simp
    simp only [Set.mem_setOf_eq, this, Set.finite_empty]
  smul_mem' := by
    intro c x hx
    refine Set.Finite.subset hx fun g hg => ?_
    simp only [Set.mem_setOf_eq, smul_eq_mul, Pi.mul_apply] at hg ⊢
    exact right_ne_zero_of_mul hg

def AA : Subring SS[X] where
  carrier := {p | (∃ q : ℚ, p.coeff 0 = algebraMap ℚ SS q) ∧ ∀ n, 0 < n → p.coeff n ∈ fsI}
  one_mem' := ⟨⟨1, by simp⟩, fun n hn => by simp [Polynomial.coeff_one, hn.ne']⟩
  zero_mem' := ⟨⟨0, by simp⟩, fun n _ => by simp⟩
  add_mem' := by
    rintro p p' ⟨⟨q, hq⟩, h1⟩ ⟨⟨q', hq'⟩, h2⟩
    exact ⟨⟨q + q', by simp [hq, hq']⟩, fun n hn => by
      rw [coeff_add]; exact fsI.add_mem (h1 n hn) (h2 n hn)⟩
  neg_mem' := by
    rintro p ⟨⟨q, hq⟩, h1⟩
    exact ⟨⟨-q, by simp [hq]⟩, fun n hn => by rw [coeff_neg]; exact fsI.neg_mem (h1 n hn)⟩
  mul_mem' := by
    rintro p p' ⟨⟨q, hq⟩, h1⟩ ⟨⟨q', hq'⟩, h2⟩
    refine ⟨⟨q * q', by rw [mul_coeff_zero, hq, hq', map_mul]⟩, fun n hn => ?_⟩
    rw [coeff_mul]
    refine fsI.sum_mem fun ij hij => ?_
    have : ij.1 + ij.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    by_cases h0 : 0 < ij.1
    · exact fsI.mul_mem_right _ (h1 _ h0)
    · exact fsI.mul_mem_left _ (h2 _ (by omega))

lemma mono_mem (n : ℕ) (c : SS) (h0 : n = 0 → ∃ q : ℚ, c = algebraMap ℚ SS q)
    (h1 : 0 < n → c ∈ fsI) : monomial n c ∈ AA := by
  refine ⟨?_, fun m hm => ?_⟩
  · rw [coeff_monomial]
    split_ifs with h
    · exact h0 h
    · exact ⟨0, by simp⟩
  · rw [coeff_monomial]
    split_ifs with h
    · exact h1 (h ▸ hm)
    · exact fsI.zero_mem

def gr (n : ℕ) : AddSubgroup AA where
  carrier := {p | ∃ r, p.1 = monomial n r}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro p p' ⟨r, hr⟩ ⟨r', hr'⟩
    exact ⟨r + r', by simp [hr, hr']⟩
  neg_mem' := by
    rintro p ⟨r, hr⟩
    exact ⟨-r, by simp [hr]⟩

instance grMon : SetLike.GradedMonoid gr where
  one_mem := ⟨1, by simp⟩
  mul_mem := by
    rintro i j a b ⟨r, hr⟩ ⟨s, hs⟩
    exact ⟨r * s, by simp [hr, hs, monomial_mul_monomial]⟩

lemma coeff_coe (d : DirectSum ℕ fun i => gr i) (i : ℕ) :
    ((DirectSum.coeAddMonoidHom gr d : AA) : SS[X]).coeff i = ((d i : AA) : SS[X]).coeff i := by
  induction d using DirectSum.induction_on with
  | zero => simp
  | of j x =>
    rw [DirectSum.coeAddMonoidHom_of]
    by_cases h : j = i
    · subst h; rw [DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)]
      obtain ⟨r, hr⟩ := x.2
      simp [hr, coeff_monomial, h]
  | add x y hx hy => simp [map_add, hx, hy]

lemma grInternal : DirectSum.IsInternal gr := by
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun d hd => ?_
    refine DFinsupp.ext fun i => ?_
    have h1 := coeff_coe d i
    rw [hd] at h1
    obtain ⟨r, hr⟩ := (d i).2
    rw [hr] at h1
    simp at h1
    apply Subtype.ext
    apply Subtype.ext
    rw [hr, ← h1]; simp
  · intro p
    refine ⟨∑ n ∈ p.1.support, DirectSum.of (fun i => gr i) n
      ⟨⟨monomial n (p.1.coeff n), mono_mem n _ (fun h => h ▸ p.2.1) (fun h => p.2.2 n h)⟩,
        ⟨_, rfl⟩⟩, ?_⟩
    rw [map_sum]
    apply Subtype.ext
    simp only [DirectSum.coeAddMonoidHom_of]
    rw [← AA.subtype_apply, map_sum]
    simp only [Subring.subtype_apply]
    exact Polynomial.sum_monomial_eq p.1

instance grRing : GradedRing gr :=
  { grMon with toDecomposition := grInternal.chooseDecomposition }

open AlgebraicGeometry CategoryTheory


theorem kside {A σ : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] (K : Type) [Field K] (f : Spec (.of K) ⟶ Proj 𝒜) :
    ∃ (n : ℕ) (h : A), 0 < n ∧ h ∈ 𝒜 n ∧ Nonempty (HomogeneousLocalization.Away 𝒜 h →+* K) := by
  classical
  have H : Ideal.span (Set.range fun x : Σ' i r, 0 < i ∧ r ∈ 𝒜 i ↦ x.2.1) =
      (HomogeneousIdeal.irrelevant 𝒜).toIdeal := by
    apply le_antisymm
    · rw [Ideal.span_le, Set.range_subset_iff]
      rintro ⟨i, r, hi0, hri⟩
      simp [-ZeroMemClass.coe_eq_zero,
        DirectSum.decompose_of_mem_ne 𝒜 hri hi0.ne']
    · intro x hx
      rw [← DirectSum.sum_support_decompose 𝒜 x]
      refine Ideal.sum_mem _ fun c hc ↦ ?_
      have : c ≠ 0 := by contrapose hc; simpa [hc] using hx
      exact Ideal.subset_span ⟨⟨c, _, this.bot_lt, by simp⟩, rfl⟩
  have cov := Proj.iSup_basicOpen_eq_top 𝒜 (fun x : Σ' i r, 0 < i ∧ r ∈ 𝒜 i ↦ x.2.1) H.ge
  obtain ⟨pt⟩ : Nonempty (Spec (CommRingCat.of K)) := inferInstance
  have hx : f.base pt ∈ (⨆ i : Σ' i r, 0 < i ∧ r ∈ 𝒜 i, Proj.basicOpen 𝒜 i.2.1) := by
    rw [cov]; trivial
  obtain ⟨⟨n, h, hn, hh⟩, hmem⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  refine ⟨n, h, hn, hh, ⟨?_⟩⟩
  have htop : (⊤ : (Spec (CommRingCat.of K)).Opens) ≤ f ⁻¹ᵁ Proj.basicOpen 𝒜 h := by
    intro y _
    have : y = pt := Subsingleton.elim _ _
    subst this
    exact hmem
  exact (Proj.awayToSection 𝒜 h ≫ f.appLE (Proj.basicOpen 𝒜 h) ⊤ htop ≫
    (Scheme.ΓSpecIso (CommRingCat.of K)).hom).hom

theorem lside {A σ : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] (L : Type) [Field L] (φ : A →+* L) (h : A)
    (hh : h ∈ (HomogeneousIdeal.irrelevant 𝒜).toIdeal) (hφ : φ h ≠ 0) :
    ∃ f : Spec (.of L) ⟶ Proj 𝒜, f ≫ Proj.toSpecZero 𝒜 =
      Spec.map (CommRingCat.ofHom (φ.comp (algebraMap (𝒜 0) A))) := by
  let φ' : A →+* Γ(Spec (CommRingCat.of L), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of L)).inv.hom.comp φ
  have hf : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map φ' = ⊤ := by
    apply Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem φ' hh)
    have : IsUnit (φ h) := isUnit_iff_ne_zero.mpr hφ
    exact this.map (Scheme.ΓSpecIso (CommRingCat.of L)).inv.hom
  refine ⟨Proj.fromOfGlobalSections 𝒜 φ' hf, ?_⟩
  rw [Proj.fromOfGlobalSections_toSpecZero]
  have e : CommRingCat.ofHom (φ'.comp (algebraMap (𝒜 0) A)) =
      CommRingCat.ofHom (φ.comp (algebraMap (𝒜 0) A)) ≫ (Scheme.ΓSpecIso (CommRingCat.of L)).inv := by
    ext x; rfl
  rw [e, Spec.map_comp, ← Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.id_comp]

def codQ : ℚ →+* AA := (algebraMap ℚ SS[X]).codRestrict AA (fun q => by
  rw [Polynomial.algebraMap_apply, ← monomial_zero_left]
  exact mono_mem 0 _ (fun _ => ⟨q, rfl⟩) (fun h => absurd h (lt_irrefl 0)))

lemma codQ_val (q : ℚ) : (codQ q).1 = monomial 0 (algebraMap ℚ SS q) := by
  rw [monomial_zero_left, ← Polynomial.algebraMap_apply]; rfl

lemma codQ_mem (q : ℚ) : codQ q ∈ gr 0 := ⟨_, codQ_val q⟩

def ι0 : ℚ →+* gr 0 := (GradedRing.projZeroRingHom' gr).comp codQ

lemma coe_ι0 (q : ℚ) : ((ι0 q : gr 0) : AA) = codQ q := by
  simp only [ι0, RingHom.comp_apply, GradedRing.coe_projZeroRingHom'_apply,
    GradedRing.projZeroRingHom_apply]
  exact DirectSum.decompose_of_mem_same gr (codQ_mem q)

def g0 : JJ := ⟨X ^ 2 + 1, fun q => by simp; positivity⟩

lemma algSS_inj (q : ℚ) (h : algebraMap ℚ SS q = 0) : q = 0 := by
  have h1 : algebraMap ℚ (AdjoinRoot g0.poly) q = 0 := congrFun h g0
  haveI : Nontrivial (AdjoinRoot g0.poly) := AdjoinRoot.nontrivial _ (by
    show (X ^ 2 + 1 : ℚ[X]).degree ≠ 0
    rw [show (X ^ 2 + 1 : ℚ[X]) = X ^ 2 + C 1 by simp, degree_X_pow_add_C (by norm_num)]
    norm_num)
  exact (map_eq_zero _).mp h1

lemma ι0_bij : Function.Bijective ι0 := by
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun q hq => ?_
    have h1 := coe_ι0 q
    rw [hq] at h1
    have h2 : (codQ q).1.coeff 0 = 0 := by rw [← h1]; simp
    rw [codQ_val, coeff_monomial_same] at h2
    exact algSS_inj q h2
  · intro z
    obtain ⟨r, hr⟩ := z.2
    obtain ⟨q, hq⟩ := z.1.2.1
    refine ⟨q, Subtype.ext ?_⟩
    rw [coe_ι0]
    apply Subtype.ext
    rw [codQ_val, ← hq, hr, coeff_monomial_same]

def e0 : gr 0 ≃+* ℚ := (RingEquiv.ofBijective ι0 ι0_bij).symm

lemma single_fs (g : JJ) (a : AdjoinRoot g.poly) : (Pi.single g a : SS) ∈ fsI := by
  show {g' : JJ | (Pi.single g a : SS) g' ≠ 0}.Finite
  have hsub : {g' : JJ | (Pi.single g a : SS) g' ≠ 0} ⊆ {g} := by
    intro g' hg'
    by_contra hne
    have h0 : (Pi.single g a : SS) g' = 0 := Pi.single_eq_of_ne hne _
    exact hg' h0
  exact Set.Finite.subset (Set.finite_singleton g) hsub

lemma Lpoint (L : Type) [Field L] [Algebra ℚ L] (g : JJ) (γ : L) (hγ : aeval γ g.poly = 0) :
    ∃ f : Spec (.of L) ⟶ Proj gr,
      f ≫ Proj.toSpecZero gr ≫ Spec.map (CommRingCat.ofHom e0.symm.toRingHom) =
        Spec.map (CommRingCat.ofHom (algebraMap ℚ L)) := by
  let ρ : SS →+* L := (AdjoinRoot.lift (algebraMap ℚ L) γ hγ).comp (Pi.evalRingHom _ g)
  let φ : AA →+* L := (Polynomial.eval₂RingHom ρ 1).comp AA.subtype
  let h : AA := ⟨monomial 1 (Pi.single g 1), mono_mem 1 _ (by simp) (fun _ => single_fs g 1)⟩
  have hh : h ∈ gr 1 := ⟨_, rfl⟩
  have irr : h ∈ (HomogeneousIdeal.irrelevant gr).toIdeal := by
    refine (HomogeneousIdeal.mem_irrelevant_iff gr h).mpr ?_
    rw [GradedRing.proj_apply]
    exact DirectSum.decompose_of_mem_ne gr hh (by norm_num)
  have hφ : φ h ≠ 0 := by
    simp [φ, h, ρ]
  obtain ⟨f, hf⟩ := lside gr L φ h irr hφ
  refine ⟨f, ?_⟩
  rw [← Category.assoc, hf, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have : (φ.comp (algebraMap (gr 0) AA)).comp e0.symm.toRingHom = algebraMap ℚ L :=
    Subsingleton.elim _ _
  rw [this]

theorem Kcontra (n : ℕ) (hn : 0 < n) (h : AA) (hh : h ∈ gr n)
    (ψ : HomogeneousLocalization.Away gr h →+* KK) : False := by
  obtain ⟨b, hb⟩ := id hh
  have hbI : b ∈ fsI := by
    have := h.2.2 n hn
    rwa [hb, coeff_monomial_same] at this
  let u : Localization (Submonoid.powers h) := algebraMap AA _ h
  have hu : IsUnit u := IsLocalization.map_units _ (⟨h, Submonoid.mem_powers h⟩ : Submonoid.powers h)
  let m : SS → AA := fun r => ⟨monomial n (r * b),
    mono_mem n _ (fun h0 => absurd h0 hn.ne') (fun _ => fsI.mul_mem_left r hbI)⟩
  have mgr : ∀ r, m r ∈ gr (1 • n) := fun r => ⟨r * b, by simp [m]⟩
  let θ : SS → HomogeneousLocalization.Away gr h :=
    fun r => HomogeneousLocalization.Away.mk gr hh 1 (m r) (mgr r)
  have hθ : ∀ r, (θ r).val * u = algebraMap AA _ (m r) := by
    intro r
    simp only [θ, HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk']
    have := IsLocalization.mk'_spec (Localization (Submonoid.powers h)) (m r)
      (⟨h ^ 1, ⟨1, rfl⟩⟩ : Submonoid.powers h)
    simpa [u] using this
  have ext' : ∀ z w : HomogeneousLocalization.Away gr h, z.val * u = w.val * u → z = w :=
    fun z w H => HomogeneousLocalization.val_injective _ (hu.mul_left_injective H)
  have m1 : m 1 = h := Subtype.ext (by simp [m, hb])
  have madd : ∀ r s, m (r + s) = m r + m s := fun r s => Subtype.ext (by simp [m, add_mul])
  have mmul : ∀ r s, m r * m s = m (r * s) * h := fun r s => Subtype.ext (by
    simp only [m, Subring.coe_mul, hb, monomial_mul_monomial]
    congr 1; ring)
  have θ1 : θ 1 = 1 := ext' _ _ (by
    rw [hθ, HomogeneousLocalization.val_one, one_mul, m1])
  have θadd : ∀ r s, θ (r + s) = θ r + θ s := fun r s => ext' _ _ (by
    rw [hθ, HomogeneousLocalization.val_add, add_mul, hθ, hθ, madd, map_add])
  have θmul : ∀ r s, θ (r * s) = θ r * θ s := fun r s => by
    have H : (θ (r * s)).val * u * u = (θ r * θ s).val * u * u := by
      rw [hθ, HomogeneousLocalization.val_mul]
      have : (θ r).val * (θ s).val * u * u = ((θ r).val * u) * ((θ s).val * u) := by ring
      rw [this, hθ, hθ, ← map_mul (algebraMap AA _) (m r) (m s), mmul, map_mul]
    exact HomogeneousLocalization.val_injective _
      (hu.mul_left_injective (hu.mul_left_injective H))
  have θ0 : θ 0 = 0 := ext' _ _ (by
    rw [hθ, HomogeneousLocalization.val_zero, zero_mul]
    have : m 0 = 0 := Subtype.ext (by simp [m])
    rw [this, map_zero])
  let T : SS →+* KK :=
    { toFun := fun r => ψ (θ r)
      map_one' := by rw [θ1, map_one]
      map_mul' := fun r s => by rw [θmul, map_mul]
      map_zero' := by rw [θ0, map_zero]
      map_add' := fun r s => by rw [θadd, map_add] }
  have hfin : {g : JJ | b g ≠ 0}.Finite := hbI
  let c : SS := ∏ g ∈ hfin.toFinset, (1 - Pi.single g (1 : AdjoinRoot g.poly))
  have hc : c * b = 0 := by
    funext g'
    simp only [Pi.mul_apply, Pi.zero_apply]
    by_cases hbg : b g' = 0
    · rw [hbg, mul_zero]
    · have : c g' = 0 := by
        simp only [c]
        rw [Finset.prod_apply]
        exact Finset.prod_eq_zero (i := g') (hfin.mem_toFinset.mpr hbg) (by simp)
      rw [this, zero_mul]
  have hTc : T c = 0 := by
    have : θ c = θ 0 := ext' _ _ (by
      rw [hθ, hθ]
      have : m c = m 0 := Subtype.ext (by simp [m, hc])
      rw [this])
    show ψ (θ c) = 0
    rw [this, θ0, map_zero]
  have hprod : T c = ∏ g ∈ hfin.toFinset, (1 - T (Pi.single g (1 : AdjoinRoot g.poly))) := by
    simp only [c, map_prod, map_sub, map_one]
  rw [hprod] at hTc
  obtain ⟨g, -, hg⟩ := Finset.prod_eq_zero_iff.mp hTc
  let χ : AdjoinRoot g.poly →+* KK :=
    { toFun := fun a => T (Pi.single g a)
      map_one' := (sub_eq_zero.mp hg).symm
      map_mul' := fun a a' => by rw [← map_mul, ← Pi.single_mul]
      map_zero' := by simp
      map_add' := fun a a' => by rw [← map_add, ← Pi.single_add] }
  have gne : g.poly ≠ 0 := fun h0 => g.noroot 0 (by rw [h0]; simp)
  have hk : aeval (χ (AdjoinRoot.root g.poly)) g.poly = 0 := by
    have := Polynomial.aeval_algHom_apply χ.toRatAlgHom (AdjoinRoot.root g.poly) g.poly
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero] at this
    exact this
  obtain ⟨q, hq⟩ := KK_alg_rat _ ⟨g.poly, gne, hk⟩
  rw [hq, Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval] at hk
  exact g.noroot q ((map_eq_zero _).mp hk)

end
end OMA.Aux

open OMA.Aux AlgebraicGeometry CategoryTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_355337.main) := by
  intro H
  have h1 : (1 : Cardinal) ≤ Algebra.trdeg ℚ KK := by rw [trdegKK]
  let w : Proj gr ⟶ Spec (.of ℚ) :=
    Proj.toSpecZero gr ≫ Spec.map (CommRingCat.ofHom e0.symm.toRingHom)
  have hproj : OMA.S_mo_355337.IsProjectiveOverQ w := by
    refine ⟨AddSubgroup AA, AA, inferInstance, inferInstance, inferInstance, gr, inferInstance,
      e0, 𝟙 _, inferInstance, ?_⟩
    show 𝟙 _ ≫ Proj.toSpecZero gr = (Proj.toSpecZero gr ≫
      Spec.map (CommRingCat.ofHom e0.symm.toRingHom)) ≫ Spec.map (CommRingCat.ofHom e0.toRingHom)
    rw [Category.id_comp, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have : (e0.symm.toRingHom).comp e0.toRingHom = RingHom.id _ := by ext x; simp
    rw [this]
    simp
  have hK : ¬ OMA.S_mo_355337.HasPointOver w KK := by
    rintro ⟨f, -⟩
    obtain ⟨n, h, hn, hh, ⟨ψ⟩⟩ := kside gr KK f
    exact Kcontra n hn h hh ψ
  obtain ⟨L, iF, iA, ⟨pl⟩, htr, hL⟩ := H KK h1 (Proj gr) w hproj hK
  apply hL
  have h0 : Algebra.trdeg ℚ L = 0 := by
    rw [trdegKK] at htr
    exact Cardinal.lt_one_iff_zero.mp htr
  have halg : Algebra.IsAlgebraic ℚ L := trdeg_eq_zero_iff.mp h0
  obtain ⟨g, hg, γ, hγ⟩ := place_root pl.V L pl.toRingHom
  obtain ⟨f, hf⟩ := Lpoint L ⟨g, hg⟩ γ hγ
  exact ⟨f, hf⟩
