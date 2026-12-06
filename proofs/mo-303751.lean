import OMAStatements.S_mo_303751

-- Problem: Counting symmetric convex bodies with no nonzero lattice point in the interior
-- Upstream: formal-conjectures statements/mo-303751.lean:0 (declaration OMA.S_mo_303751.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace SON74

open OMA.S_mo_303751
open scoped BigOperators


theorem relint_char {n : ℕ} (C : Set (Fin n → ℝ)) (hC : Convex ℝ C) (hsym : ∀ x ∈ C, -x ∈ C)
    (h0 : (0 : Fin n → ℝ) ∈ C) :
    intrinsicInterior ℝ C = {x ∈ C | ∃ a : ℝ, 1 < a ∧ a • x ∈ C} := by
  classical
  let W : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ C
  let ι : W →ₗᵢ[ℝ] (Fin n → ℝ) := W.subtypeₗᵢ
  let C' : Set W := ι ⁻¹' C
  have hCW : C ⊆ (W : Set _) := Submodule.subset_span
  have himg : ι '' C' = C := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx; exact ⟨⟨x, hCW hx⟩, hx, rfl⟩
  have hC'conv : Convex ℝ C' := hC.linear_preimage ι.toLinearMap
  have h0' : (0 : W) ∈ C' := by simpa [C', ι] using h0
  have hsym' : ∀ x ∈ C', -x ∈ C' := fun x hx => by
    show ι (-x) ∈ C
    rw [map_neg]; exact hsym _ hx
  have hs : Submodule.span ℝ C' = ⊤ := by
    rw [eq_top_iff]; intro w _
    have hw : (w : Fin n → ℝ) ∈ Submodule.map ι.toLinearMap (Submodule.span ℝ C') := by
      rw [Submodule.map_span]
      have : ι.toLinearMap '' C' = C := himg
      rw [this]; exact w.2
    obtain ⟨y, hy, hyw⟩ := hw
    have : y = w := Subtype.ext hyw
    rwa [← this]
  have hspan : affineSpan ℝ C' = ⊤ := by
    have hne : (affineSpan ℝ C' : Set W).Nonempty := ⟨0, subset_affineSpan _ _ h0'⟩
    rw [← AffineSubspace.direction_eq_top_iff_of_nonempty hne, direction_affineSpan,
      vectorSpan_eq_span_vsub_set_right ℝ h0']
    simpa using hs
  have hrel' : intrinsicInterior ℝ C' = interior C' := by
    apply Set.Subset.antisymm
    · rintro x ⟨y, hy, rfl⟩
      have hopen : IsOpen ((affineSpan ℝ C' : AffineSubspace ℝ W) : Set W) := by
        rw [hspan]; exact isOpen_univ
      have hmap : IsOpenMap (Subtype.val : (affineSpan ℝ C' : AffineSubspace ℝ W) → W) :=
        hopen.isOpenMap_subtype_val
      have := hmap.preimage_interior_eq_interior_preimage continuous_subtype_val C'
      have hy' : y ∈ Subtype.val ⁻¹' interior C' := by rw [this]; exact hy
      exact hy'
    · exact interior_subset_intrinsicInterior
  have hrel : intrinsicInterior ℝ C = ι '' interior C' := by
    have key : intrinsicInterior ℝ (ι '' C') = ι '' intrinsicInterior ℝ C' :=
      (ι.toAffineIsometry).intrinsicInterior_image C'
    rw [himg] at key
    rw [key, hrel']
  have hint0 : (0 : W) ∈ interior C' := by
    obtain ⟨p, hp⟩ := (hC'conv.interior_nonempty_iff_affineSpan_eq_top).2 hspan
    have hnp : -p ∈ interior C' := by
      have hopen : IsOpen ((fun w : W => -w) ⁻¹' interior C') :=
        isOpen_interior.preimage continuous_neg
      have hsub : (fun w : W => -w) ⁻¹' interior C' ⊆ C' := fun w hw => by
        have := hsym' _ (interior_subset hw)
        simpa using this
      have := interior_maximal hsub hopen
      exact this (by simpa using hp)
    have hseg := hC'conv.openSegment_interior_self_subset_interior hp
      (interior_subset hnp)
    apply hseg
    refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
    simp
  ext x
  rw [hrel]
  constructor
  · rintro ⟨x', hx', rfl⟩
    refine ⟨(interior_subset hx' : x' ∈ C'), ?_⟩
    have hcont : Continuous (fun t : ℝ => t • x') := continuous_id.smul continuous_const
    have hopen : IsOpen ((fun t : ℝ => t • x') ⁻¹' interior C') :=
      isOpen_interior.preimage hcont
    have h1 : (1 : ℝ) ∈ (fun t : ℝ => t • x') ⁻¹' interior C' := by simpa using hx'
    have hev : ∀ᶠ t in nhds (1 : ℝ), t • x' ∈ interior C' := hopen.mem_nhds h1
    obtain ⟨a, ha, hax⟩ := hev.exists_gt
    refine ⟨a, ha, ?_⟩
    have : a • x' ∈ C' := interior_subset hax
    have h2 : ι (a • x') ∈ C := this
    simpa using h2
  · rintro ⟨hx, a, ha, hax⟩
    let x' : W := ⟨x, hCW hx⟩
    have hx'C : x' ∈ C' := hx
    have hax' : a • x' ∈ C' := by
      show ι (a • x') ∈ C
      simpa [ι, x'] using hax
    refine ⟨x', ?_, rfl⟩
    have hseg := hC'conv.openSegment_interior_self_subset_interior hint0 hax'
    apply hseg
    have hapos : 0 < a := by linarith
    refine ⟨1 - 1/a, 1/a, ?_, by positivity, by ring, ?_⟩
    · have : 1/a < 1 := by rw [div_lt_one hapos]; exact ha
      linarith
    · simp [smul_smul, ne_of_gt hapos]

/-! ### Part 2: admissibility via forbidden families -/

open Set

lemma ball_convex (n : ℕ) (r : ℝ) :
    Convex ℝ {x : Fin n → ℝ | ∑ i, x i ^ 2 ≤ r ^ 2} := by
  intro x hx y hy a b ha hb hab
  simp only [mem_setOf_eq] at hx hy ⊢
  have h1 : ∀ i, (a • x + b • y) i ^ 2 ≤ a * x i ^ 2 + b * y i ^ 2 := by
    intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have : a * x i ^ 2 + b * y i ^ 2 - (a * x i + b * y i) ^ 2 = a * b * (x i - y i) ^ 2 := by
      have hb' : b = 1 - a := by linarith
      subst hb'; ring
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x i - y i))]
  calc ∑ i, (a • x + b • y) i ^ 2 ≤ ∑ i, (a * x i ^ 2 + b * y i ^ 2) :=
        Finset.sum_le_sum fun i _ => h1 i
    _ = a * ∑ i, x i ^ 2 + b * ∑ i, y i ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ a * r ^ 2 + b * r ^ 2 := by gcongr
    _ = r ^ 2 := by rw [← add_mul, hab, one_mul]

lemma mem_latticeBall_iff {n : ℕ} (r : ℝ) (hr : 0 ≤ r) (x : LatticePoint n) :
    x ∈ latticeBall n r ↔ (∑ i, ((x i : ℤ) : ℝ) ^ 2) ≤ r ^ 2 := by
  classical
  unfold latticeBall
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun i => ?_, h⟩
    have hi : ((x i : ℤ) : ℝ) ^ 2 ≤ r ^ 2 := le_trans
      (Finset.single_le_sum (f := fun i => ((x i : ℤ) : ℝ) ^ 2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ i)) h
    have habs : |((x i : ℤ) : ℝ)| ≤ r := by
      have := sq_le_sq.mp hi
      rwa [abs_of_nonneg hr] at this
    have h1 : ((x i : ℤ) : ℝ) ≤ r := (le_abs_self _).trans habs
    have h2 : -((x i : ℤ) : ℝ) ≤ r := (neg_le_abs _).trans habs
    constructor
    · have : -(x i) ≤ ⌊r⌋ := Int.le_floor.mpr (by push_cast; exact h2)
      linarith
    · exact Int.le_floor.mpr h1

lemma realPoint_inj {n : ℕ} : Function.Injective (realPoint (n := n)) := by
  intro x y h
  funext i
  have := congrFun h i
  simpa [realPoint] using this

lemma realPoint_neg {n : ℕ} (x : LatticePoint n) : realPoint (-x) = -realPoint x := by
  funext i; simp [realPoint]

lemma realPoint_zero {n : ℕ} : realPoint (0 : LatticePoint n) = 0 := by
  funext i; simp [realPoint]

lemma hull_props {n : ℕ} (r : ℝ) (S : Finset (LatticePoint n)) (hS0 : 0 ∈ S)
    (hSsym : ∀ x ∈ S, -x ∈ S) (hSB : S ⊆ latticeBall n r) (hr : 0 ≤ r) :
    Convex ℝ (convexHull ℝ (realPoint '' (S : Set (LatticePoint n)))) ∧
    (0 : Fin n → ℝ) ∈ convexHull ℝ (realPoint '' (S : Set (LatticePoint n))) ∧
    (∀ x ∈ convexHull ℝ (realPoint '' (S : Set (LatticePoint n))),
        -x ∈ convexHull ℝ (realPoint '' (S : Set (LatticePoint n)))) ∧
    (∀ x ∈ convexHull ℝ (realPoint '' (S : Set (LatticePoint n))), ∑ i, x i ^ 2 ≤ r ^ 2) := by
  refine ⟨convex_convexHull ℝ _, ?_, ?_, ?_⟩
  · apply subset_convexHull
    exact ⟨0, by exact_mod_cast hS0, realPoint_zero⟩
  · intro x hx
    have hconv : Convex ℝ {y : Fin n → ℝ | -y ∈ convexHull ℝ (realPoint '' (S : Set (LatticePoint n)))} :=
      (convex_convexHull ℝ _).linear_preimage (-LinearMap.id)
    have hsub : realPoint '' (S : Set (LatticePoint n)) ⊆
        {y : Fin n → ℝ | -y ∈ convexHull ℝ (realPoint '' (S : Set (LatticePoint n)))} := by
      rintro _ ⟨y, hy, rfl⟩
      show -realPoint y ∈ convexHull ℝ (realPoint '' (S : Set (LatticePoint n)))
      rw [← realPoint_neg]
      exact subset_convexHull ℝ _ ⟨-y, by exact_mod_cast hSsym y (by exact_mod_cast hy), rfl⟩
    exact convexHull_min hsub hconv hx
  · intro x hx
    have hsub : realPoint '' (S : Set (LatticePoint n)) ⊆ {y : Fin n → ℝ | ∑ i, y i ^ 2 ≤ r ^ 2} := by
      rintro _ ⟨y, hy, rfl⟩
      have := (mem_latticeBall_iff r hr y).mp (hSB (by exact_mod_cast hy))
      simpa [realPoint] using this
    exact convexHull_min hsub (ball_convex n r) hx

lemma mem_forbiddenFamilies_iff {n : ℕ} (r : ℝ) (A : Finset (OppositePair n)) :
    A ∈ forbiddenFamilies n r ↔
      A ⊆ oppositePairs n r ∧ A.card ≤ n + 1 ∧ ∃ z ∈ latticeBall n r, z ≠ 0 ∧
      ∃ a : ℝ, 1 < a ∧ a • realPoint z ∈ convexHull ℝ
        (realPoint '' (↑(insert 0 (A.biUnion id)) : Set (LatticePoint n))) := by
  unfold forbiddenFamilies
  simp only [Finset.mem_filter, Finset.mem_powerset]

lemma admissible_iff {n : ℕ} (r : ℝ) (hr : 0 ≤ r) (S : Finset (LatticePoint n)) (hS0 : 0 ∈ S)
    (hSsym : ∀ x ∈ S, -x ∈ S) (hSB : S ⊆ latticeBall n r) :
    (∀ z : LatticePoint n, realPoint z ∈ intrinsicInterior ℝ
        (convexHull ℝ (realPoint '' (S : Set (LatticePoint n)))) → z = 0) ↔
    ∀ A ∈ forbiddenFamilies n r, ¬ (insert 0 (A.biUnion id) ⊆ S) := by
  classical
  obtain ⟨hconv, h0, hsym, hball⟩ := hull_props r S hS0 hSsym hSB hr
  have hchar := relint_char _ hconv hsym h0
  constructor
  · intro h A hA hcont
    obtain ⟨hAp, hcard, z, hz, hz0, a, ha, hmem⟩ := (mem_forbiddenFamilies_iff r A).mp hA
    have hmem' : a • realPoint z ∈ convexHull ℝ (realPoint '' (S : Set (LatticePoint n))) :=
      convexHull_mono (Set.image_mono (by exact_mod_cast hcont)) hmem
    apply hz0
    apply h z
    rw [hchar]
    refine ⟨?_, a, ha, hmem'⟩
    have hapos : 0 < a := by linarith
    have := hconv.smul_mem_of_zero_mem h0 hmem'
      (t := a⁻¹) ⟨by positivity, inv_le_one_of_one_le₀ ha.le⟩
    simpa [smul_smul, ne_of_gt hapos] using this
  · intro h z hz
    by_contra hz0
    rw [hchar] at hz
    obtain ⟨hzC, a, ha, haz⟩ := hz
    have hzball : z ∈ latticeBall n r := by
      rw [mem_latticeBall_iff r hr]
      have := hball _ hzC
      simpa [realPoint] using this
    rw [convexHull_eq_union] at haz
    simp only [Set.mem_iUnion] at haz
    obtain ⟨t, htS, hai, hat⟩ := haz
    have hcardt : t.card ≤ n + 1 := by
      have h1 := hai.card_le_finrank_succ
      have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range (Subtype.val : t → Fin n → ℝ)))
      rw [Module.finrank_fin_fun] at h2
      simp only [Fintype.card_coe] at h1
      omega
    let t0 : Finset (LatticePoint n) := S.filter (fun x => realPoint x ∈ t)
    have ht0 : t0.image realPoint = t := by
      ext y; constructor
      · intro hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        exact (Finset.mem_filter.mp hx).2
      · intro hy
        obtain ⟨x, hx, rfl⟩ := htS hy
        exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨by exact_mod_cast hx, hy⟩, rfl⟩
    have hcard0 : t0.card ≤ n + 1 := by
      rw [← Finset.card_image_of_injective _ (realPoint_inj (n := n)), ht0]; exact hcardt
    let A : Finset (OppositePair n) := (t0.erase 0).image (fun x => ({x, -x} : Finset (LatticePoint n)))
    have hcont : insert 0 (A.biUnion id) ⊆ S := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hS0
      · obtain ⟨P, hP, hxP⟩ := Finset.mem_biUnion.mp hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hP
        have hyS : y ∈ S := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hy)).1
        rcases Finset.mem_insert.mp hxP with rfl | hxP
        · exact hyS
        · rw [Finset.mem_singleton] at hxP; subst hxP; exact hSsym y hyS
    apply h A _ hcont
    rw [mem_forbiddenFamilies_iff]
    refine ⟨?_, ?_, z, hzball, hz0, a, ha, ?_⟩
    · intro P hP
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hP
      unfold oppositePairs
      refine Finset.mem_image.mpr ⟨y, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1, ?_⟩, rfl⟩
      exact hSB (Finset.mem_filter.mp (Finset.mem_of_mem_erase hy)).1
    · exact (Finset.card_image_le).trans ((Finset.card_erase_le).trans hcard0)
    · refine convexHull_mono ?_ hat
      intro y hy
      obtain ⟨x, hx, rfl⟩ : y ∈ realPoint '' (t0 : Set (LatticePoint n)) := by
        rw [← Finset.coe_image, ht0]; exact hy
      refine ⟨x, ?_, rfl⟩
      by_cases hx0 : x = 0
      · subst hx0; simp
      · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_biUnion]
        right
        exact ⟨{x, -x}, Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hx0, hx⟩, rfl⟩, by simp⟩

/-! ### Part 3: abstract counting of closed subsets containing a given set -/

section AbstractCount

variable {α : Type} [DecidableEq α]

/-- Number of cyc-closed subsets `Q` of `Ω` containing `V` is `2 ^ #free cycles`. -/
lemma count_closed (Ω V : Finset α) (cyc : α → Finset α)
    (h1 : ∀ P, P ∈ cyc P) (h2 : ∀ P P', P' ∈ cyc P → cyc P' = cyc P)
    (h3 : ∀ P ∈ Ω, cyc P ⊆ Ω) (hV : V ⊆ Ω) :
    ((Ω.powerset.filter (fun Q => (∀ P ∈ Q, cyc P ⊆ Q) ∧ V ⊆ Q)).card) =
      2 ^ ((Ω.image cyc).filter (fun c => Disjoint c V)).card := by
  classical
  set Free := (Ω.image cyc).filter (fun c => Disjoint c V) with hFree
  rw [← Finset.card_powerset]
  symm
  have key : ∀ X ⊆ Free, ∀ X' ⊆ Free,
      V.biUnion cyc ∪ X.biUnion id = V.biUnion cyc ∪ X'.biUnion id → X ⊆ X' := by
    intro X hX X' hX' heq c hc
    obtain ⟨hcΩ, hcV⟩ := Finset.mem_filter.mp (hX hc)
    obtain ⟨P0, hP0, rfl⟩ := Finset.mem_image.mp hcΩ
    have hmem : P0 ∈ V.biUnion cyc ∪ X.biUnion id :=
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨cyc P0, hc, h1 P0⟩)
    rw [heq] at hmem
    rcases Finset.mem_union.mp hmem with h | h
    · obtain ⟨v, hv, hP0v⟩ := Finset.mem_biUnion.mp h
      have : cyc P0 = cyc v := h2 v P0 hP0v
      exfalso
      rw [Finset.disjoint_left] at hcV
      exact hcV (this ▸ h1 v) hv
    · obtain ⟨c', hc', hP0c'⟩ := Finset.mem_biUnion.mp h
      obtain ⟨hc'Ω, -⟩ := Finset.mem_filter.mp (hX' hc')
      obtain ⟨P1, hP1, rfl⟩ := Finset.mem_image.mp hc'Ω
      rw [h2 P1 P0 hP0c']
      exact hc'
  apply Finset.card_bij (fun X _ => V.biUnion cyc ∪ X.biUnion id)
  · intro X hX
    rw [Finset.mem_powerset] at hX
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, ?_, ?_⟩
    · intro P hP
      rcases Finset.mem_union.mp hP with hP | hP
      · obtain ⟨v, hv, hPv⟩ := Finset.mem_biUnion.mp hP
        exact h3 v (hV hv) hPv
      · obtain ⟨c, hc, hPc⟩ := Finset.mem_biUnion.mp hP
        obtain ⟨hcΩ, -⟩ := Finset.mem_filter.mp (hX hc)
        obtain ⟨P0, hP0, rfl⟩ := Finset.mem_image.mp hcΩ
        exact h3 P0 hP0 hPc
    · intro P hP
      rcases Finset.mem_union.mp hP with hP | hP
      · obtain ⟨v, hv, hPv⟩ := Finset.mem_biUnion.mp hP
        intro Q hQ
        refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨v, hv, ?_⟩)
        rw [h2 v P hPv] at hQ; exact hQ
      · obtain ⟨c, hc, hPc⟩ := Finset.mem_biUnion.mp hP
        obtain ⟨hcΩ, -⟩ := Finset.mem_filter.mp (hX hc)
        obtain ⟨P0, hP0, rfl⟩ := Finset.mem_image.mp hcΩ
        intro Q hQ
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨cyc P0, hc, ?_⟩)
        rwa [h2 P0 P hPc] at hQ
    · intro v hv
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨v, hv, h1 v⟩)
  · intro X hX X' hX' heq
    rw [Finset.mem_powerset] at hX hX'
    exact Finset.Subset.antisymm (key X hX X' hX' heq) (key X' hX' X hX heq.symm)
  · intro Q hQ
    rw [Finset.mem_filter, Finset.mem_powerset] at hQ
    obtain ⟨hQΩ, hQcl, hVQ⟩ := hQ
    refine ⟨Free.filter (fun c => c ⊆ Q), ?_, ?_⟩
    · rw [Finset.mem_powerset]; exact Finset.filter_subset _ _
    · ext P
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, id]
      constructor
      · rintro (⟨v, hv, hPv⟩ | ⟨c, ⟨_, hcQ⟩, hPc⟩)
        · exact hQcl v (hVQ hv) hPv
        · exact hcQ hPc
      · intro hP
        by_cases hd : Disjoint (cyc P) V
        · right
          exact ⟨cyc P, ⟨Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨P, hQΩ hP, rfl⟩, hd⟩,
            hQcl P hP⟩, h1 P⟩
        · left
          rw [Finset.not_disjoint_iff] at hd
          obtain ⟨a, haP, haV⟩ := hd
          exact ⟨a, haV, by rw [h2 P a haP]; exact h1 P⟩

end AbstractCount

/-! ### Part 4: permutation action on points and pairs -/

def pt {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : LatticePoint n) : LatticePoint n :=
  fun i => x (σ.symm i)

lemma pt_one {n : ℕ} (x : LatticePoint n) : pt (1 : Equiv.Perm (Fin n)) x = x := rfl

lemma pt_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (x : LatticePoint n) :
    pt (σ * τ) x = pt σ (pt τ x) := rfl

lemma pt_neg {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : LatticePoint n) : pt σ (-x) = -pt σ x := rfl

lemma pt_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) : pt σ (0 : LatticePoint n) = 0 := rfl

lemma pt_inj {n : ℕ} (σ : Equiv.Perm (Fin n)) : Function.Injective (pt σ) := by
  intro x y h
  funext i
  have := congrFun h (σ i)
  simpa [pt] using this

lemma pt_eq_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) {x : LatticePoint n} : pt σ x = 0 ↔ x = 0 := by
  constructor
  · intro h; exact pt_inj σ (h.trans (pt_zero σ).symm)
  · rintro rfl; exact pt_zero σ

lemma pp_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Finset (LatticePoint n)) :
    permutePoints σ A = A.image (pt σ) := by
  classical
  unfold permutePoints; rfl

lemma pp_one {n : ℕ} (A : Finset (LatticePoint n)) :
    permutePoints (1 : Equiv.Perm (Fin n)) A = A := by
  classical
  have h : pt (1 : Equiv.Perm (Fin n)) = id := funext fun x => rfl
  rw [pp_eq, h, Finset.image_id]

lemma pp_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (A : Finset (LatticePoint n)) :
    permutePoints (σ * τ) A = permutePoints σ (permutePoints τ A) := by
  classical
  rw [pp_eq, pp_eq, pp_eq, Finset.image_image]; rfl

lemma ball_pt {n : ℕ} (r : ℝ) (hr : 0 ≤ r) (σ : Equiv.Perm (Fin n)) (x : LatticePoint n) :
    pt σ x ∈ latticeBall n r ↔ x ∈ latticeBall n r := by
  rw [mem_latticeBall_iff r hr, mem_latticeBall_iff r hr]
  have : ∑ i, (((pt σ x) i : ℤ) : ℝ) ^ 2 = ∑ i, ((x i : ℤ) : ℝ) ^ 2 := by
    simp only [pt]
    exact Equiv.sum_comp σ.symm (fun i => ((x i : ℤ) : ℝ) ^ 2)
  rw [this]

lemma pp_pair {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : LatticePoint n) :
    permutePoints σ ({x, -x} : Finset (LatticePoint n)) = {pt σ x, -pt σ x} := by
  classical
  rw [pp_eq]
  simp [Finset.image_insert, pt_neg]

lemma pp_mem_pairs {n : ℕ} (r : ℝ) (hr : 0 ≤ r) (σ : Equiv.Perm (Fin n))
    (P : Finset (LatticePoint n)) (hP : P ∈ oppositePairs n r) :
    permutePoints σ P ∈ oppositePairs n r := by
  classical
  unfold oppositePairs at hP ⊢
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hP
  rw [pp_pair]
  refine Finset.mem_image.mpr ⟨pt σ x, Finset.mem_erase.mpr ⟨?_, ?_⟩, rfl⟩
  · exact fun h => (Finset.mem_erase.mp hx).1 ((pt_eq_zero σ).mp h)
  · exact (ball_pt r hr σ x).mpr (Finset.mem_erase.mp hx).2

/-- cycle of a pair under `σ`, as in `cyclesOfPairs`. -/
noncomputable def cyc {n : ℕ} (σ : Equiv.Perm (Fin n)) (P : Finset (LatticePoint n)) :
    Finset (Finset (LatticePoint n)) := by
  classical
  exact (Finset.range (orderOf σ)).image fun j => permutePoints (σ ^ j) P

lemma mem_cyc_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (P Q : Finset (LatticePoint n)) :
    Q ∈ cyc σ P ↔ ∃ j < orderOf σ, permutePoints (σ ^ j) P = Q := by
  classical
  unfold cyc
  simp only [Finset.mem_image, Finset.mem_range]

lemma pp_pow_mem_cyc {n : ℕ} (σ : Equiv.Perm (Fin n)) (P : Finset (LatticePoint n)) (m : ℕ) :
    permutePoints (σ ^ m) P ∈ cyc σ P := by
  rw [mem_cyc_iff]
  refine ⟨m % orderOf σ, Nat.mod_lt _ (orderOf_pos σ), ?_⟩
  rw [pow_mod_orderOf]

lemma cyc_self {n : ℕ} (σ : Equiv.Perm (Fin n)) (P : Finset (LatticePoint n)) : P ∈ cyc σ P := by
  have := pp_pow_mem_cyc σ P 0
  rwa [pow_zero, pp_one] at this

lemma cyc_sub {n : ℕ} (σ : Equiv.Perm (Fin n)) (P P' : Finset (LatticePoint n)) (m : ℕ)
    (h : permutePoints (σ ^ m) P = P') : cyc σ P' ⊆ cyc σ P := by
  intro Q hQ
  obtain ⟨k, hk, rfl⟩ := (mem_cyc_iff σ P' Q).mp hQ
  rw [← h, ← pp_mul, ← pow_add]
  exact pp_pow_mem_cyc σ P _

lemma cyc_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) (P P' : Finset (LatticePoint n))
    (h : P' ∈ cyc σ P) : cyc σ P' = cyc σ P := by
  obtain ⟨j, hj, hjP⟩ := (mem_cyc_iff σ P P').mp h
  apply Finset.Subset.antisymm (cyc_sub σ P P' j hjP)
  apply cyc_sub σ P' P (orderOf σ - j)
  rw [← hjP, ← pp_mul, ← pow_add, Nat.sub_add_cancel hj.le, pow_orderOf_eq_one, pp_one]

lemma cyc_subset_pairs {n : ℕ} (r : ℝ) (hr : 0 ≤ r) (σ : Equiv.Perm (Fin n))
    (P : Finset (LatticePoint n)) (hP : P ∈ oppositePairs n r) : cyc σ P ⊆ oppositePairs n r := by
  intro Q hQ
  obtain ⟨j, hj, rfl⟩ := (mem_cyc_iff σ P Q).mp hQ
  exact pp_mem_pairs r hr _ P hP

lemma cyc_closed_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (Q : Finset (Finset (LatticePoint n))) :
    (∀ P ∈ Q, cyc σ P ⊆ Q) ↔ ∀ P ∈ Q, permutePoints σ P ∈ Q := by
  constructor
  · intro h P hP
    apply h P hP
    have := pp_pow_mem_cyc σ P 1
    rwa [pow_one] at this
  · intro h P hP
    have key : ∀ m : ℕ, permutePoints (σ ^ m) P ∈ Q := by
      intro m
      induction m with
      | zero => rw [pow_zero, pp_one]; exact hP
      | succ m ih =>
        rw [pow_succ', pp_mul]
        exact h _ ih
    intro Q' hQ'
    obtain ⟨j, -, rfl⟩ := (mem_cyc_iff σ P Q').mp hQ'
    exact key j

/-! ### Part 5: symmetric sets versus sets of pairs -/

def Sof {n : ℕ} (Q : Finset (Finset (LatticePoint n))) : Finset (LatticePoint n) :=
  insert 0 (Q.biUnion id)

lemma mem_pairs_iff {n : ℕ} (r : ℝ) (P : Finset (LatticePoint n)) :
    P ∈ oppositePairs n r ↔ ∃ x ∈ latticeBall n r, x ≠ 0 ∧ P = {x, -x} := by
  classical
  unfold oppositePairs
  simp only [Finset.mem_image, Finset.mem_erase]
  constructor
  · rintro ⟨x, ⟨h0, hb⟩, rfl⟩; exact ⟨x, hb, h0, rfl⟩
  · rintro ⟨x, hb, h0, rfl⟩; exact ⟨x, ⟨h0, hb⟩, rfl⟩

lemma pair_sub {n : ℕ} (r : ℝ) (P : Finset (LatticePoint n)) (Q : Finset (Finset (LatticePoint n)))
    (hP : P ∈ oppositePairs n r) (hQ : Q ⊆ oppositePairs n r) (h : P ⊆ Sof Q) : P ∈ Q := by
  classical
  obtain ⟨x, -, hx0, rfl⟩ := (mem_pairs_iff r P).mp hP
  have hxS : x ∈ Sof Q := h (by simp)
  unfold Sof at hxS
  rcases Finset.mem_insert.mp hxS with h0 | hxS
  · exact absurd h0 hx0
  · obtain ⟨P', hP'Q, hxP'⟩ := Finset.mem_biUnion.mp hxS
    obtain ⟨y, -, hy0, rfl⟩ := (mem_pairs_iff r P').mp (hQ hP'Q)
    simp only [id, Finset.mem_insert, Finset.mem_singleton] at hxP'
    rcases hxP' with rfl | rfl
    · exact hP'Q
    · have : ({-y, - -y} : Finset (LatticePoint n)) = {y, -y} := by
        rw [neg_neg]; exact Finset.pair_comm _ _
      rw [this]; exact hP'Q

lemma ball_neg {n : ℕ} (r : ℝ) (hr : 0 ≤ r) (x : LatticePoint n) :
    -x ∈ latticeBall n r ↔ x ∈ latticeBall n r := by
  rw [mem_latticeBall_iff r hr, mem_latticeBall_iff r hr]
  simp

lemma ball_zero {n : ℕ} (r : ℝ) (hr : 0 ≤ r) : (0 : LatticePoint n) ∈ latticeBall n r := by
  rw [mem_latticeBall_iff r hr]
  simp [hr]

lemma Sof_props {n : ℕ} (r : ℝ) (hr : 0 ≤ r) (Q : Finset (Finset (LatticePoint n)))
    (hQ : Q ⊆ oppositePairs n r) :
    Sof Q ⊆ latticeBall n r ∧ (0 : LatticePoint n) ∈ Sof Q ∧ ∀ x ∈ Sof Q, -x ∈ Sof Q := by
  classical
  refine ⟨?_, by simp [Sof], ?_⟩
  · intro x hx
    unfold Sof at hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ball_zero r hr
    · obtain ⟨P, hP, hxP⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨y, hy, -, rfl⟩ := (mem_pairs_iff r P).mp (hQ hP)
      simp only [id, Finset.mem_insert, Finset.mem_singleton] at hxP
      rcases hxP with rfl | rfl
      · exact hy
      · exact (ball_neg r hr y).mpr hy
  · intro x hx
    unfold Sof at hx ⊢
    rcases Finset.mem_insert.mp hx with rfl | hx
    · simp
    · obtain ⟨P, hP, hxP⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨y, hy, -, rfl⟩ := (mem_pairs_iff r P).mp (hQ hP)
      refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨{y, -y}, hP, ?_⟩)
      simp only [id, Finset.mem_insert, Finset.mem_singleton] at hxP ⊢
      rcases hxP with rfl | rfl
      · simp
      · simp

lemma Sof_surj {n : ℕ} (r : ℝ) (hr : 0 ≤ r) (S : Finset (LatticePoint n)) (hSB : S ⊆ latticeBall n r)
    (hS0 : 0 ∈ S) (hSsym : ∀ x ∈ S, -x ∈ S) :
    S = Sof ((oppositePairs n r).filter (fun P => P ⊆ S)) := by
  classical
  ext x
  unfold Sof
  simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_filter, id]
  constructor
  · intro hx
    by_cases hx0 : x = 0
    · left; exact hx0
    · right
      refine ⟨{x, -x}, ⟨?_, ?_⟩, by simp⟩
      · exact (mem_pairs_iff r _).mpr ⟨x, hSB hx, hx0, rfl⟩
      · intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact hx
        · exact hSsym _ hx
  · rintro (rfl | ⟨P, ⟨-, hPS⟩, hxP⟩)
    · exact hS0
    · exact hPS hxP

lemma pp_Sof {n : ℕ} (σ : Equiv.Perm (Fin n)) (Q : Finset (Finset (LatticePoint n))) :
    permutePoints σ (Sof Q) = Sof (Q.image (permutePoints σ)) := by
  classical
  ext x
  unfold Sof
  simp only [pp_eq, Finset.mem_image, Finset.mem_insert, Finset.mem_biUnion, id]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rcases hy with rfl | ⟨P, hP, hyP⟩
    · left; exact (pt_zero σ).symm
    · right
      exact ⟨P.image (pt σ), ⟨P, hP, pp_eq σ P ▸ rfl⟩, Finset.mem_image.mpr ⟨y, hyP, rfl⟩⟩
  · rintro (rfl | ⟨P', ⟨P, hP, rfl⟩, hxP⟩)
    · exact ⟨0, Or.inl rfl, pt_zero σ⟩
    · obtain ⟨y, hyP, rfl⟩ := Finset.mem_image.mp hxP
      exact ⟨y, Or.inr ⟨P, hP, hyP⟩, rfl⟩

lemma pp_card {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Finset (LatticePoint n)) :
    (permutePoints σ A).card = A.card := by
  classical
  rw [pp_eq]; exact Finset.card_image_of_injective _ (pt_inj σ)

lemma Sof_fixed_iff {n : ℕ} (r : ℝ) (hr : 0 ≤ r) (σ : Equiv.Perm (Fin n))
    (Q : Finset (Finset (LatticePoint n))) (hQ : Q ⊆ oppositePairs n r) :
    permutePoints σ (Sof Q) = Sof Q ↔ ∀ P ∈ Q, permutePoints σ P ∈ Q := by
  classical
  constructor
  · intro h P hP
    apply pair_sub r _ Q (pp_mem_pairs r hr σ P (hQ hP)) hQ
    rw [← h, pp_Sof]
    intro x hx
    unfold Sof
    refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨permutePoints σ P, ?_, hx⟩)
    exact Finset.mem_image_of_mem _ hP
  · intro h
    rw [pp_Sof]
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      unfold Sof at hx ⊢
      rcases Finset.mem_insert.mp hx with rfl | hx
      · simp
      · obtain ⟨P', hP', hxP'⟩ := Finset.mem_biUnion.mp hx
        obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hP'
        exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨_, h P hP, hxP'⟩)
    · have := pp_card σ (Sof Q)
      rw [pp_Sof] at this
      omega

/-! ### Part 6: counting fixed symmetric sets containing a given family -/

lemma count_fixed {n : ℕ} (r : ℝ) (hr : 0 ≤ r) (σ : Equiv.Perm (Fin n))
    (V : Finset (Finset (LatticePoint n))) (hV : V ⊆ oppositePairs n r) :
    (((latticeBall n r).powerset.filter (fun S => (0 ∈ S ∧ ∀ x ∈ S, -x ∈ S) ∧
        permutePoints σ S = S ∧ Sof V ⊆ S)).card) =
      2 ^ ((cyclesOfPairs r σ).filter (fun c => Disjoint c V)).card := by
  classical
  have hcount := count_closed (oppositePairs n r) V (cyc σ) (fun P => cyc_self σ P)
    (fun P P' h => cyc_eq σ P P' h) (fun P hP => cyc_subset_pairs r hr σ P hP) hV
  have hcyc : cyclesOfPairs r σ = (oppositePairs n r).image (cyc σ) := by
    unfold cyclesOfPairs cyc; congr
  rw [hcyc, ← hcount]
  symm
  apply Finset.card_bij (fun Q _ => Sof Q)
  · intro Q hQ
    rw [Finset.mem_filter, Finset.mem_powerset] at hQ
    obtain ⟨hQP, hQcl, hVQ⟩ := hQ
    obtain ⟨h1, h2, h3⟩ := Sof_props r hr Q hQP
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨h1, ⟨h2, h3⟩, ?_, ?_⟩
    · exact (Sof_fixed_iff r hr σ Q hQP).mpr ((cyc_closed_iff σ Q).mp hQcl)
    · intro x hx
      unfold Sof at hx ⊢
      rcases Finset.mem_insert.mp hx with rfl | hx
      · simp
      · obtain ⟨P, hP, hxP⟩ := Finset.mem_biUnion.mp hx
        exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨P, hVQ hP, hxP⟩)
  · intro Q hQ Q' hQ' h
    rw [Finset.mem_filter, Finset.mem_powerset] at hQ hQ'
    apply Finset.Subset.antisymm
    · intro P hP
      exact pair_sub r P Q' (hQ.1 hP) hQ'.1 (h ▸ fun x hx => by
        unfold Sof; exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨P, hP, hx⟩))
    · intro P hP
      exact pair_sub r P Q (hQ'.1 hP) hQ.1 (h ▸ fun x hx => by
        unfold Sof; exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨P, hP, hx⟩))
  · intro S hS
    rw [Finset.mem_filter, Finset.mem_powerset] at hS
    obtain ⟨hSB, ⟨hS0, hSsym⟩, hSfix, hVS⟩ := hS
    set Q := (oppositePairs n r).filter (fun P => P ⊆ S) with hQdef
    have hQP : Q ⊆ oppositePairs n r := Finset.filter_subset _ _
    have hSQ : S = Sof Q := Sof_surj r hr S hSB hS0 hSsym
    refine ⟨Q, ?_, hSQ.symm⟩
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨hQP, ?_, ?_⟩
    · rw [cyc_closed_iff]
      rw [hSQ] at hSfix
      exact (Sof_fixed_iff r hr σ Q hQP).mp hSfix
    · intro P hP
      refine Finset.mem_filter.mpr ⟨hV hP, ?_⟩
      intro x hx
      apply hVS
      unfold Sof
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨P, hP, hx⟩)

/-! ### Part 7: inclusion-exclusion -/

lemma indicator_identity {n : ℕ} (r : ℝ) (S : Finset (LatticePoint n)) (hS0 : 0 ∈ S) :
    ((if ∀ A ∈ forbiddenFamilies n r, ¬ (insert 0 (A.biUnion id) ⊆ S) then 1 else 0 : ℤ)) =
    ∑ F ∈ (forbiddenFamilies n r).powerset,
      (-1 : ℤ) ^ F.card * (if Sof (F.biUnion id) ⊆ S then 1 else 0) := by
  classical
  set forb := forbiddenFamilies n r with hforb
  set T := forb.filter (fun A => insert 0 (A.biUnion id) ⊆ S) with hT
  have hcond : ∀ F ∈ forb.powerset, (Sof (F.biUnion id) ⊆ S ↔ F ⊆ T) := by
    intro F hF
    rw [Finset.mem_powerset] at hF
    unfold Sof
    have key : (F.biUnion id).biUnion id ⊆ S ↔ ∀ A ∈ F, A.biUnion id ⊆ S := by
      constructor
      · intro h A hA x hx
        obtain ⟨P, hP, hxP⟩ := Finset.mem_biUnion.mp hx
        exact h (Finset.mem_biUnion.mpr ⟨P, Finset.mem_biUnion.mpr ⟨A, hA, hP⟩, hxP⟩)
      · intro h x hx
        obtain ⟨P, hP, hxP⟩ := Finset.mem_biUnion.mp hx
        obtain ⟨A, hA, hPA⟩ := Finset.mem_biUnion.mp hP
        exact h A hA (Finset.mem_biUnion.mpr ⟨P, hPA, hxP⟩)
    rw [Finset.insert_subset_iff, key]
    constructor
    · rintro ⟨-, h⟩ A hA
      refine Finset.mem_filter.mpr ⟨hF hA, ?_⟩
      rw [Finset.insert_subset_iff]
      exact ⟨hS0, h A hA⟩
    · intro h
      refine ⟨hS0, fun A hA => ?_⟩
      have := (Finset.mem_filter.mp (h hA)).2
      rw [Finset.insert_subset_iff] at this
      exact this.2
  have hsum : ∑ F ∈ forb.powerset, (-1 : ℤ) ^ F.card * (if Sof (F.biUnion id) ⊆ S then 1 else 0)
      = ∑ F ∈ forb.powerset, (if F ⊆ T then (-1 : ℤ) ^ F.card else 0) := by
    apply Finset.sum_congr rfl
    intro F hF
    by_cases h : F ⊆ T
    · rw [if_pos ((hcond F hF).mpr h), if_pos h, mul_one]
    · rw [if_neg (fun h' => h ((hcond F hF).mp h')), if_neg h, mul_zero]
  rw [hsum, ← Finset.sum_filter]
  have : forb.powerset.filter (fun F => F ⊆ T) = T.powerset := by
    ext F
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨h.trans (Finset.filter_subset _ _), h⟩
  rw [this, Finset.sum_powerset_neg_one_pow_card]
  by_cases h : T = ∅
  · rw [if_pos h, if_pos]
    intro A hA hc
    have : A ∈ T := Finset.mem_filter.mpr ⟨hA, hc⟩
    rw [h] at this
    simp at this
  · rw [if_neg h, if_neg]
    intro hall
    apply h
    rw [Finset.eq_empty_iff_forall_notMem]
    intro A hA
    exact hall A (Finset.mem_filter.mp hA).1 (Finset.mem_filter.mp hA).2

theorem fixed_count {n : ℕ} (r : ℝ) (hr : 0 ≤ r) (σ : Equiv.Perm (Fin n)) :
    (((admissible n r).filter (fun S => permutePoints σ S = S)).card : ℤ) =
      fixedCountFormula r σ := by
  classical
  set forb := forbiddenFamilies n r with hforb
  set Symfix := (latticeBall n r).powerset.filter (fun S => (0 ∈ S ∧ ∀ x ∈ S, -x ∈ S) ∧
      permutePoints σ S = S) with hSymfix
  have ha : (admissible n r).filter (fun S => permutePoints σ S = S) =
      Symfix.filter (fun S => ∀ A ∈ forb, ¬ (insert 0 (A.biUnion id) ⊆ S)) := by
    ext S
    unfold admissible
    simp only [Finset.mem_filter, Finset.mem_powerset, hSymfix]
    constructor
    · rintro ⟨⟨hSB, hS0, hsym, hrel⟩, hfix⟩
      exact ⟨⟨hSB, ⟨hS0, hsym⟩, hfix⟩, (admissible_iff r hr S hS0 hsym hSB).mp hrel⟩
    · rintro ⟨⟨hSB, ⟨hS0, hsym⟩, hfix⟩, hnf⟩
      exact ⟨⟨hSB, hS0, hsym, (admissible_iff r hr S hS0 hsym hSB).mpr hnf⟩, hfix⟩
  rw [ha, Finset.card_filter]
  push_cast
  have hsum : ∀ S ∈ Symfix, ((if ∀ A ∈ forb, ¬ (insert 0 (A.biUnion id) ⊆ S) then 1 else 0 : ℤ))
      = ∑ F ∈ forb.powerset, (-1 : ℤ) ^ F.card * (if Sof (F.biUnion id) ⊆ S then 1 else 0) := by
    intro S hS
    have hS0 : 0 ∈ S := (Finset.mem_filter.mp hS).2.1.1
    exact indicator_identity r S hS0
  rw [Finset.sum_congr rfl hsum, Finset.sum_comm]
  unfold fixedCountFormula
  apply Finset.sum_congr rfl
  intro F hF
  rw [← Finset.mul_sum]
  congr 1
  have hVP : F.biUnion id ⊆ oppositePairs n r := by
    intro P hP
    obtain ⟨A, hA, hPA⟩ := Finset.mem_biUnion.mp hP
    exact ((mem_forbiddenFamilies_iff r A).mp (Finset.mem_powerset.mp hF hA)).1 hPA
  have hset : Symfix.filter (fun S => Sof (F.biUnion id) ⊆ S) =
      (latticeBall n r).powerset.filter (fun S => (0 ∈ S ∧ ∀ x ∈ S, -x ∈ S) ∧
        permutePoints σ S = S ∧ Sof (F.biUnion id) ⊆ S) := by
    rw [hSymfix, Finset.filter_filter]
    apply Finset.filter_congr
    intro S _
    tauto
  rw [Finset.sum_boole, hset, count_fixed r hr σ (F.biUnion id) hVP]
  push_cast
  rfl

/-! ### Part 8: invariance of admissibility and the group action -/

lemma pt_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) (z : LatticePoint n) : pt σ (pt σ⁻¹ z) = z := by
  rw [← pt_mul, mul_inv_cancel, pt_one]

lemma rp_pt {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : LatticePoint n) :
    realPoint (pt σ x) = LinearMap.funLeft ℝ ℝ (σ.symm : Fin n → Fin n) (realPoint x) := by
  funext i; simp [realPoint, pt, LinearMap.funLeft]

lemma adm_pp {n : ℕ} (r : ℝ) (hr : 0 ≤ r) (σ : Equiv.Perm (Fin n)) (S : Finset (LatticePoint n))
    (hS : S ∈ admissible n r) : permutePoints σ S ∈ admissible n r := by
  classical
  unfold admissible at hS ⊢
  simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
  obtain ⟨hSB, hS0, hsym, hrel⟩ := hS
  have hSB' : permutePoints σ S ⊆ latticeBall n r := by
    intro x hx
    rw [pp_eq] at hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact (ball_pt r hr σ y).mpr (hSB hy)
  have hS0' : (0 : LatticePoint n) ∈ permutePoints σ S := by
    rw [pp_eq]; exact Finset.mem_image.mpr ⟨0, hS0, pt_zero σ⟩
  have hsym' : ∀ x ∈ permutePoints σ S, -x ∈ permutePoints σ S := by
    intro x hx
    rw [pp_eq] at hx ⊢
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨-y, hsym y hy, pt_neg σ y⟩
  refine ⟨hSB', hS0', hsym', ?_⟩
  intro z' hz'
  obtain ⟨hconv, h0, hsymC, hball⟩ := hull_props r S hS0 hsym hSB hr
  obtain ⟨hconv', h0', hsymC', hball'⟩ := hull_props r _ hS0' hsym' hSB' hr
  rw [relint_char _ hconv' hsymC' h0'] at hz'
  obtain ⟨-, a, ha, haz⟩ := hz'
  set L := LinearMap.funLeft ℝ ℝ (σ.symm : Fin n → Fin n) with hL
  have himg : realPoint '' (↑(permutePoints σ S) : Set (LatticePoint n)) =
      L '' (realPoint '' (S : Set (LatticePoint n))) := by
    rw [pp_eq, Finset.coe_image, Set.image_image, Set.image_image]
    apply Set.image_congr
    intro x _
    exact rp_pt σ x
  rw [himg, ← LinearMap.image_convexHull] at haz
  obtain ⟨c, hc, hcz⟩ := haz
  have hLinj : Function.Injective L := by
    intro g h hgh
    funext i
    have := congrFun hgh (σ i)
    simpa [hL, LinearMap.funLeft] using this
  have hcz' : c = a • realPoint (pt σ⁻¹ z') := by
    apply hLinj
    rw [hcz, map_smul, ← rp_pt, pt_inv]
  rw [hcz'] at hc
  have hzrel : realPoint (pt σ⁻¹ z') ∈ intrinsicInterior ℝ
      (convexHull ℝ (realPoint '' (S : Set (LatticePoint n)))) := by
    rw [relint_char _ hconv hsymC h0]
    have hapos : 0 < a := by linarith
    refine ⟨?_, a, ha, hc⟩
    have := hconv.smul_mem_of_zero_mem h0 hc
      (t := a⁻¹) ⟨by positivity, inv_le_one_of_one_le₀ ha.le⟩
    simpa [smul_smul, ne_of_gt hapos] using this
  have := hrel _ hzrel
  have h2 : pt σ (pt σ⁻¹ z') = pt σ 0 := by rw [this]
  rw [pt_inv, pt_zero] at h2
  exact h2

/-! ### Part 9: Burnside -/

noncomputable def admAction {n : ℕ} (r : ℝ) (hr : 0 ≤ r) :
    MulAction (Equiv.Perm (Fin n)) (admissible n r) where
  smul σ S := ⟨permutePoints σ S.1, adm_pp r hr σ S.1 S.2⟩
  one_smul S := Subtype.ext (pp_one S.1)
  mul_smul σ τ S := Subtype.ext (pp_mul σ τ S.1)

theorem main_aux {n : ℕ} (r : ℝ) (hr : 0 ≤ r) :
    ((admissible n r).card : ℤ) = fixedCountFormula r (1 : Equiv.Perm (Fin n)) ∧
    (n.factorial : ℤ) * (orbitCount n r : ℤ) = ∑ σ : Equiv.Perm (Fin n),
      fixedCountFormula r σ := by
  classical
  constructor
  · have h := fixed_count r hr (1 : Equiv.Perm (Fin n))
    rw [Finset.filter_true_of_mem (fun S _ => pp_one S)] at h
    exact h
  · let inst : MulAction (Equiv.Perm (Fin n)) (admissible n r) := admAction r hr
    have hsmul : ∀ (σ : Equiv.Perm (Fin n)) (S : admissible n r),
        ((σ • S : admissible n r) : Finset (LatticePoint n)) = permutePoints σ S.1 := fun _ _ => rfl
    have hfix : ∀ σ : Equiv.Perm (Fin n),
        Fintype.card (MulAction.fixedBy (admissible n r) σ) =
          ((admissible n r).filter (fun S => permutePoints σ S = S)).card := by
      intro σ
      have h1 : Fintype.card (MulAction.fixedBy (admissible n r) σ) =
          Fintype.card {S : admissible n r // σ • S = S} :=
        Fintype.card_congr (Equiv.subtypeEquivRight (fun S => MulAction.mem_fixedBy))
      rw [h1, Fintype.card_subtype]
      apply Finset.card_bij (fun S _ => S.1)
      · intro S hS
        rw [Finset.mem_filter] at hS ⊢
        refine ⟨S.2, ?_⟩
        have := hS.2
        have h2 := congrArg Subtype.val this
        rw [hsmul] at h2; exact h2
      · intro S _ S' _ h; exact Subtype.ext h
      · intro S hS
        rw [Finset.mem_filter] at hS
        refine ⟨⟨S, hS.1⟩, ?_, rfl⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, Subtype.ext ?_⟩
        rw [hsmul]; exact hS.2
    have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
      (Equiv.Perm (Fin n)) (admissible n r)
    let f : admissible n r → Finset (Finset (LatticePoint n)) :=
      fun S => Finset.univ.image (fun σ : Equiv.Perm (Fin n) => permutePoints σ S.1)
    have hf1 : ∀ S S' : admissible n r, (∃ σ : Equiv.Perm (Fin n), σ • S' = S) → f S = f S' := by
      rintro S S' ⟨σ, rfl⟩
      ext T
      simp only [f, Finset.mem_image, Finset.mem_univ, true_and, hsmul]
      constructor
      · rintro ⟨τ, rfl⟩
        exact ⟨τ * σ, (pp_mul τ σ S'.1)⟩
      · rintro ⟨τ, rfl⟩
        refine ⟨τ * σ⁻¹, ?_⟩
        rw [← pp_mul, mul_assoc, inv_mul_cancel, mul_one]
    have hf2 : ∀ S S' : admissible n r, f S = f S' → ∃ σ : Equiv.Perm (Fin n), σ • S' = S := by
      intro S S' h
      have : S.1 ∈ f S := by
        simp only [f, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨1, pp_one S.1⟩
      rw [h] at this
      simp only [f, Finset.mem_image, Finset.mem_univ, true_and] at this
      obtain ⟨σ, hσ⟩ := this
      exact ⟨σ, Subtype.ext hσ⟩
    have hf : ∀ a b : admissible n r,
        (MulAction.orbitRel (Equiv.Perm (Fin n)) (admissible n r)) a b → f a = f b := by
      intro a b h
      rw [MulAction.orbitRel_apply] at h
      obtain ⟨σ, hσ⟩ := MulAction.mem_orbit_iff.mp h
      exact hf1 a b ⟨σ, hσ⟩
    have hinj : Function.Injective (Quotient.lift (s := MulAction.orbitRel (Equiv.Perm (Fin n))
        (admissible n r)) f hf) := by
      intro a b
      induction a using Quotient.inductionOn
      induction b using Quotient.inductionOn
      intro h
      apply Quotient.sound
      show (MulAction.orbitRel (Equiv.Perm (Fin n)) (admissible n r)) _ _
      rw [MulAction.orbitRel_apply]
      obtain ⟨σ, hσ⟩ := hf2 _ _ h
      exact MulAction.mem_orbit_iff.mpr ⟨σ, hσ⟩
    have horb : orbitCount n r =
        Fintype.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin n)) (admissible n r)) := by
      unfold orbitCount
      rw [← Finset.card_univ, ← Finset.card_image_of_injective _ hinj]
      congr 1
      ext T
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨S, hS, rfl⟩
        exact ⟨Quotient.mk _ ⟨S, hS⟩, rfl⟩
      · rintro ⟨q, rfl⟩
        induction q using Quotient.inductionOn with
        | _ S => exact ⟨S.1, S.2, rfl⟩
    have hsum : ∑ σ : Equiv.Perm (Fin n), fixedCountFormula r σ =
        ∑ σ : Equiv.Perm (Fin n), (Fintype.card (MulAction.fixedBy (admissible n r) σ) : ℤ) := by
      apply Finset.sum_congr rfl
      intro σ _
      rw [hfix σ, ← fixed_count r hr σ]
    rw [hsum, ← Nat.cast_sum, hburn, horb, Fintype.card_perm, Fintype.card_fin]
    push_cast
    ring

end SON74

theorem OMA.solution : type_of% @OMA.S_mo_303751.main := by
  intro n _ r hr
  exact SON74.main_aux r hr.le
