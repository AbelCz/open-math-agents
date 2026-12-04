import OMAStatements.S_mo_337847

-- Problem: Is there a density theorem for Banach measure?
-- Upstream: formal-conjectures statements/mo-337847.lean:0 (declaration OMA.S_mo_337847.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- The statement is false. We construct a Banach measure (ultrafilter/compactness averaging over
-- translations, rotations and a reflection) and a set A = {x | floor (f (x 0)) even}, f a
-- discontinuous Q-linear functional, whose density is exactly 1/2 at every point for every
-- Banach measure.

open MeasureTheory Set Filter Topology

namespace OMA.BM
abbrev E := EuclideanSpace ℝ (Fin 2)

def Ext (ν : Set E → ENNReal) : Prop :=
  ν ∅ = 0 ∧ (∀ A B, Disjoint A B → ν (A ∪ B) = ν A + ν B) ∧
  (∀ A, NullMeasurableSet A volume → ν A = volume A)

def Inv (N : Set (E ≃ᵢ E)) (ν : Set E → ENNReal) : Prop :=
  ∀ g ∈ N, ∀ S : Set E, Bornology.IsBounded S → ν (g '' S) = ν S

lemma Ext.mono {ν : Set E → ENNReal} (h : Ext ν) {A B : Set E} (hAB : A ⊆ B) : ν A ≤ ν B := by
  have := h.2.1 A (B \ A) disjoint_sdiff_right
  rw [union_sdiff_cancel hAB] at this
  rw [this]; exact le_self_add

lemma iso_mp (g : E ≃ᵢ E) : MeasurePreserving g volume volume := by
  let L := (g.trans (IsometryEquiv.addRight (-(g 0)))).toRealLinearIsometryEquivOfMapZero
    (by simp)
  have h1 : (g : E → E) = (fun y => y + g 0) ∘ L := by
    funext x
    simp [L]
  rw [h1]
  exact (measurePreserving_add_right volume (g 0)).comp L.measurePreserving

lemma img_eq (g : E ≃ᵢ E) (A : Set E) : g '' A = g.symm ⁻¹' A := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro hx
    exact ⟨g.symm x, hx, by simp⟩

lemma iso_null (g : E ≃ᵢ E) {A : Set E} (hA : NullMeasurableSet A volume) :
    NullMeasurableSet (g '' A) volume := by
  rw [img_eq]
  exact hA.preimage (iso_mp g.symm).quasiMeasurePreserving

lemma iso_vol (g : E ≃ᵢ E) (A : Set E) : volume (g '' A) = volume A := by
  rw [img_eq]
  have := (iso_mp g.symm).map_eq
  conv_rhs => rw [← this]
  exact (MeasurableEquiv.map_apply (g.symm.toHomeomorph.toMeasurableEquiv) A).symm

lemma exists_lim {ι : Type} (U : Ultrafilter ι) (f : ι → ENNReal) :
    ∃ L, Tendsto f U (𝓝 L) := by
  obtain ⟨x, -, hx⟩ := isCompact_univ.ultrafilter_le_nhds' (U.map f) univ_mem
  exact ⟨x, hx⟩

noncomputable def ulim {ι : Type} (U : Ultrafilter ι) (f : ι → ENNReal) : ENNReal :=
  Classical.choose (exists_lim U f)

lemma ulim_spec {ι : Type} (U : Ultrafilter ι) (f : ι → ENNReal) :
    Tendsto f U (𝓝 (ulim U f)) := Classical.choose_spec (exists_lim U f)

lemma ulim_eq {ι : Type} (U : Ultrafilter ι) (f : ι → ENNReal) (c : ENNReal)
    (h : ∀ᶠ n in (U : Filter ι), f n = c) : ulim U f = c :=
  tendsto_nhds_unique (ulim_spec U f) ((tendsto_congr' h).mpr tendsto_const_nhds)

noncomputable def avgSeq (ν : Set E → ENNReal) (h : E ≃ᵢ E) (S : Set E) (n : ℕ) : ENNReal :=
  (∑ k ∈ Finset.range n, ν ((h ^ k) '' S)) / n

noncomputable def avg (ν : Set E → ENNReal) (h : E ≃ᵢ E) (S : Set E) : ENNReal :=
  ulim (Filter.hyperfilter ℕ) (avgSeq ν h S)

lemma avg_ext {ν : Set E → ENNReal} (hν : Ext ν) (h : E ≃ᵢ E) : Ext (avg ν h) := by
  refine ⟨?_, ?_, ?_⟩
  · apply ulim_eq
    refine Eventually.of_forall fun n => ?_
    simp [avgSeq, hν.1]
  · intro A B hAB
    have e : avgSeq ν h (A ∪ B) = fun n => avgSeq ν h A n + avgSeq ν h B n := by
      funext n
      simp only [avgSeq]
      rw [← ENNReal.add_div, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [image_union]
      exact hν.2.1 _ _ ((disjoint_image_iff (h ^ k).injective).2 hAB)
    have t := (ulim_spec (Filter.hyperfilter ℕ) (avgSeq ν h A)).add
      (ulim_spec (Filter.hyperfilter ℕ) (avgSeq ν h B))
    have t2 : Tendsto (fun n => avgSeq ν h A n + avgSeq ν h B n) (Filter.hyperfilter ℕ)
        (𝓝 (avg ν h (A ∪ B))) := by
      rw [← e]; exact ulim_spec _ _
    exact tendsto_nhds_unique t2 t
  · intro A hA
    apply ulim_eq
    have : ∀ᶠ n in (atTop : Filter ℕ), avgSeq ν h A n = volume A := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      simp only [avgSeq]
      have : ∀ k ∈ Finset.range n, ν ((h ^ k) '' A) = volume A := fun k _ => by
        rw [hν.2.2 _ (iso_null _ hA), iso_vol]
      rw [Finset.sum_congr rfl this]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [mul_comm, mul_div_assoc, ENNReal.div_self, mul_one] <;> simp <;> omega
    exact this.filter_mono Nat.hyperfilter_le_atTop

lemma bounded_bound {ν : Set E → ENNReal} (hν : Ext ν) {S : Set E} (hS : Bornology.IsBounded S) :
    ∃ C : ENNReal, C ≠ ⊤ ∧ ∀ g : E ≃ᵢ E, ν (g '' S) ≤ C := by
  obtain ⟨r, hr⟩ := hS.subset_ball (0 : E)
  refine ⟨volume (Metric.ball (0 : E) r), measure_ball_lt_top.ne, fun g => ?_⟩
  calc ν (g '' S) ≤ ν (g '' Metric.ball (0 : E) r) := hν.mono (image_mono hr)
    _ = volume (g '' Metric.ball (0 : E) r) :=
        hν.2.2 _ (iso_null g measurableSet_ball.nullMeasurableSet)
    _ = _ := iso_vol g _

lemma avg_inv_self {ν : Set E → ENNReal} (hν : Ext ν) (h : E ≃ᵢ E) (S : Set E)
    (hS : Bornology.IsBounded S) : avg ν h (h '' S) = avg ν h S := by
  obtain ⟨C, hC, hCb⟩ := bounded_bound hν hS
  have e : avgSeq ν h (h '' S) = fun n => (∑ k ∈ Finset.range n, ν ((h ^ (k + 1)) '' S)) / n := by
    funext n
    simp only [avgSeq]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_succ, IsometryEquiv.coe_mul, image_comp]
  have t0 : Tendsto (fun n : ℕ => C / n) (Filter.hyperfilter ℕ) (𝓝 0) := by
    have : Tendsto (fun n : ℕ => C * (n : ENNReal)⁻¹) atTop (𝓝 (C * 0)) :=
      ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero (Or.inr hC)
    have h2 : Tendsto (fun n : ℕ => C / n) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using this
    exact h2.mono_left Nat.hyperfilter_le_atTop
  have tS := ulim_spec (Filter.hyperfilter ℕ) (avgSeq ν h S)
  have tH := ulim_spec (Filter.hyperfilter ℕ) (avgSeq ν h (h '' S))
  apply le_antisymm
  · have := le_of_tendsto_of_tendsto tH (tS.add t0) (Eventually.of_forall fun n => ?_)
    · simpa [avg] using this
    · rw [e]
      simp only [avgSeq]
      rw [← ENNReal.add_div]
      gcongr
      have h1 := Finset.sum_range_succ' (fun k => ν ((h ^ k) '' S)) n
      have h2 := Finset.sum_range_succ (fun k => ν ((h ^ k) '' S)) n
      calc _ ≤ ∑ k ∈ Finset.range n, ν ((h ^ (k + 1)) '' S) + ν (⇑(h ^ 0) '' S) := le_self_add
        _ = _ := h1.symm
        _ = _ := h2
        _ ≤ _ := by gcongr; exact hCb _
  · have := le_of_tendsto_of_tendsto tS (tH.add t0) (Eventually.of_forall fun n => ?_)
    · simpa [avg] using this
    · rw [e]
      simp only [avgSeq]
      rw [← ENNReal.add_div]
      gcongr
      have h1 := Finset.sum_range_succ' (fun k => ν ((h ^ k) '' S)) n
      have h2 := Finset.sum_range_succ (fun k => ν ((h ^ k) '' S)) n
      calc _ ≤ ∑ k ∈ Finset.range n, ν ((h ^ k) '' S) + ν (⇑(h ^ n) '' S) := le_self_add
        _ = _ := h2.symm
        _ = _ := h1
        _ ≤ _ := by gcongr; exact hCb _

lemma avg_inv_other {ν : Set E → ENNReal} (N : Set (E ≃ᵢ E)) (hN : Inv N ν)
    (h : E ≃ᵢ E) (hn : ∀ k ∈ N, ∃ k' ∈ N, h * k = k' * h) : Inv N (avg ν h) := by
  intro k hk S hS
  have key : ∀ j : ℕ, ∀ k ∈ N, ∃ k' ∈ N, h ^ j * k = k' * h ^ j := by
    intro j
    induction j with
    | zero => intro k hk; exact ⟨k, hk, by simp⟩
    | succ j ih =>
      intro k hk
      obtain ⟨k1, hk1, e1⟩ := hn k hk
      obtain ⟨k2, hk2, e2⟩ := ih k1 hk1
      refine ⟨k2, hk2, ?_⟩
      rw [pow_succ, mul_assoc, e1, ← mul_assoc, e2, mul_assoc]
  have e : avgSeq ν h (k '' S) = avgSeq ν h S := by
    funext n
    simp only [avgSeq]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨k', hk', e'⟩ := key j k hk
    rw [← image_comp, ← IsometryEquiv.coe_mul, e', IsometryEquiv.coe_mul, image_comp]
    exact hN k' hk' _ ((h ^ j).isometry.lipschitz.isBounded_image hS)
  simp only [avg, e]

lemma step {N : Set (E ≃ᵢ E)} (h : E ≃ᵢ E) (hn : ∀ k ∈ N, ∃ k' ∈ N, h * k = k' * h)
    (hex : ∃ ν, Ext ν ∧ Inv N ν) : ∃ ν, Ext ν ∧ Inv (insert h N) ν := by
  obtain ⟨ν, hν, hN⟩ := hex
  refine ⟨avg ν h, avg_ext hν h, ?_⟩
  intro g hg S hS
  rcases hg with rfl | hg
  · exact avg_inv_self hν g S hS
  · exact avg_inv_other N hN h hn g hg S hS

lemma step_fin {N H : Set (E ≃ᵢ E)} (hc : ∀ a ∈ H, ∀ b ∈ H, a * b = b * a)
    (hn : ∀ h ∈ H, ∀ k ∈ N, ∃ k' ∈ N, h * k = k' * h)
    (hex : ∃ ν, Ext ν ∧ Inv N ν) (F : Finset (E ≃ᵢ E)) :
    (↑F ⊆ H) → ∃ ν, Ext ν ∧ Inv (N ∪ ↑F) ν := by
  classical
  induction F using Finset.induction_on with
  | empty => intro _; simpa using hex
  | insert a F _ ih =>
    intro hF
    have hF' : (↑F : Set (E ≃ᵢ E)) ⊆ H := fun x hx => hF (by simp [hx])
    have ha : a ∈ H := hF (by simp)
    obtain ⟨ν, hν, hI⟩ := step a (N := N ∪ ↑F) (by
      rintro k (hk | hk)
      · obtain ⟨k', hk', e⟩ := hn a ha k hk
        exact ⟨k', Or.inl hk', e⟩
      · exact ⟨k, Or.inr hk, hc a ha k (hF' hk)⟩) (ih hF')
    refine ⟨ν, hν, fun g hg => hI g ?_⟩
    rcases hg with hg | hg
    · exact Or.inr (Or.inl hg)
    · rcases Finset.mem_insert.1 hg with rfl | hg
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hg)

lemma isClosed_Ext : IsClosed {ν : Set E → ENNReal | Ext ν} := by
  have : {ν : Set E → ENNReal | Ext ν} = {ν | ν ∅ = 0} ∩
      ((⋂ A, ⋂ B, ⋂ (_ : Disjoint A B), {ν | ν (A ∪ B) = ν A + ν B}) ∩
       (⋂ A, ⋂ (_ : NullMeasurableSet A volume), {ν | ν A = volume A})) := by
    ext ν; simp [Ext]
  rw [this]
  refine (isClosed_eq (continuous_apply _) continuous_const).inter (IsClosed.inter ?_ ?_)
  · exact isClosed_iInter fun A => isClosed_iInter fun B => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply _) ((continuous_apply A).add (continuous_apply B))
  · exact isClosed_iInter fun A => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply _) continuous_const

lemma isClosed_Inv (N : Set (E ≃ᵢ E)) : IsClosed {ν : Set E → ENNReal | Inv N ν} := by
  have : {ν : Set E → ENNReal | Inv N ν} =
      ⋂ g, ⋂ (_ : g ∈ N), ⋂ S, ⋂ (_ : Bornology.IsBounded S), {ν | ν (g '' S) = ν S} := by
    ext ν; simp [Inv]
  rw [this]
  exact isClosed_iInter fun A => isClosed_iInter fun B => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_eq (continuous_apply _) (continuous_apply _)

lemma step_all {N H : Set (E ≃ᵢ E)} (hc : ∀ a ∈ H, ∀ b ∈ H, a * b = b * a)
    (hn : ∀ h ∈ H, ∀ k ∈ N, ∃ k' ∈ N, h * k = k' * h)
    (hex : ∃ ν, Ext ν ∧ Inv N ν) : ∃ ν, Ext ν ∧ Inv (N ∪ H) ν := by
  classical
  let t : (E ≃ᵢ E) → Set (Set E → ENNReal) := fun g =>
    {ν | Ext ν} ∩ ({ν | Inv N ν} ∩ {ν | Inv ({g} ∩ H) ν})
  have hcl : ∀ g, IsClosed (t g) := fun g =>
    isClosed_Ext.inter ((isClosed_Inv N).inter (isClosed_Inv _))
  have hfin : ∀ u : Finset (E ≃ᵢ E), ((univ : Set (Set E → ENNReal)) ∩ ⋂ i ∈ u, t i).Nonempty := by
    intro u
    obtain ⟨ν, hν, hI⟩ := step_fin hc hn hex (u.filter (· ∈ H)) (by
      intro x hx; simpa using (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2)
    refine ⟨ν, mem_univ _, ?_⟩
    simp only [mem_iInter]
    intro g hg
    refine ⟨hν, fun k hk => hI k (Or.inl hk), fun k hk => hI k (Or.inr ?_)⟩
    obtain ⟨rfl, hkH⟩ := hk
    simp [hg, hkH]
  obtain ⟨ν, -, hν⟩ := isCompact_univ.inter_iInter_nonempty t hcl hfin
  simp only [mem_iInter] at hν
  refine ⟨ν, (hν 1).1, ?_⟩
  rintro g (hg | hg)
  · exact (hν 1).2.1 g hg
  · exact (hν g).2.2 g ⟨rfl, hg⟩


lemma ext_fin (𝒜 : Finset (Set E)) (h𝒜 : ∀ A ∈ 𝒜, NullMeasurableSet A volume) :
    ∃ ν : Set E → ENNReal, ν ∅ = 0 ∧ (∀ A B, Disjoint A B → ν (A ∪ B) = ν A + ν B) ∧
      ∀ A ∈ 𝒜, ν A = volume A := by
  classical
  let C : Finset (Set E) → Set E := fun T => {y | ∀ A ∈ 𝒜, y ∈ A ↔ A ∈ T}
  let p : Finset (Set E) → E := fun T => if h : (C T).Nonempty then h.some else 0
  have hp : ∀ T, (C T).Nonempty → p T ∈ C T := fun T h => by
    simp only [p, dif_pos h]; exact h.some_mem
  have hCm : ∀ T, NullMeasurableSet (C T) volume := by
    intro T
    have : C T = ⋂ A ∈ 𝒜, {y | y ∈ A ↔ A ∈ T} := by
      ext y; simp [C]
    rw [this]
    refine NullMeasurableSet.biInter 𝒜.countable_toSet fun A hA => ?_
    by_cases hAT : A ∈ T
    · simpa [hAT] using h𝒜 A hA
    · simp only [hAT, iff_false]
      exact (h𝒜 A hA).compl
  refine ⟨fun S => ∑ T ∈ 𝒜.powerset, if p T ∈ S then volume (C T) else 0, by simp, ?_, ?_⟩
  · intro A B hAB
    simp only
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases h1 : p T ∈ A
    · have h2 : p T ∉ B := fun h2 => Set.disjoint_left.1 hAB h1 h2
      simp [h1, h2]
    · by_cases h2 : p T ∈ B <;> simp [h1, h2]
  · intro A hA
    simp only
    have e1 : ∀ T ∈ 𝒜.powerset, (if p T ∈ A then volume (C T) else 0) =
        if A ∈ T then volume (C T) else 0 := by
      intro T _
      by_cases hne : (C T).Nonempty
      · have := hp T hne A hA
        by_cases hAT : A ∈ T
        · simp [hAT, this.2 hAT]
        · have : p T ∉ A := fun h => hAT (this.1 h)
          simp [hAT, this]
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        simp [hne]
    rw [Finset.sum_congr rfl e1, ← Finset.sum_filter]
    have hU : A = ⋃ T ∈ 𝒜.powerset.filter (fun T => A ∈ T), C T := by
      ext y
      simp only [mem_iUnion, Finset.mem_filter, Finset.mem_powerset, exists_prop]
      constructor
      · intro hy
        refine ⟨𝒜.filter (fun B => y ∈ B), ⟨Finset.filter_subset _ _, by simp [hA, hy]⟩, ?_⟩
        intro B hB
        simp [hB]
      · rintro ⟨T, ⟨_, hAT⟩, hy⟩
        exact (hy A hA).2 hAT
    conv_rhs => rw [hU]
    symm
    apply measure_biUnion_finset₀
    · intro T hT T' hT' hne
      apply Disjoint.aedisjoint
      show Disjoint (C T) (C T')
      rw [Set.disjoint_left]
      intro y hy hy'
      apply hne
      simp only [Finset.coe_filter, Finset.mem_powerset, mem_setOf_eq] at hT hT'
      ext B
      constructor
      · intro hB
        exact (hy' B (hT.1 hB)).1 ((hy B (hT.1 hB)).2 hB)
      · intro hB
        exact (hy B (hT'.1 hB)).1 ((hy' B (hT'.1 hB)).2 hB)
    · intro T _
      exact hCm T

lemma ext_exists : ∃ ν : Set E → ENNReal, Ext ν := by
  classical
  let t : Set E → Set (Set E → ENNReal) := fun A =>
    {ν | ν ∅ = 0} ∩ ((⋂ A, ⋂ B, ⋂ (_ : Disjoint A B), {ν | ν (A ∪ B) = ν A + ν B}) ∩
      (⋂ (_ : NullMeasurableSet A volume), {ν | ν A = volume A}))
  have hcl : ∀ A, IsClosed (t A) := by
    intro A
    refine (isClosed_eq (continuous_apply _) continuous_const).inter (IsClosed.inter ?_ ?_)
    · exact isClosed_iInter fun A => isClosed_iInter fun B => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply _) ((continuous_apply A).add (continuous_apply B))
    · exact isClosed_iInter fun _ => isClosed_eq (continuous_apply _) continuous_const
  have hfin : ∀ u : Finset (Set E), ((univ : Set (Set E → ENNReal)) ∩ ⋂ i ∈ u, t i).Nonempty := by
    intro u
    obtain ⟨ν, h0, h1, h2⟩ := ext_fin (u.filter (fun A => NullMeasurableSet A volume))
      (fun A hA => (Finset.mem_filter.1 hA).2)
    refine ⟨ν, mem_univ _, ?_⟩
    simp only [mem_iInter]
    intro A hA
    refine ⟨h0, ?_, ?_⟩
    · simp only [mem_iInter]
      exact fun A B hAB => h1 A B hAB
    · simp only [mem_iInter]
      exact fun hm => h2 A (Finset.mem_filter.2 ⟨hA, hm⟩)
  obtain ⟨ν, -, hν⟩ := isCompact_univ.inter_iInter_nonempty t hcl hfin
  simp only [mem_iInter] at hν
  refine ⟨ν, (hν ∅).1, ?_, ?_⟩
  · have := (hν ∅).2.1
    simp only [mem_iInter] at this
    exact fun A B hAB => this A B hAB
  · intro A hA
    have := (hν A).2.2
    simp only [mem_iInter] at this
    exact this hA

noncomputable def tr (v : E) : E ≃ᵢ E := IsometryEquiv.addRight v

def rotFun (c s : ℝ) (x : E) : E := !₂[c * x 0 - s * x 1, s * x 0 + c * x 1]

lemma rotFun_inv (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (x : E) :
    rotFun c s (rotFun c (-s) x) = x := by
  ext i
  fin_cases i
  · simp [rotFun]; linear_combination (x 0) * h
  · simp [rotFun]; linear_combination (x 1) * h

lemma rotFun_isom (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) : Isometry (rotFun c s) := by
  refine Isometry.of_dist_eq fun x y => ?_
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  congr 1
  simp [Fin.sum_univ_two, rotFun, Real.dist_eq, sq_abs]
  linear_combination ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) * h

noncomputable def rot (p : {p : ℝ × ℝ // p.1 ^ 2 + p.2 ^ 2 = 1}) : E ≃ᵢ E :=
  IsometryEquiv.mk' (rotFun p.1.1 p.1.2) (rotFun p.1.1 (-p.1.2))
    (rotFun_inv _ _ p.2) (rotFun_isom _ _ p.2)

def reflFun (x : E) : E := !₂[x 0, - x 1]

noncomputable def refl : E ≃ᵢ E :=
  IsometryEquiv.mk' reflFun reflFun
    (fun x => by ext i; fin_cases i <;> simp [reflFun])
    (Isometry.of_dist_eq fun x y => by
      rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
      congr 1
      simp [Fin.sum_univ_two, reflFun])

lemma tr_apply (v x : E) : tr v x = x + v := rfl
lemma rot_apply (p : {p : ℝ × ℝ // p.1 ^ 2 + p.2 ^ 2 = 1}) (x : E) :
    rot p x = rotFun p.1.1 p.1.2 x := rfl
lemma refl_apply (x : E) : refl x = reflFun x := rfl

lemma tr_comm (u v : E) : tr u * tr v = tr v * tr u := by
  ext x : 1
  simp only [IsometryEquiv.mul_apply, tr_apply]
  abel

lemma rot_comm (p q : {p : ℝ × ℝ // p.1 ^ 2 + p.2 ^ 2 = 1}) : rot p * rot q = rot q * rot p := by
  ext x : 1
  simp only [IsometryEquiv.mul_apply, rot_apply, refl_apply, tr_apply]
  ext i
  fin_cases i <;> simp [rotFun] <;> ring

lemma rot_tr (p : {p : ℝ × ℝ // p.1 ^ 2 + p.2 ^ 2 = 1}) (v : E) :
    rot p * tr v = tr (rot p v) * rot p := by
  ext x : 1
  simp only [IsometryEquiv.mul_apply, rot_apply, refl_apply, tr_apply]
  ext i
  fin_cases i <;> simp [rotFun] <;> ring

lemma refl_tr (v : E) : refl * tr v = tr (refl v) * refl := by
  ext x : 1
  simp only [IsometryEquiv.mul_apply, rot_apply, refl_apply, tr_apply]
  ext i
  fin_cases i <;> simp [reflFun] <;> ring

lemma refl_rot (p : {p : ℝ × ℝ // p.1 ^ 2 + p.2 ^ 2 = 1}) :
    refl * rot p = rot ⟨(p.1.1, -p.1.2), by simpa using p.2⟩ * refl := by
  ext x : 1
  simp only [IsometryEquiv.mul_apply, rot_apply, refl_apply, tr_apply]
  ext i
  fin_cases i <;> simp [reflFun, rotFun] <;> ring

lemma inner2 (x y : E) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

lemma classify (g : E ≃ᵢ E) : ∃ v p, g = tr v * rot p ∨ g = tr v * (rot p * refl) := by
  let L := (g.trans (IsometryEquiv.addRight (-(g 0)))).toRealLinearIsometryEquivOfMapZero
    (by simp)
  have hL : ∀ x, g x = L x + g 0 := by intro x; simp [L]
  set a := L (EuclideanSpace.single 0 1) with ha
  set b := L (EuclideanSpace.single 1 1) with hb
  have haa : a 0 ^ 2 + a 1 ^ 2 = 1 := by
    have := L.inner_map_map (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)
    rw [inner2, inner2] at this
    simp at this
    rw [← this]; ring
  have hbb : b 0 ^ 2 + b 1 ^ 2 = 1 := by
    have := L.inner_map_map (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1)
    rw [inner2, inner2] at this
    simp at this
    rw [← this]; ring
  have hab : a 0 * b 0 + a 1 * b 1 = 0 := by
    have := L.inner_map_map (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
    rw [inner2, inner2] at this
    simpa using this
  have hx : ∀ x : E, L x = x 0 • a + x 1 • b := by
    intro x
    have : x = x 0 • EuclideanSpace.single 0 1 + x 1 • EuclideanSpace.single 1 1 := by
      ext i; fin_cases i <;> simp
    conv_lhs => rw [this]
    simp [map_add, map_smul, ha, hb]
  have hd : (a 0 * b 1 - a 1 * b 0 - 1) * (a 0 * b 1 - a 1 * b 0 + 1) = 0 := by
    linear_combination (b 0 ^ 2 + b 1 ^ 2) * haa + hbb - (a 0 * b 0 + a 1 * b 1) * hab
  refine ⟨g 0, ⟨(a 0, a 1), haa⟩, ?_⟩
  rcases mul_eq_zero.1 hd with h1 | h1
  · left
    have hb0 : b 0 = - a 1 := by
      linear_combination (-b 0) * haa + a 0 * hab - a 1 * h1
    have hb1 : b 1 = a 0 := by
      linear_combination (-b 1) * haa + a 1 * hab + a 0 * h1
    ext x : 1
    simp only [IsometryEquiv.mul_apply, rot_apply, refl_apply, tr_apply]
    rw [hL, hx]
    congr 1
    ext i
    fin_cases i
    · simp [rotFun, hb0]; ring
    · simp [rotFun, hb1]; ring
  · right
    have hb0 : b 0 = a 1 := by
      linear_combination (-b 0) * haa + a 0 * hab - a 1 * h1
    have hb1 : b 1 = - a 0 := by
      linear_combination (-b 1) * haa + a 1 * hab + a 0 * h1
    ext x : 1
    simp only [IsometryEquiv.mul_apply, rot_apply, refl_apply, tr_apply]
    rw [hL, hx]
    congr 1
    ext i
    fin_cases i
    · simp [rotFun, reflFun, hb0]; ring
    · simp [rotFun, reflFun, hb1]; ring

lemma full_inv {ν : Set E → ENNReal}
    (hI : Inv (insert refl ((∅ ∪ range tr) ∪ range rot)) ν) (g : E ≃ᵢ E) (S : Set E)
    (hS : Bornology.IsBounded S) : ν (g '' S) = ν S := by
  have hT : ∀ v, ∀ S : Set E, Bornology.IsBounded S → ν (tr v '' S) = ν S := fun v =>
    hI _ (Or.inr (Or.inl (Or.inr ⟨v, rfl⟩)))
  have hR : ∀ p, ∀ S : Set E, Bornology.IsBounded S → ν (rot p '' S) = ν S := fun p =>
    hI _ (Or.inr (Or.inr ⟨p, rfl⟩))
  have hF : ∀ S : Set E, Bornology.IsBounded S → ν (refl '' S) = ν S := hI _ (Or.inl rfl)
  have bi : ∀ (k : E ≃ᵢ E) (S : Set E), Bornology.IsBounded S → Bornology.IsBounded (k '' S) :=
    fun k S h => k.isometry.lipschitz.isBounded_image h
  obtain ⟨v, p, rfl | rfl⟩ := classify g
  · rw [IsometryEquiv.coe_mul, image_comp, hT v _ (bi _ _ hS), hR p _ hS]
  · rw [IsometryEquiv.coe_mul, image_comp, hT v _ (bi _ _ hS), IsometryEquiv.coe_mul, image_comp,
      hR p _ (bi _ _ hS), hF _ hS]

lemma exists_inv : ∃ ν : Set E → ENNReal, Ext ν ∧
    ∀ (g : E ≃ᵢ E) (S : Set E), Bornology.IsBounded S → ν (g '' S) = ν S := by
  obtain ⟨ν0, h0⟩ := ext_exists
  have s0 : ∃ ν, Ext ν ∧ Inv ∅ ν := ⟨ν0, h0, fun g hg => absurd hg (notMem_empty g)⟩
  have s1 : ∃ ν, Ext ν ∧ Inv (∅ ∪ range tr) ν := by
    refine step_all ?_ ?_ s0
    · rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
      exact tr_comm u v
    · intro h _ k hk
      exact absurd hk (notMem_empty k)
  have s2 : ∃ ν, Ext ν ∧ Inv ((∅ ∪ range tr) ∪ range rot) ν := by
    refine step_all ?_ ?_ s1
    · rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
      exact rot_comm u v
    · rintro _ ⟨p, rfl⟩ k (hk | ⟨v, rfl⟩)
      · exact absurd hk (notMem_empty k)
      · exact ⟨_, Or.inr ⟨_, rfl⟩, rot_tr p v⟩
  obtain ⟨ν, hν, hI⟩ := step refl (N := (∅ ∪ range tr) ∪ range rot) (by
    rintro k ((hk | ⟨v, rfl⟩) | ⟨p, rfl⟩)
    · exact absurd hk (notMem_empty k)
    · exact ⟨_, Or.inl (Or.inr ⟨_, rfl⟩), refl_tr v⟩
    · exact ⟨_, Or.inr ⟨_, rfl⟩, refl_rot p⟩) s2
  exact ⟨ν, hν, full_inv hI⟩

noncomputable def trunc (ν : Set E → ENNReal) (S : Set E) : ENNReal :=
  ⨆ n : ℕ, ν (S ∩ Metric.ball 0 n)

lemma trunc_banach {ν : Set E → ENNReal} (hν : Ext ν)
    (hI : ∀ (g : E ≃ᵢ E) (S : Set E), Bornology.IsBounded S → ν (g '' S) = ν S) :
    OMA.S_mo_337847.IsBanachMeasure (trunc ν) := by
  have mono : ∀ A : Set E, Monotone fun n : ℕ => ν (A ∩ Metric.ball 0 n) := fun A m n h =>
    hν.mono (inter_subset_inter_right _ (Metric.ball_subset_ball (by exact_mod_cast h)))
  have key : ∀ (g : E ≃ᵢ E) (A : Set E), trunc ν (g '' A) ≤ trunc ν A := by
    intro g A
    refine iSup_le fun n => ?_
    obtain ⟨m, hm⟩ := exists_nat_ge (n + dist (g.symm 0) 0)
    calc ν (g '' A ∩ Metric.ball 0 n) ≤ ν (g '' (A ∩ Metric.ball 0 m)) := hν.mono (by
          rintro _ ⟨⟨x, hx, rfl⟩, hb⟩
          refine ⟨x, ⟨hx, ?_⟩, rfl⟩
          have e : dist x (g.symm 0) = dist (g x) 0 := by
            rw [← g.dist_eq]; simp
          have h1 : dist (g x) 0 < n := hb
          have h2 := dist_triangle x (g.symm 0) 0
          rw [Metric.mem_ball]
          linarith)
      _ = ν (A ∩ Metric.ball 0 m) := hI g _ (Metric.isBounded_ball.subset inter_subset_right)
      _ ≤ _ := le_iSup (fun n : ℕ => ν (A ∩ Metric.ball 0 n)) m
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [trunc, hν.1]
  · intro A B hAB
    simp only [trunc]
    rw [ENNReal.iSup_add_iSup_of_monotone (mono A) (mono B)]
    congr 1
    funext n
    rw [union_inter_distrib_right]
    exact hν.2.1 _ _ (hAB.mono inter_subset_left inter_subset_left)
  · intro g A
    refine le_antisymm (key g A) ?_
    have := key g.symm (g '' A)
    have e : g.symm '' (g '' A) = A := by
      rw [← image_comp]; simp
    rwa [e] at this
  · intro A hA
    simp only [trunc]
    have : ∀ n : ℕ, ν (A ∩ Metric.ball 0 n) = volume (A ∩ Metric.ball 0 n) := fun n =>
      hν.2.2 _ (hA.inter measurableSet_ball.nullMeasurableSet)
    simp only [this]
    have m2 : Monotone fun n : ℕ => A ∩ Metric.ball (0 : E) n := fun m n h =>
      inter_subset_inter_right _ (Metric.ball_subset_ball (by exact_mod_cast h))
    rw [← m2.measure_iUnion, ← inter_iUnion, Metric.iUnion_ball_nat, inter_univ]

lemma exists_banach : ∃ μ : Set E → ENNReal, OMA.S_mo_337847.IsBanachMeasure μ := by
  obtain ⟨ν, hν, hI⟩ := exists_inv
  exact ⟨trunc ν, trunc_banach hν hI⟩

lemma exists_f : ∃ f : ℝ →ₗ[ℚ] ℚ, (∀ q : ℚ, f (q : ℝ) = 0) ∧ ∃ v : ℝ, f v = 1 := by
  let p : Submodule ℚ ℝ := LinearMap.range (Algebra.linearMap ℚ ℝ)
  have hp : p < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro h
    have : Real.sqrt 2 ∈ p := h ▸ Submodule.mem_top
    obtain ⟨q, hq⟩ := this
    exact irrational_sqrt_two ⟨q, by simpa using hq⟩
  obtain ⟨f, hf, hpf⟩ := Submodule.exists_le_ker_of_lt_top p hp
  have : ∃ w, f w ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (LinearMap.ext h)
  obtain ⟨w, hw⟩ := this
  refine ⟨f, fun q => hpf ⟨q, by simp⟩, (f w)⁻¹ • w, by simp [hw]⟩

def SA (f : ℝ →ₗ[ℚ] ℚ) : Set E := {x | Even ⌊f (x 0)⌋}

lemma SA_per (f : ℝ →ₗ[ℚ] ℚ) (k : E) (hk : f (k 0) = 0) (x : E) : x + k ∈ SA f ↔ x ∈ SA f := by
  simp [SA, map_add, hk]

lemma SA_flip (f : ℝ →ₗ[ℚ] ℚ) (v : E) (hv : f (v 0) = 1) (x : E) :
    x + v ∈ SA f ↔ x ∉ SA f := by
  simp [SA, map_add, hv, Int.even_add_one]

lemma tr_img (k y : E) (ε : ℝ) (B : Set E) :
    tr k '' (Metric.ball y ε ∩ B) = Metric.ball (y + k) ε ∩ {z | z - k ∈ B} := by
  ext z
  constructor
  · rintro ⟨w, ⟨hw, hB⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [tr_apply, Metric.mem_ball, dist_add_right]; exact hw
    · simpa [tr_apply] using hB
  · rintro ⟨hz, hB⟩
    refine ⟨z - k, ⟨?_, hB⟩, by simp [tr_apply]⟩
    rw [Metric.mem_ball] at hz ⊢
    rwa [← dist_add_right _ _ k, sub_add_cancel]

lemma ball_cont (ε : ℝ) (δ : NNReal) (hδ : 0 < δ) : ∃ η > 0, ∀ y y' : E, dist y y' < η →
    volume (Metric.ball y ε \ Metric.ball y' ε) ≤ δ := by
  set K : ENNReal := ENNReal.ofReal (√Real.pi ^ Fintype.card (Fin 2) /
    Real.Gamma (Fintype.card (Fin 2) / 2 + 1)) with hK
  have hG : ∀ (y : E) (r : ℝ), volume (Metric.ball y r) = ENNReal.ofReal r ^ 2 * K := by
    intro y r
    rw [EuclideanSpace.volume_ball]
    simp [hK]
  have hcont : Continuous fun r : ℝ => ENNReal.ofReal r ^ 2 * K :=
    (ENNReal.continuous_mul_const ENNReal.ofReal_ne_top).comp
      ((ENNReal.continuous_pow 2).comp ENNReal.continuous_ofReal)
  have hfin : ENNReal.ofReal ε ^ 2 * K ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have ht := (ENNReal.tendsto_nhds hfin).1 (hcont.tendsto ε) δ (by exact_mod_cast hδ)
  obtain ⟨η, hη, hH⟩ := Metric.eventually_nhds_iff.1 ht
  refine ⟨η, hη, fun y y' hd => ?_⟩
  have hsub : Metric.ball y' (ε - dist y y') ⊆ Metric.ball y ε :=
    Metric.ball_subset_ball' (by rw [dist_comm]; linarith)
  have hsub' : Metric.ball y' (ε - dist y y') ⊆ Metric.ball y' ε :=
    Metric.ball_subset_ball (by linarith [dist_nonneg (x := y) (y := y')])
  calc volume (Metric.ball y ε \ Metric.ball y' ε)
      ≤ volume (Metric.ball y ε \ Metric.ball y' (ε - dist y y')) :=
        measure_mono (diff_subset_diff_right hsub')
    _ ≤ δ := by
        rw [measure_diff_le_iff_le_add measurableSet_ball.nullMeasurableSet hsub
          measure_ball_lt_top.ne, hG, hG]
        have := (hH (y := ε - dist y y') (by
          rw [Real.dist_eq]
          have : ε - dist y y' - ε = - dist y y' := by ring
          rw [this, abs_neg, abs_of_nonneg dist_nonneg]; exact hd)).1
        exact tsub_le_iff_right.1 this

lemma half (μ : Set E → ENNReal) (hμ : OMA.S_mo_337847.IsBanachMeasure μ)
    (f : ℝ →ₗ[ℚ] ℚ) (hf : ∀ q : ℚ, f (q : ℝ) = 0) (v0 : ℝ) (hv0 : f v0 = 1)
    (x : E) (ε : ℝ) (hε : 0 < ε) :
    μ (Metric.ball x ε ∩ SA f) / μ (Metric.ball x ε) = 2⁻¹ := by
  obtain ⟨h0, hadd, hinv, hvol⟩ := hμ
  have hE : Ext μ := ⟨h0, hadd, hvol⟩
  set v : E := EuclideanSpace.single 0 v0 with hv
  have hvv : f (v 0) = 1 := by simp [hv, hv0]
  have sub : ∀ X Y : Set E, μ (X ∪ Y) ≤ μ X + μ Y := by
    intro X Y
    have : X ∪ Y = X ∪ (Y \ X) := by simp
    rw [this, hadd _ _ disjoint_sdiff_right]
    gcongr
    exact hE.mono diff_subset
  have cmp : ∀ y y' : E, μ (Metric.ball y ε ∩ SA f) ≤
      μ (Metric.ball y' ε ∩ SA f) + volume (Metric.ball y ε \ Metric.ball y' ε) := by
    intro y y'
    rw [← hvol _ (measurableSet_ball.diff measurableSet_ball).nullMeasurableSet]
    refine le_trans (hE.mono ?_) (sub _ _)
    rintro z ⟨hz, hA⟩
    by_cases h : z ∈ Metric.ball y' ε
    · exact Or.inl ⟨h, hA⟩
    · exact Or.inr ⟨hz, h⟩
  have per : ∀ k : E, f (k 0) = 0 →
      μ (Metric.ball (x + k) ε ∩ SA f) = μ (Metric.ball x ε ∩ SA f) := by
    intro k hk
    rw [← hinv (tr k) (Metric.ball x ε ∩ SA f), tr_img]
    congr 2
    ext z
    have := SA_per f k hk (z - k)
    rw [sub_add_cancel] at this
    exact this
  have flip : μ (Metric.ball (x + v) ε ∩ SA f) = μ (Metric.ball x ε ∩ (SA f)ᶜ) := by
    rw [← hinv (tr v) (Metric.ball x ε ∩ (SA f)ᶜ), tr_img]
    congr 2
    ext z
    have := SA_flip f v hvv (z - v)
    rw [sub_add_cancel] at this
    simpa using this
  have hsum : μ (Metric.ball x ε ∩ SA f) + μ (Metric.ball x ε ∩ (SA f)ᶜ) = μ (Metric.ball x ε) := by
    rw [← hadd _ _ (disjoint_compl_right.mono inter_subset_right inter_subset_right),
      inter_union_compl]
  have hc : μ (Metric.ball x ε) = volume (Metric.ball x ε) :=
    hvol _ measurableSet_ball.nullMeasurableSet
  have hc0 : μ (Metric.ball x ε) ≠ 0 := by
    rw [hc]; exact (Metric.measure_ball_pos volume x hε).ne'
  have hct : μ (Metric.ball x ε) ≠ ⊤ := by
    rw [hc]; exact measure_ball_lt_top.ne
  have heq : μ (Metric.ball x ε ∩ SA f) = μ (Metric.ball (x + v) ε ∩ SA f) := by
    have near : ∀ δ : NNReal, 0 < δ → ∃ k : E, f (k 0) = 0 ∧
        volume (Metric.ball (x + k) ε \ Metric.ball (x + v) ε) ≤ δ ∧
        volume (Metric.ball (x + v) ε \ Metric.ball (x + k) ε) ≤ δ := by
      intro δ hδ
      obtain ⟨η, hη, hH⟩ := ball_cont ε δ hδ
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show v0 < v0 + η by linarith)
      have hd : dist (x + EuclideanSpace.single 0 (q : ℝ)) (x + v) < η := by
        rw [dist_add_left, hv, EuclideanSpace.dist_single_same, Real.dist_eq,
          abs_of_pos (by linarith)]
        linarith
      refine ⟨EuclideanSpace.single 0 (q : ℝ), by simp [hf], hH _ _ hd, hH _ _ ?_⟩
      rw [dist_comm]; exact hd
    apply le_antisymm
    · refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
      obtain ⟨k, hk, h1, _⟩ := near δ hδ
      rw [← per k hk]
      exact le_trans (cmp _ _) (by gcongr)
    · refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
      obtain ⟨k, hk, _, h2⟩ := near δ hδ
      rw [← per k hk]
      exact le_trans (cmp _ _) (by gcongr)
  rw [← flip, ← heq] at hsum
  have hH : μ (Metric.ball x ε ∩ SA f) = μ (Metric.ball x ε) / 2 :=
    (ENNReal.eq_div_iff (by norm_num) (by norm_num)).2 (by rw [two_mul]; exact hsum)
  rw [hH, div_eq_mul_inv, div_eq_mul_inv, mul_right_comm, ENNReal.mul_inv_cancel hc0 hct, one_mul]

end OMA.BM

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_337847.main) := by
  intro hmain
  obtain ⟨μ, hμ⟩ := OMA.BM.exists_banach
  obtain ⟨f, hf, v0, hv0⟩ := OMA.BM.exists_f
  have h := hmain μ hμ (OMA.BM.SA f)
  have hd : ∀ (x : EuclideanSpace ℝ (Fin 2)) (d : ENNReal),
      OMA.S_mo_337847.HasDensity μ (OMA.BM.SA f) x d → d = 2⁻¹ := by
    intro x d hd
    refine tendsto_nhds_unique hd ((tendsto_congr' ?_).mpr tendsto_const_nhds)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact OMA.BM.half μ hμ f hf v0 hv0 x ε hε
  have hall : {x | ¬ (OMA.S_mo_337847.HasDensity μ (OMA.BM.SA f) x 0 ∨
      OMA.S_mo_337847.HasDensity μ (OMA.BM.SA f) x 1)} = Set.univ := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
    rintro (h0 | h1)
    · exact (ENNReal.inv_ne_zero.2 (by norm_num)) (hd x 0 h0).symm
    · have h2 : ((2 : ENNReal)⁻¹)⁻¹ = 1⁻¹ := by rw [← hd x 1 h1]
      rw [inv_inv, inv_one] at h2
      norm_num at h2
  rw [hall] at h
  obtain ⟨h0, hadd, hinv, hvol⟩ := hμ
  have := hvol Set.univ MeasureTheory.nullMeasurableSet_univ
  rw [h] at this
  have hpos := Metric.measure_ball_pos MeasureTheory.volume (0 : EuclideanSpace ℝ (Fin 2)) one_pos
  have hle := MeasureTheory.measure_mono (μ := MeasureTheory.volume)
    (Set.subset_univ (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1))
  rw [← this] at hle
  exact absurd hpos (not_lt.2 hle)
