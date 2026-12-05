import OMAStatements.S_mo_207083
import Mathlib

open Set

namespace Son207083

lemma split_lemma (i : Fin 2) : ∀ m : ℕ, ∀ C : Set (Fin 2 → ℝ), Convex ℝ C → ∀ a ∈ C, ∀ b ∈ C,
    a i < b i → ∃ F : Finset (Set (Fin 2 → ℝ)), F.card = m + 1 ∧
      (∀ s ∈ F, s.Nonempty ∧ Convex ℝ s) ∧ (F : Set (Set (Fin 2 → ℝ))).PairwiseDisjoint id ∧
      ⋃₀ (F : Set (Set (Fin 2 → ℝ))) = C := by
  intro m
  induction m with
  | zero =>
    intro C hC a ha b hb hab
    refine ⟨{C}, by simp, ?_, ?_, ?_⟩
    · intro s hs
      rw [Finset.mem_singleton] at hs
      subst hs
      exact ⟨⟨a, ha⟩, hC⟩
    · simp
    · simp
  | succ m ih =>
    intro C hC a ha b hb hab
    set t : ℝ := (a i + b i) / 2 with ht
    have hc : ((1/2 : ℝ) • a + (1/2 : ℝ) • b) ∈ C :=
      hC ha hb (by norm_num) (by norm_num) (by norm_num)
    have hci : ((1/2 : ℝ) • a + (1/2 : ℝ) • b) i = t := by
      simp [ht]; ring
    have hconv1 : Convex ℝ {x : Fin 2 → ℝ | x i < t} :=
      (convex_Iio t).linear_preimage (LinearMap.proj i : (Fin 2 → ℝ) →ₗ[ℝ] ℝ)
    have hconv2 : Convex ℝ {x : Fin 2 → ℝ | t ≤ x i} :=
      (convex_Ici t).linear_preimage (LinearMap.proj i : (Fin 2 → ℝ) →ₗ[ℝ] ℝ)
    have hC2 : Convex ℝ (C ∩ {x : Fin 2 → ℝ | t ≤ x i}) := hC.inter hconv2
    obtain ⟨F2, hcard, hne, hdis, hun⟩ := ih (C ∩ {x : Fin 2 → ℝ | t ≤ x i}) hC2
      ((1/2 : ℝ) • a + (1/2 : ℝ) • b) ⟨hc, by rw [mem_setOf_eq, hci]⟩ b ⟨hb, by
        show t ≤ b i; rw [ht]; linarith⟩ (by rw [hci, ht]; linarith)
    have hat : a i < t := by rw [ht]; linarith
    have hsub : ∀ s ∈ F2, s ⊆ C ∩ {x : Fin 2 → ℝ | t ≤ x i} := by
      intro s hs
      rw [← hun]
      exact subset_sUnion_of_mem (by exact_mod_cast hs)
    have hnot : (C ∩ {x : Fin 2 → ℝ | x i < t}) ∉ F2 := by
      intro h
      have := hsub _ h ⟨ha, hat⟩
      have h2 : t ≤ a i := this.2
      linarith
    refine ⟨insert (C ∩ {x : Fin 2 → ℝ | x i < t}) F2, ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hnot, hcard]
    · intro s hs
      rw [Finset.mem_insert] at hs
      rcases hs with rfl | hs
      · exact ⟨⟨a, ha, hat⟩, hC.inter hconv1⟩
      · exact hne s hs
    · rw [Finset.coe_insert]
      refine hdis.insert ?_
      intro s hs _
      refine Set.disjoint_left.2 ?_
      intro x hx1 hx2
      have := hsub s hs hx2
      have h3 : x i < t := hx1.2
      have h4 : t ≤ x i := this.2
      linarith
    · rw [Finset.coe_insert, sUnion_insert, hun]
      ext x
      constructor
      · rintro (h | h)
        · exact h.1
        · exact h.1
      · intro hx
        rcases lt_or_ge (x i) t with h | h
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, h⟩

end Son207083

theorem OMA.solution : type_of% @OMA.S_mo_207083.main := by
  classical
  intro n X Y P hXinf hXc hYc hXY hP hdisj hU
  have hYX : ∀ x ∈ X, ∃ i, x ∈ P i := fun x hx => by
    have := hXY hx
    rw [← hU] at this
    simpa using this
  obtain ⟨i0, hi0⟩ : ∃ i0, (X ∩ P i0).Infinite := by
    by_contra h
    push Not at h
    apply hXinf
    have hf : (⋃ i, X ∩ P i).Finite := Set.finite_iUnion fun i => h i
    refine hf.subset ?_
    intro x hx
    obtain ⟨i, hi⟩ := hYX x hx
    exact mem_iUnion.2 ⟨i, hx, hi⟩
  set C := X ∩ P i0 with hCdef
  have hCc : Convex ℝ C := hXc.inter (hP i0).2
  obtain ⟨a, ha, b, hb, hab⟩ := hi0.nontrivial
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := by
    by_contra h
    push Not at h
    exact hab (funext h)
  have hex : ∃ a' ∈ C, ∃ b' ∈ C, a' i < b' i := by
    rcases lt_or_gt_of_ne hi with h | h
    · exact ⟨a, ha, b, hb, h⟩
    · exact ⟨b, hb, a, ha, h⟩
  obtain ⟨a', ha', b', hb', hlt⟩ := hex
  set I : Finset (Fin n) := Finset.univ.filter (fun j => (X ∩ P j).Nonempty) with hI
  set E : Finset (Fin n) := Finset.univ.filter (fun j => ¬ (X ∩ P j).Nonempty) with hE
  have hIE : I.card + E.card = n := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun j => (X ∩ P j).Nonempty)
    simpa using this
  have hi0I : i0 ∈ I := by
    simp only [hI, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨a, ha⟩
  obtain ⟨F, hFcard, hFne, hFdis, hFun⟩ := Son207083.split_lemma i E.card C hCc a' ha' b' hb' hlt
  have hFsub : ∀ s ∈ F, s ⊆ C := by
    intro s hs
    rw [← hFun]
    exact subset_sUnion_of_mem (by exact_mod_cast hs)
  have hmix : ∀ j ∈ I.erase i0, ∀ s ∈ F, Disjoint (X ∩ P j) s := by
    intro j hj s hs
    have hne : j ≠ i0 := (Finset.mem_erase.1 hj).1
    refine Set.disjoint_of_subset inter_subset_right ?_ (hdisj hne)
    exact (hFsub s hs).trans inter_subset_right
  refine ⟨(I.erase i0).image (fun j => X ∩ P j) ∪ F, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint, Finset.card_image_of_injOn, Finset.card_erase_of_mem hi0I,
      hFcard]
    · have : 1 ≤ I.card := Finset.card_pos.2 ⟨i0, hi0I⟩
      omega
    · intro j hj j' hj' heq
      by_contra hne
      have hjI : j ∈ I := (Finset.mem_erase.1 hj).2
      have hne' := (Finset.mem_filter.1 hjI).2
      obtain ⟨x, hx⟩ := hne'
      have hx' : x ∈ X ∩ P j' := by
        have : X ∩ P j = X ∩ P j' := heq
        rw [← this]; exact hx
      exact (hdisj hne).le_bot ⟨hx.2, hx'.2⟩
    · rw [Finset.disjoint_left]
      intro s hs hsF
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hs
      obtain ⟨x, hx⟩ := (hFne _ hsF).1
      exact Set.disjoint_left.1 (hmix j hj _ hsF) hx hx
  · intro s hs
    rcases Finset.mem_union.1 hs with hs | hs
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hs
      have hjI : j ∈ I := (Finset.mem_erase.1 hj).2
      exact ⟨(Finset.mem_filter.1 hjI).2, hXc.inter (hP j).2, j, inter_subset_right⟩
    · exact ⟨(hFne s hs).1, (hFne s hs).2, i0, (hFsub s hs).trans inter_subset_right⟩
  · intro s hs t ht hst
    rw [Finset.mem_coe, Finset.mem_union] at hs ht
    rcases hs with hs | hs <;> rcases ht with ht | ht
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hs
      obtain ⟨j', hj', rfl⟩ := Finset.mem_image.1 ht
      have hne : j ≠ j' := fun h => hst (by rw [h])
      exact Set.disjoint_of_subset inter_subset_right inter_subset_right (hdisj hne)
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hs
      exact hmix j hj t ht
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 ht
      exact (hmix j hj s hs).symm
    · exact hFdis hs ht hst
  · rw [Finset.coe_union, sUnion_union, hFun]
    ext x
    constructor
    · rintro (h | h)
      · obtain ⟨s, hs, hxs⟩ := h
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (by exact_mod_cast hs)
        exact hxs.1
      · exact h.1
    · intro hx
      obtain ⟨j, hj⟩ := hYX x hx
      by_cases hji : j = i0
      · subst hji; exact Or.inr ⟨hx, hj⟩
      · left
        refine ⟨X ∩ P j, ?_, hx, hj⟩
        have hjI : j ∈ I := by
          simp only [hI, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨x, hx, hj⟩
        exact_mod_cast Finset.mem_image.2 ⟨j, Finset.mem_erase.2 ⟨hji, hjI⟩, rfl⟩
