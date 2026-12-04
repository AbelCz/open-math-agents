import OMAStatements.S_mo_207083

open Set

def GoodPart {n : ℕ} (X : Set (Fin 2 → ℝ)) (P : Fin n → Set (Fin 2 → ℝ))
    (Q : Finset (Set (Fin 2 → ℝ))) : Prop :=
  (∀ s ∈ Q, s.Nonempty ∧ Convex ℝ s ∧ ∃ i, s ⊆ P i) ∧
    (Q : Set (Set (Fin 2 → ℝ))).PairwiseDisjoint id ∧
    ⋃₀ (Q : Set (Set (Fin 2 → ℝ))) = X

lemma good_step {n : ℕ} (X : Set (Fin 2 → ℝ)) (P : Fin n → Set (Fin 2 → ℝ))
    (hX : X.Infinite) (Q : Finset (Set (Fin 2 → ℝ))) (hQ : GoodPart X P Q) :
    ∃ Q', GoodPart X P Q' ∧ Q'.card = Q.card + 1 := by
  classical
  obtain ⟨hmem, hdisj, hun⟩ := hQ
  have hinf : ∃ C ∈ Q, C.Infinite := by
    by_contra hcon
    push_neg at hcon
    apply hX
    rw [← hun]
    exact Set.Finite.sUnion Q.finite_toSet fun s hs => hcon s hs
  obtain ⟨C, hCQ, hCinf⟩ := hinf
  have hpts : ∃ a ∈ C, ∃ b ∈ C, ∃ c : Fin 2, a c < b c := by
    obtain ⟨a, ha, b, hb, hab⟩ := hCinf.nontrivial
    have : ∃ c, a c ≠ b c := by
      by_contra h2; push_neg at h2; exact hab (funext h2)
    obtain ⟨c, hc⟩ := this
    rcases lt_or_gt_of_ne hc with h | h
    · exact ⟨a, ha, b, hb, c, h⟩
    · exact ⟨b, hb, a, ha, c, h⟩
  obtain ⟨a, ha, b, hb, c, hlt⟩ := hpts
  set t : ℝ := (a c + b c) / 2 with ht
  set C1 : Set (Fin 2 → ℝ) := C ∩ {x | x c < t} with hC1
  set C2 : Set (Fin 2 → ℝ) := C ∩ {x | t ≤ x c} with hC2
  have haC1 : a ∈ C1 := ⟨ha, by show a c < t; rw [ht]; linarith⟩
  have hbC2 : b ∈ C2 := ⟨hb, by show t ≤ b c; rw [ht]; linarith⟩
  have hlin : IsLinearMap ℝ (fun x : Fin 2 → ℝ => x c) := (LinearMap.proj c).isLinear
  have hC := hmem C hCQ
  have hconv1 : Convex ℝ C1 := hC.2.1.inter (convex_halfSpace_lt hlin t)
  have hconv2 : Convex ℝ C2 := hC.2.1.inter (convex_halfSpace_ge hlin t)
  have hsub1 : C1 ⊆ C := Set.inter_subset_left
  have hsub2 : C2 ⊆ C := Set.inter_subset_left
  have hd12 : Disjoint C1 C2 := by
    rw [Set.disjoint_left]
    rintro x ⟨-, h1⟩ ⟨-, h2⟩
    have h1' : x c < t := h1
    have h2' : t ≤ x c := h2
    exact absurd h1' (not_lt.mpr h2')
  have hdC : ∀ s ∈ Q, s ≠ C → Disjoint C s := fun s hs hne =>
    hdisj (Finset.mem_coe.mpr hCQ) (Finset.mem_coe.mpr hs) (Ne.symm hne)
  have hne12 : C1 ≠ C2 := by
    intro h
    exact Set.disjoint_left.mp hd12 haC1 (h ▸ haC1)
  have hC1not : C1 ∉ Q.erase C := by
    intro h
    obtain ⟨hne, hin⟩ := Finset.mem_erase.mp h
    exact Set.disjoint_left.mp (hdC C1 hin hne) (hsub1 haC1) haC1
  have hC2not : C2 ∉ Q.erase C := by
    intro h
    obtain ⟨hne, hin⟩ := Finset.mem_erase.mp h
    exact Set.disjoint_left.mp (hdC C2 hin hne) (hsub2 hbC2) hbC2
  refine ⟨insert C1 (insert C2 (Q.erase C)), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro s hs
    simp only [Finset.mem_insert, Finset.mem_erase] at hs
    rcases hs with rfl | rfl | ⟨-, hs⟩
    · exact ⟨⟨a, haC1⟩, hconv1, hC.2.2.imp fun i hi => hsub1.trans hi⟩
    · exact ⟨⟨b, hbC2⟩, hconv2, hC.2.2.imp fun i hi => hsub2.trans hi⟩
    · exact hmem s hs
  · intro s hs s' hs' hne
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_erase] at hs hs'
    show Disjoint s s'
    rcases hs with rfl | rfl | ⟨hsne, hs⟩ <;> rcases hs' with rfl | rfl | ⟨hsne', hs'⟩
    · exact absurd rfl hne
    · exact hd12
    · exact (hdC s' hs' hsne').mono_left hsub1
    · exact hd12.symm
    · exact absurd rfl hne
    · exact (hdC s' hs' hsne').mono_left hsub2
    · exact ((hdC s hs hsne).mono_left hsub1).symm
    · exact ((hdC s hs hsne).mono_left hsub2).symm
    · exact hdisj (Finset.mem_coe.mpr hs) (Finset.mem_coe.mpr hs') hne
  · ext x
    rw [← hun]
    simp only [Set.mem_sUnion, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe,
      Finset.mem_erase]
    constructor
    · rintro ⟨s, hs, hx⟩
      rcases hs with rfl | rfl | ⟨-, hs⟩
      · exact ⟨C, hCQ, hsub1 hx⟩
      · exact ⟨C, hCQ, hsub2 hx⟩
      · exact ⟨s, hs, hx⟩
    · rintro ⟨s, hs, hx⟩
      by_cases hsC : s = C
      · subst hsC
        by_cases hxt : x c < t
        · exact ⟨C1, Or.inl rfl, ⟨hx, hxt⟩⟩
        · exact ⟨C2, Or.inr (Or.inl rfl), ⟨hx, not_lt.mp hxt⟩⟩
      · exact ⟨s, Or.inr (Or.inr ⟨hsC, hs⟩), hx⟩
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hC2not,
      Finset.card_erase_of_mem hCQ]
    · have : 0 < Q.card := Finset.card_pos.mpr ⟨C, hCQ⟩
      omega
    · simp only [Finset.mem_insert, not_or]
      exact ⟨hne12, hC1not⟩

lemma good_iter {n : ℕ} (X : Set (Fin 2 → ℝ)) (P : Fin n → Set (Fin 2 → ℝ))
    (hX : X.Infinite) : ∀ (c : ℕ) (Q : Finset (Set (Fin 2 → ℝ))), GoodPart X P Q →
      ∃ Q', GoodPart X P Q' ∧ Q'.card = Q.card + c := by
  intro c
  induction c with
  | zero => intro Q hQ; exact ⟨Q, hQ, rfl⟩
  | succ c ih =>
    intro Q hQ
    obtain ⟨Q1, hQ1, h1⟩ := good_step X P hX Q hQ
    obtain ⟨Q2, hQ2, h2⟩ := ih Q1 hQ1
    exact ⟨Q2, hQ2, by omega⟩

theorem OMA.solution : type_of% @OMA.S_mo_207083.main := by
  intro n X Y P hXinf hXc hYc hXY hP hPd hPu
  classical
  let Q0 : Finset (Set (Fin 2 → ℝ)) :=
    (Finset.univ.image fun i => X ∩ P i).filter Set.Nonempty
  have hQ0 : GoodPart X P Q0 := by
    refine ⟨?_, ?_, ?_⟩
    · intro s hs
      simp only [Q0, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hs
      obtain ⟨⟨i, rfl⟩, hne⟩ := hs
      exact ⟨hne, hXc.inter (hP i).2, i, Set.inter_subset_right⟩
    · intro s hs s' hs' hne
      simp only [Q0, Finset.coe_filter, Finset.mem_image, Finset.mem_univ, true_and,
        Set.mem_setOf_eq] at hs hs'
      obtain ⟨⟨i, rfl⟩, -⟩ := hs
      obtain ⟨⟨j, rfl⟩, -⟩ := hs'
      have hij : i ≠ j := fun h => hne (by rw [h])
      exact (hPd hij).mono Set.inter_subset_right Set.inter_subset_right
    · ext x
      simp only [Q0, Set.mem_sUnion, Finset.coe_filter, Finset.mem_image, Finset.mem_univ,
        true_and, Set.mem_setOf_eq]
      constructor
      · rintro ⟨s, ⟨⟨i, rfl⟩, -⟩, hx⟩
        exact hx.1
      · intro hx
        have : x ∈ ⋃ i, P i := by rw [hPu]; exact hXY hx
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp this
        exact ⟨X ∩ P i, ⟨⟨i, rfl⟩, ⟨x, hx, hi⟩⟩, hx, hi⟩
  have hcard : Q0.card ≤ n := by
    calc Q0.card ≤ (Finset.univ.image fun i => X ∩ P i).card := Finset.card_filter_le _ _
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
      _ = n := by simp
  obtain ⟨Q, hQ, hc⟩ := good_iter X P hXinf (n - Q0.card) Q0 hQ0
  exact ⟨Q, by omega, hQ.1, hQ.2.1, hQ.2.2⟩
