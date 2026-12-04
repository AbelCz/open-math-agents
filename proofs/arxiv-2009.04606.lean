import OMAStatements.S_arxiv_2009_04606

namespace OMA.Fab

open OMA.S_arxiv_2009_04606
open scoped ENat SimpleGraph

lemma turan_colorable (n k : ℕ) (hk : 0 < k) : (SimpleGraph.turanGraph n k).Colorable k := by
  refine ⟨SimpleGraph.Coloring.mk (fun v => (⟨v.val % k, Nat.mod_lt _ hk⟩ : Fin k)) ?_⟩
  intro v w h
  rw [SimpleGraph.turanGraph_adj] at h
  intro e
  apply h
  have := congrArg Fin.val e
  simpa using this

lemma embed_turan {m k : ℕ} (hk : 0 < k) (H : SimpleGraph (Fin m)) (hc : H.Colorable k) :
    H ⊑ SimpleGraph.turanGraph (m * k) k := by
  obtain ⟨c⟩ := hc
  have hlt : ∀ v : Fin m, v.val * k + (c v).val < m * k := by
    intro v
    have h1 := v.2
    have h2 := (c v).2
    calc v.val * k + (c v).val < v.val * k + k := by omega
      _ = (v.val + 1) * k := by ring
      _ ≤ m * k := Nat.mul_le_mul_right k h1
  have hmod : ∀ v : Fin m, (v.val * k + (c v).val) % k = (c v).val := by
    intro v
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (c v).2]
  have hdiv : ∀ v : Fin m, (v.val * k + (c v).val) / k = v.val := by
    intro v
    rw [Nat.mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt (c v).2, Nat.add_zero]
  refine ⟨⟨⟨fun v => ⟨v.val * k + (c v).val, hlt v⟩, ?_⟩, ?_⟩⟩
  · intro v w hvw
    rw [SimpleGraph.turanGraph_adj]
    show (v.val * k + (c v).val) % k ≠ (w.val * k + (c w).val) % k
    rw [hmod, hmod]
    intro e
    exact c.valid hvw (Fin.ext e)
  · intro v w e
    have e' : v.val * k + (c v).val = w.val * k + (c w).val := congrArg Fin.val e
    have := congrArg (fun x => x / k) e'
    simp only [hdiv] at this
    exact Fin.ext this

lemma adm_iff (F : Set FiniteGraph) (k : ℕ) (hk : 0 < k) :
    admissible F k ↔ (k : ℕ∞) < sInf ((fun G : FiniteGraph => G.2.chromaticNumber) '' F) := by
  constructor
  · intro h
    by_contra hlt
    have hex : ∃ H ∈ F, H.2.chromaticNumber ≤ (k : ℕ∞) := by
      by_contra hne
      push_neg at hne
      apply hlt
      have : ((k + 1 : ℕ) : ℕ∞) ≤ sInf ((fun G : FiniteGraph => G.2.chromaticNumber) '' F) := by
        apply le_sInf
        rintro _ ⟨H, hH, rfl⟩
        have := hne H hH
        exact Order.add_one_le_of_lt this
      refine lt_of_lt_of_le ?_ this
      exact_mod_cast Nat.lt_succ_self k
    obtain ⟨H, hH, hle⟩ := hex
    obtain ⟨G, hG, hno⟩ := h (H.1 * k)
    exact hno H hH ((embed_turan hk H.2 (SimpleGraph.chromaticNumber_le_iff_colorable.1 hle)).trans hG)
  · intro h n
    refine ⟨SimpleGraph.turanGraph n k, SimpleGraph.IsContained.rfl, ?_⟩
    intro H hH hcont
    obtain ⟨f⟩ := hcont
    have hc : H.2.Colorable k := (turan_colorable n k hk).of_hom f.toHom
    have h1 : H.2.chromaticNumber ≤ (k : ℕ∞) := hc.chromaticNumber_le
    have h2 : sInf ((fun G : FiniteGraph => G.2.chromaticNumber) '' F) ≤ H.2.chromaticNumber :=
      sInf_le ⟨H, hH, rfl⟩
    exact absurd (lt_of_lt_of_le h h2) (not_lt.2 h1)

end OMA.Fab

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_04606.main := by
  intro F
  unfold OMA.S_arxiv_2009_04606.abstractChromatic
  have key := OMA.Fab.adm_iff F
  generalize sInf ((fun G : OMA.S_arxiv_2009_04606.FiniteGraph => G.2.chromaticNumber) '' F) = c at key ⊢
  induction c using ENat.recTopCoe with
  | top =>
    have : sSup {r : ℕ∞ | r = 0 ∨ ∃ k : ℕ, 0 < k ∧ r = k ∧ OMA.S_arxiv_2009_04606.admissible F k} = ⊤ := by
      rw [ENat.eq_top_iff_forall_ge]
      intro m
      refine le_trans ?_ (le_sSup (a := ((m + 1 : ℕ) : ℕ∞)) ?_)
      · exact_mod_cast Nat.le_succ m
      · exact Or.inr ⟨m + 1, Nat.succ_pos m, rfl, (key (m + 1) (Nat.succ_pos m)).2 (ENat.natCast_lt_top _)⟩
    rw [this]; simp
  | coe m =>
    have hS : sSup {r : ℕ∞ | r = 0 ∨ ∃ k : ℕ, 0 < k ∧ r = k ∧ OMA.S_arxiv_2009_04606.admissible F k} =
        ((m - 1 : ℕ) : ℕ∞) := by
      apply le_antisymm
      · apply sSup_le
        rintro r (rfl | ⟨k, hk, rfl, hadm⟩)
        · exact bot_le
        · have := (key k hk).1 hadm
          have : k < m := by exact_mod_cast this
          exact_mod_cast (by omega : k ≤ m - 1)
      · apply le_sSup
        rcases Nat.lt_or_ge (m - 1) 1 with h | h
        · left
          have : m - 1 = 0 := by omega
          rw [this]; rfl
        · right
          refine ⟨m - 1, h, rfl, (key (m - 1) h).2 ?_⟩
          exact_mod_cast (by omega : m - 1 < m)
    rw [hS]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have e1 : ((m - 1 : ℕ) : ℕ∞) + 1 = (m : ℕ∞) := by
        exact_mod_cast (by omega : m - 1 + 1 = m)
      rw [e1]
      have : (1 : ℕ∞) ≤ (m : ℕ∞) := by exact_mod_cast hm
      exact (max_eq_left this).symm
