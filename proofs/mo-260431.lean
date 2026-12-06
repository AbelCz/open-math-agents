import OMAStatements.S_mo_260431
import Mathlib

open OMA.S_mo_260431 in
theorem OMA.solution : type_of% @OMA.S_mo_260431.main := by
  refine ⟨⟨{0, 1/2, 1}, ?_, ?_, ?_⟩, ?_⟩
  · rw [Finset.card_eq_three]
    exact ⟨0, 1/2, 1, by norm_num, by norm_num, by norm_num, rfl⟩
  · intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> constructor <;> norm_num
  · intro Q hQ
    have e : ∀ x ∈ Q, x = 0 ∨ x = 1/2 ∨ x = 1 := by
      intro x hx
      have := hQ hx
      simpa using this
    have h12 : (1/2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := by constructor <;> norm_num
    have close : ∀ s : Set ℝ, (∀ x, x ∈ s → x = 0 ∨ x = 1/2 ∨ x = 1 → x ∈ Q) →
        (∀ x, x ∈ Q → x ∈ s) → s ∩ ↑({0, 1/2, 1} : Finset ℝ) = Q := by
      intro s h1 h2
      ext x
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨hs, hx⟩; exact h1 x hs hx
      · intro hx; exact ⟨h2 x hx, e x hx⟩
    have ic : ∀ a b : ℝ, 0 ≤ a → b ≤ 1 → Set.Icc a b ⊆ Set.Icc 0 1 := by
      intro a b ha hb x hx; exact ⟨ha.trans hx.1, hx.2.trans hb⟩
    by_cases h0 : (0:ℝ) ∈ Q <;> by_cases h1 : (1/2 : ℝ) ∈ Q <;> by_cases h2 : (1:ℝ) ∈ Q
    · refine ⟨Set.Icc 0 1, ⟨subset_rfl, Or.inl Set.ordConnected_Icc⟩, close _ ?_ ?_⟩
      · intro x _ hx; rcases hx with rfl | rfl | rfl <;> assumption
      · intro x hx; rcases e x hx with rfl | rfl | rfl <;> constructor <;> norm_num
    · refine ⟨Set.Icc 0 (1/2), ⟨ic _ _ le_rfl (by norm_num), Or.inl Set.ordConnected_Icc⟩, close _ ?_ ?_⟩
      · intro x hs hx; rcases hx with rfl | rfl | rfl <;> first | assumption | (exfalso; norm_num at hs)
      · intro x hx; rcases e x hx with rfl | rfl | rfl
        · constructor <;> norm_num
        · constructor <;> norm_num
        · exact absurd hx h2
    · refine ⟨Set.Icc 0 1 \ {1/2}, ⟨Set.diff_subset, Or.inr ?_⟩, close _ ?_ ?_⟩
      · have : Set.Icc (0:ℝ) 1 \ (Set.Icc 0 1 \ {1/2}) = {1/2} := by
          ext x; simp only [Set.mem_diff, Set.mem_singleton_iff]; constructor
          · rintro ⟨h, h'⟩; by_contra hne; exact h' ⟨h, hne⟩
          · rintro rfl; exact ⟨h12, fun h => h.2 rfl⟩
        rw [this]; exact Set.ordConnected_singleton
      · intro x hs hx; rcases hx with rfl | rfl | rfl <;> first | assumption | (exfalso; exact hs.2 rfl)
      · intro x hx; rcases e x hx with rfl | rfl | rfl
        · exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
        · exact absurd hx h1
        · exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
    · refine ⟨{0}, ⟨?_, Or.inl Set.ordConnected_singleton⟩, close _ ?_ ?_⟩
      · intro x hx; rw [Set.mem_singleton_iff] at hx; subst hx; constructor <;> norm_num
      · intro x hs hx; rw [Set.mem_singleton_iff] at hs; subst hs; assumption
      · intro x hx; rcases e x hx with rfl | rfl | rfl
        · rfl
        · exact absurd hx h1
        · exact absurd hx h2
    · refine ⟨Set.Icc (1/2) 1, ⟨ic _ _ (by norm_num) le_rfl, Or.inl Set.ordConnected_Icc⟩, close _ ?_ ?_⟩
      · intro x hs hx; rcases hx with rfl | rfl | rfl <;> first | assumption | (exfalso; norm_num at hs)
      · intro x hx; rcases e x hx with rfl | rfl | rfl
        · exact absurd hx h0
        · constructor <;> norm_num
        · constructor <;> norm_num
    · refine ⟨{1/2}, ⟨?_, Or.inl Set.ordConnected_singleton⟩, close _ ?_ ?_⟩
      · intro x hx; rw [Set.mem_singleton_iff] at hx; subst hx; exact h12
      · intro x hs hx; rw [Set.mem_singleton_iff] at hs; subst hs; assumption
      · intro x hx; rcases e x hx with rfl | rfl | rfl
        · exact absurd hx h0
        · rfl
        · exact absurd hx h2
    · refine ⟨{1}, ⟨?_, Or.inl Set.ordConnected_singleton⟩, close _ ?_ ?_⟩
      · intro x hx; rw [Set.mem_singleton_iff] at hx; subst hx; constructor <;> norm_num
      · intro x hs hx; rw [Set.mem_singleton_iff] at hs; subst hs; assumption
      · intro x hx; rcases e x hx with rfl | rfl | rfl
        · exact absurd hx h0
        · exact absurd hx h1
        · rfl
    · refine ⟨∅, ⟨Set.empty_subset _, Or.inl Set.ordConnected_empty⟩, close _ ?_ ?_⟩
      · intro x hs; exact absurd hs (Set.notMem_empty x)
      · intro x hx; rcases e x hx with rfl | rfl | rfl
        · exact absurd hx h0
        · exact absurd hx h1
        · exact absurd hx h2
  · intro P hP hsub hsh
    have m : ∀ i : Fin P.card, P.orderEmbOfFin rfl i ∈ P := fun i => Finset.orderEmbOfFin_mem P rfl i
    have mono : ∀ i j : Fin P.card, i < j → P.orderEmbOfFin rfl i < P.orderEmbOfFin rfl j :=
      fun i j h => (P.orderEmbOfFin rfl).strictMono h
    let a := P.orderEmbOfFin rfl ⟨0, by omega⟩
    let b := P.orderEmbOfFin rfl ⟨1, by omega⟩
    let c := P.orderEmbOfFin rfl ⟨2, by omega⟩
    let d := P.orderEmbOfFin rfl ⟨3, by omega⟩
    have hab : a < b := mono _ _ (by simp [Fin.lt_def])
    have hbc : b < c := mono _ _ (by simp [Fin.lt_def])
    have hcd : c < d := mono _ _ (by simp [Fin.lt_def])
    have haP : a ∈ P := m _
    have hbP : b ∈ P := m _
    have hcP : c ∈ P := m _
    have hdP : d ∈ P := m _
    obtain ⟨s, ⟨hsI, hsO⟩, hsP⟩ := hsh {a, c} (by
      intro x hx
      rcases hx with rfl | rfl
      · exact haP
      · exact hcP)
    have mem : ∀ x, x ∈ s → x ∈ P → x = a ∨ x = c := by
      intro x hxs hxP
      have : x ∈ s ∩ (P : Set ℝ) := ⟨hxs, hxP⟩
      rw [hsP] at this
      simpa using this
    have back : ∀ x, (x = a ∨ x = c) → x ∈ s := by
      intro x hx
      have : x ∈ ({a, c} : Set ℝ) := by simpa using hx
      rw [← hsP] at this
      exact this.1
    have has : a ∈ s := back a (Or.inl rfl)
    have hcs : c ∈ s := back c (Or.inr rfl)
    have hbs : b ∉ s := by
      intro h
      rcases mem b h hbP with h' | h' <;> linarith
    have hds : d ∉ s := by
      intro h
      rcases mem d h hdP with h' | h' <;> linarith
    rcases hsO with hO | hO
    · exact hbs (hO.out has hcs ⟨hab.le, hbc.le⟩)
    · have hbC : b ∈ Set.Icc (0:ℝ) 1 \ s := ⟨hsub hbP, hbs⟩
      have hdC : d ∈ Set.Icc (0:ℝ) 1 \ s := ⟨hsub hdP, hds⟩
      exact (hO.out hbC hdC ⟨hbc.le, hcd.le⟩).2 hcs
