import OMAStatements.S_arxiv_2408_09654

namespace Fab4V
open OMA.S_arxiv_2408_09654 Matroid

noncomputable def M : Matroid (Fin 2) := (freeOn (Set.univ : Set Unit)).comap (fun _ => ())

theorem M_ground : M.E = Set.univ := by
  simp [M]

theorem M_indep (I : Set (Fin 2)) : M.Indep I ↔ I.Subsingleton := by
  simp only [M, comap_indep_iff, freeOn_indep_iff, Set.subset_univ, true_and]
  constructor
  · intro h a ha b hb
    exact h ha hb rfl
  · intro h a ha b hb _
    exact h ha hb

theorem M_eRk (S : Set (Fin 2)) (hS : S.Nonempty) : M.eRk S = 1 := by
  obtain ⟨a, ha⟩ := hS
  apply le_antisymm
  · rw [eRk_le_iff]
    intro I _ hI
    exact Set.encard_le_one_iff_subsingleton.mpr ((M_indep I).mp hI)
  · have h1 : M.Indep {a} := (M_indep _).mpr Set.subsingleton_singleton
    have h2 := h1.eRk_eq_encard
    rw [Set.encard_singleton] at h2
    rw [← h2]
    exact M.eRk_mono (Set.singleton_subset_iff.mpr ha)

theorem M_loopless : M.Loopless := by
  rw [loopless_iff_forall_isNonloop]
  intro e _
  rw [← indep_singleton]
  exact (M_indep _).mpr Set.subsingleton_singleton

theorem M_closure (a b : Fin 2) : b ∈ M.closure {a} := by
  have h1 : M.Indep {a} := (M_indep _).mpr Set.subsingleton_singleton
  rw [h1.mem_closure_iff]
  by_cases hab : b = a
  · right; simp [hab]
  · left
    rw [dep_iff]
    refine ⟨?_, by simp [M_ground]⟩
    rw [M_indep]
    intro hs
    exact hab (hs (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl))

theorem M_flat (F : Set (Fin 2)) : M.IsFlat F ↔ F = ∅ ∨ F = Set.univ := by
  constructor
  · intro hF
    rcases F.eq_empty_or_nonempty with h | ⟨a, ha⟩
    · exact Or.inl h
    · right
      rw [Set.eq_univ_iff_forall]
      intro b
      have := M.closure_subset_closure (Set.singleton_subset_iff.mpr ha) (M_closure a b)
      rwa [hF.closure] at this
  · rintro (h | h)
    · rw [h, isFlat_iff_closure_eq, closure_empty]
      have := M_loopless
      exact M.loops_eq_empty
    · rw [h, ← M_ground]
      exact M.ground_isFlat

theorem M_no_coloop : ¬ ∃ e, M.IsColoop e := by
  rintro ⟨e, he⟩
  rw [isColoop_iff_forall_mem_isBase] at he
  have hb : ∀ a : Fin 2, M.IsBase {a} := by
    intro a
    rw [isBase_iff_maximal_indep]
    refine ⟨(M_indep _).mpr Set.subsingleton_singleton, ?_⟩
    intro I hI hsub x hx
    have := ((M_indep I).mp hI) hx (hsub rfl)
    simp [this]
  have h0 := he (hb 0)
  have h1 := he (hb 1)
  simp at h0 h1
  omega

theorem M_rank : rank M = 1 := by
  unfold rank
  rw [← eRk_ground, M_ground, M_eRk _ Set.univ_nonempty]
  rfl

theorem M_groundF : ground M = Finset.univ := by
  unfold ground
  ext x
  simp [M_ground]

theorem M_flats : flats M = {∅, Finset.univ} := by
  classical
  ext F
  unfold flats
  rw [Finset.mem_filter, M_groundF, M_flat]
  simp

theorem M_char : characteristic M = Polynomial.X - 1 := by
  unfold characteristic
  rw [M_groundF, M_rank]
  have hp : (Finset.univ : Finset (Fin 2)).powerset = {∅, {0}, {1}, {0, 1}} := by decide
  rw [hp]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  have e0 : M.eRk ((∅ : Finset (Fin 2)) : Set (Fin 2)) = 0 := by simp
  have e1 : M.eRk (({0} : Finset (Fin 2)) : Set (Fin 2)) = 1 := M_eRk _ (by simp)
  have e2 : M.eRk (({1} : Finset (Fin 2)) : Set (Fin 2)) = 1 := M_eRk _ (by simp)
  have e3 : M.eRk (({0, 1} : Finset (Fin 2)) : Set (Fin 2)) = 1 := M_eRk _ (by simp)
  rw [e0, e1, e2, e3]
  simp
  rw [Polynomial.monomial_one_one_eq_X]
  ring

theorem char_empty : characteristic (M ↾ (∅ : Set (Fin 2))) = 1 := by
  unfold characteristic
  have hg : ground (M ↾ (∅ : Set (Fin 2))) = ∅ := by
    unfold ground
    ext x
    simp
  rw [hg]
  simp
  have hr : rank (emptyOn (Fin 2)) = 0 := by simp [rank]
  rw [hr]
  simp

theorem rank_contract : rank (M ／ (Set.univ : Set (Fin 2))) = 0 := by
  unfold rank
  have h := (M ／ (Set.univ : Set (Fin 2))).eRank_le_encard_ground
  simp at h
  simp [h]

theorem KL_contract : kazhdanLusztig (M ／ (Set.univ : Set (Fin 2))) = 1 := by
  unfold kazhdanLusztig
  rw [rank_contract]
  rfl

theorem KL_M : kazhdanLusztig M = 1 := by
  unfold kazhdanLusztig
  rw [M_rank]
  rw [kazhdanLusztigAux]
  simp only [M_rank]
  have hf : (flats M).filter Finset.Nonempty = {Finset.univ} := by
    rw [M_flats]
    ext F
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h | h, hn⟩
      · exact absurd h hn.ne_empty
      · exact h
    · rintro rfl
      exact ⟨Or.inr rfl, Finset.univ_nonempty⟩
  have hres : M ↾ ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)) = M := by
    rw [Finset.coe_univ, ← M_ground]
    exact M.restrict_ground_eq_self
  have h0 : ∀ N : Matroid (Fin 2), kazhdanLusztigAux 0 N = 1 := fun N => by
    rw [kazhdanLusztigAux]
  rw [hf, Finset.sum_singleton, hres, M_char, h0]
  simp [Polynomial.coeff_one]

theorem M_mm : microlocalMultiplicity M = 0 := by
  unfold microlocalMultiplicity
  rw [M_flats, Finset.sum_pair (by decide), M_rank]
  have hres : M ↾ ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)) = M := by
    rw [Finset.coe_univ, ← M_ground]
    exact M.restrict_ground_eq_self
  have e0 : M.eRk ((∅ : Finset (Fin 2)) : Set (Fin 2)) = 0 := by simp
  have e1 : M.eRk ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)) = 1 := M_eRk _ (by simp)
  rw [hres, M_char, e0, e1]
  rw [Finset.coe_empty, char_empty, contract_empty, KL_M, Finset.coe_univ, KL_contract]
  simp
  norm_num

end Fab4V

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2408_09654.main) := by
  intro h
  have h2 := (h 2 Fab4V.M Fab4V.M_loopless).2
  exact Fab4V.M_no_coloop (h2.mp Fab4V.M_mm)
