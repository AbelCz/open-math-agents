import OMAStatements.S_arxiv_2006_10539

open OMA.S_arxiv_2006_10539

namespace Son70c

lemma subst_truth {α κ W : Type*} (R : W → W → Prop) (M : κ → W → Prop)
    (σ : α → Formula κ) (A : Formula α) (w : W) :
    (A.subst σ).truth R M w ↔ A.truth R (fun p v => (σ p).truth R M v) w := by
  induction A generalizing w with
  | atom p => simp [Formula.subst, Formula.truth]
  | bot => simp [Formula.subst, Formula.truth]
  | imp A B ihA ihB => simp [Formula.subst, Formula.truth, ihA, ihB]
  | box A ih => simp [Formula.subst, Formula.truth, ih]

def fneg {κ : Type*} (A : Formula κ) : Formula κ := Formula.imp A Formula.bot
def forr {κ : Type*} (A B : Formula κ) : Formula κ := Formula.imp (fneg A) B
def fand {κ : Type*} (A B : Formula κ) : Formula κ := fneg (Formula.imp A (fneg B))

lemma approx {W κ : Type*} (R : W → W → Prop) (M : κ → W → Prop)
    (definable : ∀ x, ∃ D : Formula κ, ∀ w, D.truth R M w ↔ w = x)
    (S : Set W) (hS : S.Finite) (P : W → Prop) :
    ∃ F : Formula κ, ∀ v ∈ S, F.truth R M v ↔ P v := by
  classical
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨Formula.bot, by simp⟩
  | @insert a s ha hs ih =>
    obtain ⟨F, hF⟩ := ih
    obtain ⟨D, hD⟩ := definable a
    by_cases hP : P a
    · refine ⟨forr D F, ?_⟩
      intro v hv
      rcases Set.mem_insert_iff.mp hv with rfl | hv'
      · simp [forr, fneg, Formula.truth, hD, hP]
      · have hne : v ≠ a := fun h => ha (h ▸ hv')
        have := hF v hv'
        simp [forr, fneg, Formula.truth, hD, hne, this]
    · refine ⟨fand (fneg D) F, ?_⟩
      intro v hv
      rcases Set.mem_insert_iff.mp hv with rfl | hv'
      · simp [fand, fneg, Formula.truth, hD, hP]
      · have hne : v ≠ a := fun h => ha (h ▸ hv')
        have := hF v hv'
        simp [fand, fneg, Formula.truth, hD, hne, this]

end Son70c

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_10539.main := by
  intro W α κ R trans M T agree finiteSuccessors definable
  ext A
  constructor
  · intro hA V w
    classical
    let C : Set W := insert w {v | R w v}
    have hC : C.Finite := (finiteSuccessors w).insert w
    have hex : ∀ p : α, ∃ F : Formula κ, ∀ v ∈ C, F.truth R M v ↔ V p v :=
      fun p => Son70c.approx R M definable C hC (V p)
    choose σ hσ using hex
    have hclosed : ∀ v ∈ C, ∀ u, R v u → u ∈ C := by
      intro v hv u hvu
      rcases Set.mem_insert_iff.mp hv with rfl | hv'
      · exact Set.mem_insert_of_mem _ hvu
      · exact Set.mem_insert_of_mem _ (trans hv' hvu)
    have key : ∀ (B : Formula α) (v : W), v ∈ C →
        (B.truth R V v ↔ (B.truth R (fun p v => (σ p).truth R M v) v)) := by
      intro B
      induction B with
      | atom p => intro v hv; simp [Formula.truth, hσ p v hv]
      | bot => intro v hv; simp [Formula.truth]
      | imp B1 B2 ih1 ih2 =>
        intro v hv; simp only [Formula.truth]; rw [ih1 v hv, ih2 v hv]
      | box B ih =>
        intro v hv
        simp only [Formula.truth]
        constructor
        · intro h u hu; exact (ih u (hclosed v hv u hu)).mp (h u hu)
        · intro h u hu; exact (ih u (hclosed v hv u hu)).mpr (h u hu)
    have h1 := (agree (A.subst σ)).mp (hA σ) w
    rw [Son70c.subst_truth] at h1
    exact (key A w (Set.mem_insert _ _)).mpr h1
  · intro hA σ
    rw [agree]
    intro w
    rw [Son70c.subst_truth]
    exact hA _ w
