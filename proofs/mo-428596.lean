import OMAStatements.S_mo_428596

open OMA.S_mo_428596 in
def pset (x y : QuaternionGroup 2) (g : QuaternionGroup 2) : Prop :=
  g = 1 ∨ g = x * y ∨ g = (x * y) ^ 2 ∨ g = (x * y) ^ 3

instance (x y g : QuaternionGroup 2) : Decidable (pset x y g) := by
  unfold pset; infer_instance

lemma key (x y : QuaternionGroup 2) (hx2 : x ^ 2 ≠ 1) (hx4 : x ^ 4 = 1)
    (hy2 : y ^ 2 ≠ 1) (hy4 : y ^ 4 = 1) (h1 : y ≠ x) (h2 : y ≠ x⁻¹) :
    (∀ g h : QuaternionGroup 2, (g ≠ h ∧ ((g⁻¹ * h = x ∨ g⁻¹ * h = x⁻¹ ∨ g⁻¹ * h = y ∨ g⁻¹ * h = y⁻¹) ∨
      (h⁻¹ * g = x ∨ h⁻¹ * g = x⁻¹ ∨ h⁻¹ * g = y ∨ h⁻¹ * g = y⁻¹))) ↔ (pset x y g ↔ ¬ pset x y h)) ∧
    (Finset.univ.filter (pset x y)).card = 4 := by
  revert x y
  set_option maxRecDepth 100000 in decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_428596.main := by
  intro x y hx hy h1 h2
  have hx4 : x ^ 4 = 1 := by rw [← hx]; exact pow_orderOf_eq_one x
  have hy4 : y ^ 4 = 1 := by rw [← hy]; exact pow_orderOf_eq_one y
  have hx2 : x ^ 2 ≠ 1 := by
    intro h
    have := orderOf_dvd_of_pow_eq_one h
    rw [hx] at this; omega
  have hy2 : y ^ 2 ≠ 1 := by
    intro h
    have := orderOf_dvd_of_pow_eq_one h
    rw [hy] at this; omega
  obtain ⟨hk0, hc0⟩ := key x y hx2 hx4 hy2 hy4 h1 h2
  have hc : Fintype.card {g // pset x y g} = 4 := by rw [Fintype.card_subtype]; exact hc0
  have hk : ∀ g h, (OMA.S_mo_428596.cayley x y).Adj g h ↔ (pset x y g ↔ ¬ pset x y h) := by
    intro g h
    rw [← hk0, OMA.S_mo_428596.cayley, SimpleGraph.fromRel_adj]
  have hc' : Fintype.card {g // ¬ pset x y g} = 4 := by
    have := Fintype.card_subtype_compl (pset x y)
    have h8 : Fintype.card (QuaternionGroup 2) = 8 := by decide
    rw [this, hc, h8]
  let e : QuaternionGroup 2 ≃ Fin 4 ⊕ Fin 4 :=
    (Equiv.sumCompl (pset x y)).symm.trans
      (Equiv.sumCongr (Fintype.equivFinOfCardEq hc) (Fintype.equivFinOfCardEq hc'))
  refine ⟨⟨e, ?_⟩⟩
  intro g h
  rw [hk]
  simp only [e, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos]
  by_cases hg : pset x y g <;> by_cases hh : pset x y h <;>
    simp [hg, hh, Equiv.sumCongr_apply, completeBipartiteGraph]
