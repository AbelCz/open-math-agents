import OMAStatements.S_mo_47118
import Mathlib

open OMA.S_mo_47118

namespace Son47118

def G : TopGroupoid ℝ (ℝ × Bool) where
  src := Prod.fst
  tgt := Prod.fst
  ident := fun x => (x, false)
  comp := fun g f => (f.1, xor g.2 f.2)
  inv := fun f => f
  src_ident := fun _ => rfl
  tgt_ident := fun _ => rfl
  src_comp := fun g f _ => rfl
  tgt_comp := fun g f h => h.symm
  ident_comp := by rintro ⟨x, a⟩; cases a <;> rfl
  comp_ident := by rintro ⟨x, a⟩; cases a <;> rfl
  assoc := by rintro ⟨x, a⟩ ⟨y, b⟩ ⟨z, c⟩ _ _; cases a <;> cases b <;> cases c <;> rfl
  src_inv := fun _ => rfl
  tgt_inv := fun _ => rfl
  inv_comp := by rintro ⟨x, a⟩; cases a <;> rfl
  comp_inv := by rintro ⟨x, a⟩; cases a <;> rfl
  continuous_src := continuous_fst
  continuous_tgt := continuous_fst
  continuous_ident := by fun_prop
  continuous_inv := continuous_id
  continuousOn_comp := by
    have hx : Continuous (fun q : Bool × Bool => xor q.1 q.2) := continuous_of_discreteTopology
    refine Continuous.continuousOn ?_
    exact (continuous_snd.fst).prodMk (hx.comp ((continuous_fst.snd).prodMk (continuous_snd.snd)))

def N : TDNormalSubgroupoid G where
  carrier := {m | m.1 = 0 ∨ m.2 = false}
  ident_mem := fun x => Or.inr rfl
  comp_mem := by
    rintro ⟨x, a⟩ ⟨y, b⟩ hm hn h
    simp only [G, Set.mem_setOf_eq] at *
    subst h
    rcases hn with hn | hn
    · exact Or.inl hn
    · rcases hm with hm | hm
      · exact Or.inl hm
      · right; simp [hm, hn]
  inv_mem := fun n hn => hn
  totallyDisconnected := fun n _ => rfl
  normal := by
    rintro ⟨x, a⟩ ⟨y, b⟩ hn h
    simp only [G, Set.mem_setOf_eq] at *
    subst h
    rcases hn with hn | hn
    · exact Or.inl hn
    · right; subst hn; cases a <;> rfl

end Son47118

theorem OMA.solution : type_of% @OMA.S_mo_47118.main := by
  refine ⟨ℝ, ℝ × Bool, inferInstance, inferInstance, Son47118.G, Son47118.N, ?_⟩
  intro hopen
  let U : Set (ℝ × Bool) := Set.Ioo (-1 : ℝ) 1 ×ˢ {true}
  have hU : IsOpen U := isOpen_Ioo.prod (isOpen_discrete _)
  have h1 := hopen U hU
  have h2 : IsOpen (Quot.mk (cosetRel Son47118.G Son47118.N) ⁻¹'
      (Quot.mk (cosetRel Son47118.G Son47118.N) '' U)) := h1
  let ψ : ℝ × Bool → ℝ × Bool := fun g => (g.1, if g.1 = 0 then false else g.2)
  have hψ : ∀ g h, Quot.mk (cosetRel Son47118.G Son47118.N) g =
      Quot.mk (cosetRel Son47118.G Son47118.N) h → ψ g = ψ h := by
    intro g h hgh
    have := congrArg (Quot.lift ψ (by
      rintro g h ⟨n, hn, h1, h2⟩
      obtain ⟨y, b⟩ := n
      obtain ⟨x, a⟩ := g
      simp only [Son47118.G, Son47118.N, Set.mem_setOf_eq] at hn h1 h2
      subst h2
      subst h1
      rcases hn with hn | hn
      · subst hn; simp [ψ]
      · subst hn; cases a <;> simp [ψ]) : Quot _ → ℝ × Bool) hgh
    exact this
  have hmem : ((0 : ℝ), false) ∈ Quot.mk (cosetRel Son47118.G Son47118.N) ⁻¹'
      (Quot.mk (cosetRel Son47118.G Son47118.N) '' U) := by
    refine ⟨((0 : ℝ), true), ⟨by norm_num, by norm_num⟩, ?_⟩
    apply Quot.sound
    exact ⟨((0:ℝ), true), Or.inl rfl, rfl, rfl⟩
  obtain ⟨u, v, hu, hv, h0u, h0v, huv⟩ := isOpen_prod_iff.1 h2 0 false hmem
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hu 0 h0u
  have hx : (ε / 2 : ℝ) ∈ u := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith)
  obtain ⟨g, hg, hgq⟩ := huv (Set.mk_mem_prod hx h0v)
  have := hψ _ _ hgq
  obtain ⟨y, b⟩ := g
  simp only [U, Set.mem_prod, Set.mem_singleton_iff] at hg
  obtain ⟨_, rfl⟩ := hg
  have hne : (ε / 2 : ℝ) ≠ 0 := by positivity
  simp [ψ, hne] at this
  exact hne (this.1.symm.trans this.2)
