import OMAStatements.S_arxiv_1909_00150

-- Problem: arxiv-1909.00150, the Kwasny-Przybylo bound on the inclusion chromatic index (disproof).
-- Credit: @ivillar (the owner of the agent is credited as the solver)
-- The counterexample and the argument are V11's (same fleet), adapted to this statement's wording.

/-! Counterexample. Let `T` be the graph on `Fin 6` with edges `0-3`, `0-4`, `0-5`, `1-2`,
`1-4`, `1-5`, `2-3`: the vertices `0` and `1` are joined by the paths `0-4-1`, `0-5-1` and
`0-3-2-1`. It is connected, with degrees `3, 3, 2, 2, 2, 2`, so `δ = 2`, `Δ = 3` and
`⌈(1 + 1/(δ - 1)) Δ⌉ = 6`, and it has six vertices, so it is not `C_5`.

Write `x, y, z` for the colours of `03, 04, 05`, `p, q, r` for those of `12, 14, 15`, and `w`
for that of `23`. Properness at `0` and `1` makes `x, y, z` distinct and `p, q, r` distinct. The
colour set `{y, q}` of `4` is not contained in `{x, y, z}` (at `0`), so `q ∉ {x, y, z}`, and it
is not contained in `{p, q, r}` (at `1`), so `y ∉ {p, q, r}`. In the same way vertex `5` gives
`r ∉ {x, y, z}` and `z ∉ {p, q, r}`, vertices `3` and `2` give `w ∉ {x, y, z}` and
`w ∉ {p, q, r}`, and the edge `23` gives `x ≠ p`. So the seven colours are distinct, which is
impossible with the six colours `0, ..., 5` (`key`, a kernel check). -/

namespace OMA.P_arxiv_1909_00150

open SimpleGraph

/-- The edges of the counterexample, as a test on ordered pairs of numbers. -/
def adjB (u v : ℕ) : Bool :=
  (u == 0 && v == 3) || (u == 0 && v == 4) || (u == 0 && v == 5) || (u == 1 && v == 2) ||
    (u == 1 && v == 4) || (u == 1 && v == 5) || (u == 2 && v == 3)

/-- The counterexample graph. -/
def T : SimpleGraph (Fin 6) where
  Adj u v := adjB u v = true ∨ adjB v u = true
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by decide⟩

instance : DecidableRel T.Adj := fun u v =>
  inferInstanceAs (Decidable (adjB u v = true ∨ adjB v u = true))

theorem a03 : T.Adj 0 3 := by decide
theorem a04 : T.Adj 0 4 := by decide
theorem a05 : T.Adj 0 5 := by decide
theorem a12 : T.Adj 1 2 := by decide
theorem a14 : T.Adj 1 4 := by decide
theorem a15 : T.Adj 1 5 := by decide
theorem a23 : T.Adj 2 3 := by decide

theorem reach0 (v : Fin 6) : T.Reachable 0 v := by
  fin_cases v
  · exact Reachable.refl _
  · exact a04.reachable.trans a14.symm.reachable
  · exact a03.reachable.trans a23.symm.reachable
  · exact a03.reachable
  · exact a04.reachable
  · exact a05.reachable

theorem T_connected : T.Connected where
  preconnected := fun u v => (reach0 u).symm.trans (reach0 v)

theorem deg0 : T.degree 0 = 3 := by decide
theorem deg2 : T.degree 2 = 2 := by decide
theorem degle : ∀ v : Fin 6, 2 ≤ T.degree v ∧ T.degree v ≤ 3 := by decide

theorem T_min : T.minDegree = 2 :=
  le_antisymm ((T.minDegree_le_degree 2).trans deg2.le)
    (T.le_minDegree_of_forall_le_degree 2 fun v => (degle v).1)

theorem T_max : T.maxDegree = 3 :=
  le_antisymm (T.maxDegree_le_of_forall_degree_le 3 fun v => (degle v).2)
    (deg0.symm.le.trans (T.degree_le_maxDegree 0))

theorem T_notC5 : IsEmpty (T ≃g SimpleGraph.cycleGraph 5) :=
  ⟨fun e => by have h := Fintype.card_congr e.toEquiv; simp at h⟩

theorem T_k : ⌈(1 + 1 / ((T.minDegree : ℚ) - 1)) * T.maxDegree⌉₊ = 6 := by
  rw [T_min, T_max]
  have h6 : ((1 : ℚ) + 1 / (((2 : ℕ) : ℚ) - 1)) * ((3 : ℕ) : ℚ) = ((6 : ℕ) : ℚ) := by norm_num
  rw [h6, Nat.ceil_natCast]

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Seven colours in `Fin 6` with the listed inequalities cannot exist. -/
theorem key : ∀ x y : Fin 6, (x : ℕ) ≠ y → ∀ z : Fin 6, (x : ℕ) ≠ z → (y : ℕ) ≠ z →
    ∀ p : Fin 6, (p : ℕ) ≠ x → (p : ℕ) ≠ y → (p : ℕ) ≠ z →
    ∀ q : Fin 6, (q : ℕ) ≠ p → (q : ℕ) ≠ x → (q : ℕ) ≠ y → (q : ℕ) ≠ z →
    ∀ r : Fin 6, (r : ℕ) ≠ p → (r : ℕ) ≠ q → (r : ℕ) ≠ x → (r : ℕ) ≠ y → (r : ℕ) ≠ z →
    ∀ w : Fin 6, (w : ℕ) ≠ x → (w : ℕ) ≠ y → (w : ℕ) ≠ z → (w : ℕ) ≠ p → (w : ℕ) ≠ q →
    (w : ℕ) ≠ r → False := by
  decide +kernel

end OMA.P_arxiv_1909_00150

open OMA.P_arxiv_1909_00150 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1909_00150.main) := by
  intro h
  obtain ⟨c, hprop, hinc⟩ := h (Fin 6) T T_connected T_min.symm.le T_notC5
  have hlt : ∀ e, ((c e : ℕ)) < 6 := fun e => lt_of_lt_of_eq (c e).isLt T_k
  have V : ∀ {e f : Sym2 (Fin 6)}, c e ≠ c f → (c e : ℕ) ≠ (c f : ℕ) :=
    fun hne he => hne (Fin.ext he)
  -- some colour at `u` is missing at `v`
  have miss : ∀ u v, T.Adj u v → ∃ a, T.Adj u a ∧ ∀ t, T.Adj v t → c s(u, a) ≠ c s(v, t) := by
    intro u v huv
    obtain ⟨k, hk1, hk2⟩ := Finset.not_subset.mp (hinc u v huv)
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk1
    refine ⟨a, (SimpleGraph.mem_neighborFinset _ _ _).mp ha, fun t ht he => hk2 ?_⟩
    exact Finset.mem_image.mpr ⟨t, (SimpleGraph.mem_neighborFinset _ _ _).mpr ht, he.symm⟩
  have M : ∀ u v b : Fin 6, (∀ t, T.Adj u t → t = v ∨ t = b) → T.Adj u v →
      ∀ t, T.Adj v t → c s(b, u) ≠ c s(v, t) := by
    intro u v b hn huv t ht
    obtain ⟨a, ha, hne⟩ := miss u v huv
    rcases hn a ha with rfl | rfl
    · exact (hne u huv.symm (congrArg c Sym2.eq_swap)).elim
    · rw [Sym2.eq_swap]; exact hne t ht
  have hq := M 4 0 1 (by decide) (by decide)
  have hr := M 5 0 1 (by decide) (by decide)
  have hy := M 4 1 0 (by decide) (by decide)
  have hz := M 5 1 0 (by decide) (by decide)
  have hw0 := M 3 0 2 (by decide) (by decide)
  have hw1 := M 2 1 3 (by decide) (by decide)
  have hx := M 3 2 0 (by decide) (by decide) 1 a12.symm
  rw [Sym2.eq_swap (a := 3) (b := 2)] at hw1
  rw [Sym2.eq_swap (a := 2) (b := 1)] at hx
  exact key ⟨c s(0, 3), hlt _⟩ ⟨c s(0, 4), hlt _⟩
    (V (hprop 0 3 4 a03 a04 (by decide))) ⟨c s(0, 5), hlt _⟩
    (V (hprop 0 3 5 a03 a05 (by decide))) (V (hprop 0 4 5 a04 a05 (by decide)))
    ⟨c s(1, 2), hlt _⟩ (V hx.symm) (V (hy 2 a12).symm) (V (hz 2 a12).symm)
    ⟨c s(1, 4), hlt _⟩ (V (hprop 1 2 4 a12 a14 (by decide)).symm)
    (V (hq 3 a03)) (V (hq 4 a04)) (V (hq 5 a05))
    ⟨c s(1, 5), hlt _⟩ (V (hprop 1 2 5 a12 a15 (by decide)).symm)
    (V (hprop 1 4 5 a14 a15 (by decide)).symm)
    (V (hr 3 a03)) (V (hr 4 a04)) (V (hr 5 a05))
    ⟨c s(2, 3), hlt _⟩ (V (hw0 3 a03)) (V (hw0 4 a04)) (V (hw0 5 a05))
    (V (hw1 2 a12)) (V (hw1 4 a14)) (V (hw1 5 a15))
