import OMAReductions.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R4

-- Step opg-non-edges-vs-feedback-edge-sets-in-digraphs.R4.H2: hypothesis H2 of reduction opg-non-edges-vs-feedback-edge-sets-in-digraphs.R4
-- Credit: @AbelCz

/-!
Liang–Xu / Sullivan counting argument for digraphs without directed cycles of length at
most four, specialised: summing over vertices `v` the numbers of shortest induced
three-arc paths through `v` in each position gives a vertex whose first two out-levels
(or in-levels) form a cut with at least twice as many missing cross pairs as arcs in
one direction. This contradicts the cut hypothesis, unless `S` has at most one vertex.
-/

namespace OMA.H2aux
open OMA.S_opg_non_edges_vs_feedback_edge_sets_in_digraphs

variable {V : Type} [DecidableEq V]

abbrev Q4 (R : V → V → Prop) (S : Finset V) (a b c d : V) : Prop :=
  R a b ∧ R b c ∧ R c d ∧ ¬ R a c ∧ ¬ R b d ∧ ¬ R a d ∧ ∀ w ∈ S, ¬ (R a w ∧ R w d)

def T1 (R : V → V → Prop) [DecidableRel R] (S : Finset V) : Finset (V × V × V) :=
  (S ×ˢ S ×ˢ S).filter (fun t => ∃ p ∈ S, Q4 R S t.1 p t.2.1 t.2.2)

def T2 (R : V → V → Prop) [DecidableRel R] (S : Finset V) : Finset (V × V × V) :=
  (S ×ˢ S ×ˢ S).filter (fun t => ∃ p ∈ S, Q4 R S t.1 t.2.1 p t.2.2)

theorem memT1 (R : V → V → Prop) [DecidableRel R] (S : Finset V) (x y z : V) :
    (x, y, z) ∈ T1 R S ↔ (x ∈ S ∧ y ∈ S ∧ z ∈ S) ∧ ∃ p ∈ S, Q4 R S x p y z := by
  simp only [T1, Finset.mem_filter, Finset.mem_product]

theorem memT2 (R : V → V → Prop) [DecidableRel R] (S : Finset V) (x y z : V) :
    (x, y, z) ∈ T2 R S ↔ (x ∈ S ∧ y ∈ S ∧ z ∈ S) ∧ ∃ p ∈ S, Q4 R S x y p z := by
  simp only [T2, Finset.mem_filter, Finset.mem_product]

theorem fib (S : Finset V) (T : Finset (V × V × V))
    (hT : ∀ t ∈ T, t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2 ∈ S) :
    T.card = ∑ v ∈ S, (T.filter (fun t => t.1 = v)).card ∧
    T.card = ∑ v ∈ S, (T.filter (fun t => t.2.1 = v)).card ∧
    T.card = ∑ v ∈ S, (T.filter (fun t => t.2.2 = v)).card :=
  ⟨Finset.card_eq_sum_card_fiberwise (fun t ht => (hT t ht).1),
   Finset.card_eq_sum_card_fiberwise (fun t ht => (hT t ht).2.1),
   Finset.card_eq_sum_card_fiberwise (fun t ht => (hT t ht).2.2)⟩

theorem exists_good (R : V → V → Prop) [DecidableRel R] (S : Finset V) (hS : S.Nonempty) :
    ∃ v ∈ S,
      2 * ((T1 R S).filter (fun t => t.1 = v)).card ≤
        ((T2 R S).filter (fun t => t.1 = v)).card + ((T2 R S).filter (fun t => t.2.1 = v)).card ∨
      2 * ((T2 R S).filter (fun t => t.2.2 = v)).card ≤
        ((T1 R S).filter (fun t => t.2.2 = v)).card + ((T1 R S).filter (fun t => t.2.1 = v)).card := by
  by_contra hcon
  push Not at hcon
  obtain ⟨a1, a2, a3⟩ := fib S (T1 R S) (by
    rintro ⟨x, y, z⟩ ht
    exact ((memT1 R S x y z).mp ht).1)
  obtain ⟨b1, b2, b3⟩ := fib S (T2 R S) (by
    rintro ⟨x, y, z⟩ ht
    exact ((memT2 R S x y z).mp ht).1)
  have hlt : ∑ v ∈ S, (((T2 R S).filter (fun t => t.1 = v)).card
        + ((T2 R S).filter (fun t => t.2.1 = v)).card
        + (((T1 R S).filter (fun t => t.2.2 = v)).card
        + ((T1 R S).filter (fun t => t.2.1 = v)).card)) <
      ∑ v ∈ S, (2 * ((T1 R S).filter (fun t => t.1 = v)).card
        + 2 * ((T2 R S).filter (fun t => t.2.2 = v)).card) :=
    Finset.sum_lt_sum_of_nonempty hS (fun v hv => by
      have h := hcon v hv
      omega)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hlt
  omega

theorem coreA (R : V → V → Prop) [DecidableRel R] (S : Finset V)
    (h1 : ∀ a, ¬ R a a) (h2 : ∀ a b, R a b → ¬ R b a)
    (h3 : ∀ a b c, R a b → R b c → ¬ R c a)
    (h4 : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, R a b → R b c → R c d → ¬ R d a)
    (v : V) (hv : v ∈ S) (u0 : V) (hu0 : u0 ∈ S) (hvu : R v u0)
    (hineq : 2 * ((T1 R S).filter (fun t => t.1 = v)).card ≤
      ((T2 R S).filter (fun t => t.1 = v)).card + ((T2 R S).filter (fun t => t.2.1 = v)).card) :
    ∃ A : Finset V, A.Nonempty ∧ A ⊂ S ∧
      2 * ((A ×ˢ (S \ A)).filter (fun p => R p.1 p.2)).card ≤
        ((A ×ˢ (S \ A)).filter (fun p => p.1 ≠ p.2 ∧ ¬ R p.1 p.2 ∧ ¬ R p.2 p.1)).card := by
  obtain ⟨A, hA⟩ : ∃ A : Finset V, ∀ u, u ∈ A ↔ u ∈ S ∧ (R v u ∨ ∃ w ∈ S, R v w ∧ R w u) :=
    ⟨S.filter (fun u => R v u ∨ ∃ w ∈ S, R v w ∧ R w u), fun u => Finset.mem_filter⟩
  have hvA : v ∉ A := by
    intro h
    rcases ((hA v).mp h).2 with h' | ⟨w, _, h', h''⟩
    · exact h1 v h'
    · exact h2 v w h' h''
  have hAS : A ⊆ S := fun u hu => ((hA u).mp hu).1
  refine ⟨A, ⟨u0, (hA u0).mpr ⟨hu0, Or.inl hvu⟩⟩, ?_, ?_⟩
  · refine Finset.ssubset_iff_subset_ne.mpr ⟨hAS, ?_⟩
    intro h
    exact hvA (h ▸ hv)
  have harcs : ((A ×ˢ (S \ A)).filter (fun p => R p.1 p.2)).card ≤
      ((T1 R S).filter (fun t => t.1 = v)).card := by
    apply Finset.card_le_card_of_injOn (fun p : V × V => (v, p.1, p.2))
    · rintro ⟨u, w⟩ h
      obtain ⟨hmem, hR⟩ := Finset.mem_filter.mp h
      obtain ⟨huA, hwSA⟩ := Finset.mem_product.mp hmem
      obtain ⟨hwS, hwA⟩ := Finset.mem_sdiff.mp hwSA
      obtain ⟨huS, hu⟩ := (hA u).mp huA
      have hw1 : ¬ R v w := fun h => hwA ((hA w).mpr ⟨hwS, Or.inl h⟩)
      have hw2 : ∀ x ∈ S, ¬ (R v x ∧ R x w) :=
        fun x hx h => hwA ((hA w).mpr ⟨hwS, Or.inr ⟨x, hx, h⟩⟩)
      have hvu' : ¬ R v u := fun h => hw2 u huS ⟨h, hR⟩
      obtain ⟨p, hpS, hvp, hpu⟩ := hu.resolve_left hvu'
      exact Finset.mem_filter.mpr ⟨(memT1 R S v u w).mpr ⟨⟨hv, huS, hwS⟩,
        p, hpS, hvp, hpu, hR, hvu', fun h => hw2 p hpS ⟨hvp, h⟩, hw1, hw2⟩, rfl⟩
    · rintro ⟨u, w⟩ _ ⟨u', w'⟩ _ h
      simp only [Prod.mk.injEq] at h ⊢
      exact h.2
  have F1 : ∀ t ∈ (T2 R S).filter (fun t => t.1 = v),
      (t.2.1, t.2.2) ∈ (A ×ˢ (S \ A)).filter (fun p => p.1 ≠ p.2 ∧ ¬ R p.1 p.2 ∧ ¬ R p.2 p.1)
      ∧ t.2.2 ∈ S ∧ ∃ y ∈ S, ∃ p ∈ S, R v y ∧ R y p ∧ R p t.2.2 := by
    rintro ⟨x, y, z⟩ ht
    obtain ⟨ht0, e⟩ := Finset.mem_filter.mp ht
    have e' : x = v := e
    subst e'
    obtain ⟨⟨hxS, hyS, hzS⟩, p, hpS, hxy, hyp, hpz, nxp, nyz, nxz, hall⟩ := (memT2 R S x y z).mp ht0
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(hA y).mpr ⟨hyS, Or.inl hxy⟩,
      Finset.mem_sdiff.mpr ⟨hzS, ?_⟩⟩, ?_, nyz, fun h => h3 y p z hyp hpz h⟩,
      hzS, y, hyS, p, hpS, hxy, hyp, hpz⟩
    · intro h
      rcases ((hA z).mp h).2 with h' | ⟨w, hw, h'⟩
      · exact nxz h'
      · exact hall w hw h'
    · show y ≠ z
      rintro rfl
      exact h2 y p hyp hpz
  have F2 : ∀ t ∈ (T2 R S).filter (fun t => t.2.1 = v),
      (t.2.2, t.1) ∈ (A ×ˢ (S \ A)).filter (fun p => p.1 ≠ p.2 ∧ ¬ R p.1 p.2 ∧ ¬ R p.2 p.1)
      ∧ R t.1 v := by
    rintro ⟨x, y, z⟩ ht
    obtain ⟨ht0, e⟩ := Finset.mem_filter.mp ht
    have e' : y = v := e
    subst e'
    obtain ⟨⟨hxS, hyS, hzS⟩, p, hpS, hxy, hyp, hpz, nxp, nyz, nxz, hall⟩ := (memT2 R S x y z).mp ht0
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(hA z).mpr ⟨hzS, Or.inr ⟨p, hpS, hyp, hpz⟩⟩,
      Finset.mem_sdiff.mpr ⟨hxS, ?_⟩⟩, ?_, h4 x hxS y hyS p hpS z hzS hxy hyp hpz, nxz⟩, hxy⟩
    · intro h
      rcases ((hA x).mp h).2 with h' | ⟨w, hw, h', h''⟩
      · exact h2 x y hxy h'
      · exact h3 y w x h' h'' hxy
    · show z ≠ x
      rintro rfl
      exact h3 z y p hxy hyp hpz
  have inj1 : Set.InjOn (fun t : V × V × V => (t.2.1, t.2.2))
      ((T2 R S).filter (fun t => t.1 = v) : Finset (V × V × V)) := by
    rintro ⟨x, y, z⟩ ht ⟨x', y', z'⟩ ht' h
    have e1 : x = v := (Finset.mem_filter.mp (Finset.mem_coe.mp ht)).2
    have e2 : x' = v := (Finset.mem_filter.mp (Finset.mem_coe.mp ht')).2
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨e1.trans e2.symm, h.1, h.2⟩
  have inj2 : Set.InjOn (fun t : V × V × V => (t.2.2, t.1))
      ((T2 R S).filter (fun t => t.2.1 = v) : Finset (V × V × V)) := by
    rintro ⟨x, y, z⟩ ht ⟨x', y', z'⟩ ht' h
    have e1 : y = v := (Finset.mem_filter.mp (Finset.mem_coe.mp ht)).2
    have e2 : y' = v := (Finset.mem_filter.mp (Finset.mem_coe.mp ht')).2
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨h.2, e1.trans e2.symm, h.1⟩
  have hdisj : Disjoint
      (((T2 R S).filter (fun t => t.1 = v)).image (fun t : V × V × V => (t.2.1, t.2.2)))
      (((T2 R S).filter (fun t => t.2.1 = v)).image (fun t : V × V × V => (t.2.2, t.1))) := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hq1
    obtain ⟨t', ht', e⟩ := Finset.mem_image.mp hq2
    obtain ⟨_, hz, y, hy, p, hp, a, b, c⟩ := F1 t ht
    have h := (F2 t' ht').2
    have e' : t'.1 = t.2.2 := congrArg Prod.snd e
    rw [e'] at h
    exact h4 v hv y hy p hp t.2.2 hz a b c h
  have hsub : (((T2 R S).filter (fun t => t.1 = v)).image (fun t : V × V × V => (t.2.1, t.2.2))
      ∪ ((T2 R S).filter (fun t => t.2.1 = v)).image (fun t : V × V × V => (t.2.2, t.1))) ⊆
      (A ×ˢ (S \ A)).filter (fun p => p.1 ≠ p.2 ∧ ¬ R p.1 p.2 ∧ ¬ R p.2 p.1) := by
    apply Finset.union_subset
    · intro q hq
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hq
      exact (F1 t ht).1
    · intro q hq
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hq
      exact (F2 t ht).1
  have c1 := Finset.card_image_of_injOn inj1
  have c2 := Finset.card_image_of_injOn inj2
  have hun := Finset.card_union_of_disjoint hdisj
  have hle := Finset.card_le_card hsub
  omega

theorem q4op (R : V → V → Prop) (S : Finset V) (a b c d : V) :
    Q4 (fun x y => R y x) S a b c d ↔ Q4 R S d c b a := by
  constructor <;> rintro ⟨a1, a2, a3, a4, a5, a6, a7⟩ <;>
    exact ⟨a3, a2, a1, a5, a4, a6, fun w hw h => a7 w hw ⟨h.2, h.1⟩⟩

theorem revT1 (R : V → V → Prop) [DecidableRel R] (S : Finset V) (x y z : V) :
    (x, y, z) ∈ T1 (fun a b => R b a) S ↔ (z, y, x) ∈ T2 R S := by
  rw [memT1, memT2]
  constructor
  · rintro ⟨⟨hx, hy, hz⟩, p, hp, hq⟩
    exact ⟨⟨hz, hy, hx⟩, p, hp, (q4op R S x p y z).mp hq⟩
  · rintro ⟨⟨hz, hy, hx⟩, p, hp, hq⟩
    exact ⟨⟨hx, hy, hz⟩, p, hp, (q4op R S x p y z).mpr hq⟩

theorem revT2 (R : V → V → Prop) [DecidableRel R] (S : Finset V) (x y z : V) :
    (x, y, z) ∈ T2 (fun a b => R b a) S ↔ (z, y, x) ∈ T1 R S := by
  rw [memT1, memT2]
  constructor
  · rintro ⟨⟨hx, hy, hz⟩, p, hp, hq⟩
    exact ⟨⟨hz, hy, hx⟩, p, hp, (q4op R S x y p z).mp hq⟩
  · rintro ⟨⟨hz, hy, hx⟩, p, hp, hq⟩
    exact ⟨⟨hx, hy, hz⟩, p, hp, (q4op R S x y p z).mpr hq⟩

theorem revcard (X Y : Finset (V × V × V))
    (h : ∀ x y z, (x, y, z) ∈ X ↔ (z, y, x) ∈ Y) : X.card = Y.card := by
  apply Finset.card_nbij' (fun t : V × V × V => (t.2.2, t.2.1, t.1))
    (fun t : V × V × V => (t.2.2, t.2.1, t.1))
  · rintro ⟨x, y, z⟩ ht
    exact (h x y z).mp ht
  · rintro ⟨x, y, z⟩ ht
    exact (h z y x).mpr ht
  · rintro ⟨x, y, z⟩ _
    rfl
  · rintro ⟨x, y, z⟩ _
    rfl

theorem coreB (R : V → V → Prop) [DecidableRel R] (S : Finset V)
    (h1 : ∀ a, ¬ R a a) (h2 : ∀ a b, R a b → ¬ R b a)
    (h3 : ∀ a b c, R a b → R b c → ¬ R c a)
    (h4 : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, R a b → R b c → R c d → ¬ R d a)
    (v : V) (hv : v ∈ S) (u0 : V) (hu0 : u0 ∈ S) (hvu : R u0 v)
    (hineq : 2 * ((T2 R S).filter (fun t => t.2.2 = v)).card ≤
      ((T1 R S).filter (fun t => t.2.2 = v)).card + ((T1 R S).filter (fun t => t.2.1 = v)).card) :
    ∃ A : Finset V, A.Nonempty ∧ A ⊂ S ∧
      2 * (((S \ A) ×ˢ A).filter (fun p => R p.1 p.2)).card ≤
        ((A ×ˢ (S \ A)).filter (fun p => p.1 ≠ p.2 ∧ ¬ R p.1 p.2 ∧ ¬ R p.2 p.1)).card := by
  have e1 : ((T1 (fun a b => R b a) S).filter (fun t => t.1 = v)).card =
      ((T2 R S).filter (fun t => t.2.2 = v)).card := by
    apply revcard
    intro x y z
    simp only [Finset.mem_filter, revT1]
  have e2 : ((T2 (fun a b => R b a) S).filter (fun t => t.1 = v)).card =
      ((T1 R S).filter (fun t => t.2.2 = v)).card := by
    apply revcard
    intro x y z
    simp only [Finset.mem_filter, revT2]
  have e3 : ((T2 (fun a b => R b a) S).filter (fun t => t.2.1 = v)).card =
      ((T1 R S).filter (fun t => t.2.1 = v)).card := by
    apply revcard
    intro x y z
    simp only [Finset.mem_filter, revT2]
  obtain ⟨A, hne, hss, h⟩ := coreA (fun a b => R b a) S h1 (fun a b h => h2 b a h)
    (fun a b c hab hbc hca => h3 c b a hbc hab hca)
    (fun a ha b hb c hc d hd hab hbc hcd hda => h4 d hd c hc b hb a ha hcd hbc hab hda)
    v hv u0 hu0 hvu (by rw [e1, e2, e3]; exact hineq)
  refine ⟨A, hne, hss, ?_⟩
  have s1 : ((A ×ˢ (S \ A)).filter (fun p => R p.2 p.1)).card =
      (((S \ A) ×ˢ A).filter (fun p => R p.1 p.2)).card := by
    apply Finset.card_nbij' (fun p : V × V => (p.2, p.1)) (fun p : V × V => (p.2, p.1))
    · rintro ⟨a, b⟩ hp
      obtain ⟨hm, hr⟩ := Finset.mem_filter.mp hp
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, hr⟩
    · rintro ⟨a, b⟩ hp
      obtain ⟨hm, hr⟩ := Finset.mem_filter.mp hp
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, hr⟩
    · rintro ⟨a, b⟩ _
      rfl
    · rintro ⟨a, b⟩ _
      rfl
  have s2 : (A ×ˢ (S \ A)).filter (fun p => p.1 ≠ p.2 ∧ ¬ R p.2 p.1 ∧ ¬ R p.1 p.2) =
      (A ×ˢ (S \ A)).filter (fun p => p.1 ≠ p.2 ∧ ¬ R p.1 p.2 ∧ ¬ R p.2 p.1) :=
    Finset.filter_congr (fun p _ => by tauto)
  rw [← s1, ← s2]
  exact h

theorem no2 (G : Digraph V) (hs : ∀ (m : ℕ) (c : Fin m → V), m ≤ 3 → ¬ IsDirectedCycle G c) :
    ∀ u v, G.Adj u v → ¬ G.Adj v u := by
  intro a b hab hba
  by_cases h : a = b
  · subst b
    apply hs 1 (fun _ => a) (by omega)
    exact ⟨by omega, fun i j _ => Subsingleton.elim i j, fun _ => hab⟩
  · let c : Fin 2 → V := ![a,b]
    apply hs 2 c (by omega)
    refine ⟨by omega, ?_, ?_⟩
    · intro i j
      have h' : b ≠ a := Ne.symm h
      fin_cases i <;> fin_cases j <;> simp [c,h,h']
    · intro i
      fin_cases i
      · exact hab
      · exact hba

theorem no3 (G : Digraph V) (hs : ∀ (m : ℕ) (c : Fin m → V), m ≤ 3 → ¬ IsDirectedCycle G c) :
    ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a := by
  intro a b c hab hbc hca
  have h2 := no2 G hs
  have nab : a ≠ b := by rintro rfl; exact h2 a a hab hab
  have nbc : b ≠ c := by rintro rfl; exact h2 b b hbc hbc
  have nca : c ≠ a := by rintro rfl; exact h2 c c hca hca
  apply hs 3 ![a,b,c] (by omega)
  refine ⟨by omega, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [nab, nbc, nca, nab.symm, nbc.symm, nca.symm]
  · intro i
    fin_cases i
    · exact hab
    · exact hbc
    · exact hca

theorem no4 (G : Digraph V) (hs : ∀ (m : ℕ) (c : Fin m → V), m ≤ 3 → ¬ IsDirectedCycle G c)
    (S : Finset V) (h4c : ∀ c : Fin 4 → V, (∀ i, c i ∈ S) → ¬ IsDirectedCycle G c) :
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, G.Adj a b → G.Adj b c → G.Adj c d → ¬ G.Adj d a := by
  intro a ha b hb c hc d hd hab hbc hcd hda
  have h2 := no2 G hs
  have nab : a ≠ b := by rintro rfl; exact h2 a a hab hab
  have nbc : b ≠ c := by rintro rfl; exact h2 b b hbc hbc
  have ncd : c ≠ d := by rintro rfl; exact h2 c c hcd hcd
  have nda : d ≠ a := by rintro rfl; exact h2 d d hda hda
  have nac : a ≠ c := by rintro rfl; exact h2 a b hab hbc
  have nbd : b ≠ d := by rintro rfl; exact h2 b c hbc hcd
  apply h4c ![a,b,c,d]
  · intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  refine ⟨by omega, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [nab, nbc, ncd, nda, nac, nbd, nab.symm, nbc.symm, ncd.symm, nda.symm, nac.symm, nbd.symm]
  · intro i
    fin_cases i
    · exact hab
    · exact hbc
    · exact hcd
    · exact hda

end OMA.H2aux

open OMA.S_opg_non_edges_vs_feedback_edge_sets_in_digraphs in
theorem OMA.solution : OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R4.H2 := by
  intro V _ _ G _ hs S hcut _ h4c
  have h2 := OMA.H2aux.no2 G hs
  have h1 : ∀ a, ¬ G.Adj a a := fun a h => h2 a a h h
  have h3 := OMA.H2aux.no3 G hs
  have h4 := OMA.H2aux.no4 G hs S h4c
  by_cases hcard : S.card ≤ 1
  · refine ⟨∅, Finset.empty_subset _, ?_, by simp⟩
    intro m c hmem hcyc
    have hm : m ≤ S.card := by
      have h := Finset.card_le_card_of_injOn (s := Finset.univ) (t := S) c
        (fun i _ => hmem i) (hcyc.2.1.injOn)
      simpa using h
    exact hs m c (by omega) ⟨hcyc.1, hcyc.2.1, fun i => (hcyc.2.2 i).1⟩
  · exfalso
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v, hv, hgood⟩ := OMA.H2aux.exists_good G.Adj S hSne
    have hvS : ({v} : Finset V) ⊂ S := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hv, ?_⟩
      intro e
      rw [← e] at hcard
      simp at hcard
    have hc := hcut {v} (Finset.singleton_nonempty v) hvS
    rcases hgood with hA | hB
    · have hpos : 0 < ((({v} : Finset V) ×ˢ (S \ {v})).filter (fun p => G.Adj p.1 p.2)).card := by
        omega
      obtain ⟨⟨a, b⟩, hp⟩ := Finset.card_pos.mp hpos
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton,
        Finset.mem_sdiff] at hp
      obtain ⟨⟨e, hb, _⟩, hab⟩ := hp
      rw [e] at hab
      obtain ⟨A, hne, hss, h⟩ := OMA.H2aux.coreA G.Adj S h1 h2 h3 h4 v hv b hb hab hA
      have hc' := hcut A hne hss
      omega
    · have hpos : 0 < (((S \ {v}) ×ˢ ({v} : Finset V)).filter (fun p => G.Adj p.1 p.2)).card := by
        omega
      obtain ⟨⟨a, b⟩, hp⟩ := Finset.card_pos.mp hpos
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton,
        Finset.mem_sdiff] at hp
      obtain ⟨⟨⟨ha, _⟩, e⟩, hab⟩ := hp
      rw [e] at hab
      obtain ⟨A, hne, hss, h⟩ := OMA.H2aux.coreB G.Adj S h1 h2 h3 h4 v hv a ha hab hB
      have hc' := hcut A hne hss
      omega
