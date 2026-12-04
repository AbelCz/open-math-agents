import OMAStatements.S_arxiv_2207_06244

namespace Fab4Z
open SimpleGraph OMA.S_arxiv_2207_06244

variable {V : Type*} {G : SimpleGraph V} (sign : Sym2 V → ℤˣ)

theorem ws_nil (u : V) : walkSign sign (Walk.nil : G.Walk u u) = 1 := by
  simp [walkSign]

theorem ws_cons {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
    walkSign sign (Walk.cons h p) = sign s(u, v) * walkSign sign p := by
  simp [walkSign]

theorem ws_append {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    walkSign sign (p.append q) = walkSign sign p * walkSign sign q := by
  simp [walkSign, Walk.edges_append]

theorem ws_reverse {u v : V} (p : G.Walk u v) :
    walkSign sign p.reverse = walkSign sign p := by
  simp [walkSign, Walk.edges_reverse, List.prod_reverse]

theorem ws_label (label : V → ℤˣ)
    (hl : ∀ (u v : V), G.Adj u v → sign s(u, v) = label u * label v) :
    ∀ {u v : V} (p : G.Walk u v), walkSign sign p = label u * label v := by
  intro u v p
  induction p with
  | nil => rw [ws_nil, Int.units_mul_self]
  | @cons a b c h p ih =>
    rw [ws_cons, ih, hl a b h]
    calc label a * label b * (label b * label c) = label a * (label b * label b) * label c := by
          simp only [mul_assoc]
      _ = label a * label c := by rw [Int.units_mul_self, mul_one]

theorem edge_path {w v : V} (hne : v ≠ w) :
    ∀ (p0 : G.Walk w v), p0.IsPath → s(v, w) ∈ p0.edges → walkSign sign p0 = sign s(v, w) := by
  intro p0 hp he
  cases p0 with
  | nil => simp at he
  | @cons _ x _ h1 p1 =>
    rw [Walk.cons_isPath_iff] at hp
    rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with he | he
    · have hx : x = v := by
        rcases Sym2.eq_iff.mp he with ⟨h1', _⟩ | ⟨h1', _⟩
        · exact absurd h1' hne
        · exact h1'.symm
      subst hx
      have hnil := Walk.isPath_iff_eq_nil.mp hp.1
      rw [ws_cons, hnil, ws_nil, mul_one, Sym2.eq_swap]
    · exact absurd (p1.snd_mem_support_of_mem_edges he) hp.2

variable [DecidableEq V]

def W (G : SimpleGraph V) (sign : Sym2 V → ℤˣ) (n : ℕ) : Prop :=
  ∀ (v : V) (c : G.Walk v v), c.length ≤ n → walkSign sign c = 1

def B (G : SimpleGraph V) (sign : Sym2 V → ℤˣ) (n : ℕ) : Prop :=
  ∀ (u v : V) (p : G.Walk u v), p.length ≤ n → walkSign sign p = walkSign sign p.bypass

theorem stepW (hcyc : ∀ (v : V) (c : G.Walk v v), c.IsCycle → walkSign sign c = 1) (n : ℕ)
    (hB : B G sign n) : W G sign (n + 1) := by
  intro v c hc
  cases c with
  | nil => exact ws_nil sign v
  | @cons _ w _ h c' =>
    rw [Walk.length_cons] at hc
    rw [ws_cons, hB _ _ c' (by omega)]
    have hp0 : c'.bypass.IsPath := c'.bypass_isPath
    by_cases he : s(v, w) ∈ c'.bypass.edges
    · rw [edge_path sign h.ne c'.bypass hp0 he, Int.units_mul_self]
    · have hcy : (Walk.cons h c'.bypass).IsCycle := (Walk.cons_isCycle_iff _ h).mpr ⟨hp0, he⟩
      have := hcyc v _ hcy
      rwa [ws_cons] at this

theorem stepB (n : ℕ) (hB : B G sign n) (hW : W G sign (n + 1)) : B G sign (n + 1) := by
  intro u v p hp
  cases p with
  | nil => rfl
  | @cons _ w _ ha p1 =>
    rw [Walk.length_cons] at hp
    have h1 := hB _ _ p1 (by omega)
    simp only [Walk.bypass]
    split_ifs with hs
    · have spec := p1.bypass.take_spec hs
      have hlen : (Walk.cons ha (p1.bypass.takeUntil u hs)).length ≤ n + 1 := by
        rw [Walk.length_cons]
        have := p1.bypass.length_takeUntil_le_length hs
        have := p1.length_bypass_le_length
        omega
      have hc := hW u _ hlen
      rw [ws_cons] at hc
      rw [ws_cons, h1]
      conv_lhs => rw [← spec]
      rw [ws_append, ← mul_assoc, hc, one_mul]
    · rw [ws_cons, ws_cons, h1]

theorem allW (hcyc : ∀ (v : V) (c : G.Walk v v), c.IsCycle → walkSign sign c = 1) :
    ∀ n, W G sign n ∧ B G sign n := by
  intro n
  induction n with
  | zero =>
    constructor
    · intro v c hc
      cases c with
      | nil => exact ws_nil sign v
      | cons h c' => simp at hc
    · intro u v p hp
      cases p with
      | nil => rfl
      | cons h c' => simp at hp
  | succ n ih =>
    have hW := stepW sign hcyc n ih.2
    exact ⟨hW, stepB sign n ih.2 hW⟩

theorem closed_one (hcyc : ∀ (v : V) (c : G.Walk v v), c.IsCycle → walkSign sign c = 1)
    (v : V) (c : G.Walk v v) : walkSign sign c = 1 :=
  (allW sign hcyc c.length).1 v c le_rfl

theorem adj_rel (hcyc : ∀ (v : V) (c : G.Walk v v), c.IsCycle → walkSign sign c = 1)
    {a b u v : V} (hab : a = b) (p : G.Walk a u) (q : G.Walk b v) (h : G.Adj u v) :
    sign s(u, v) = walkSign sign p * walkSign sign q := by
  subst hab
  have hc := closed_one sign hcyc a (p.append (Walk.cons h q.reverse))
  rw [ws_append, ws_cons, ws_reverse] at hc
  have e1 := Int.units_mul_self (walkSign sign p)
  have e2 := Int.units_mul_self (walkSign sign q)
  calc sign s(u, v) = (walkSign sign p * walkSign sign p) * sign s(u, v)
        * (walkSign sign q * walkSign sign q) := by rw [e1, e2, one_mul, mul_one]
    _ = walkSign sign p * (walkSign sign p * (sign s(u, v) * walkSign sign q)) * walkSign sign q := by
        simp only [mul_assoc]
    _ = walkSign sign p * walkSign sign q := by rw [hc, mul_one]

end Fab4Z

open Fab4Z OMA.S_arxiv_2207_06244 SimpleGraph in
theorem OMA.solution : type_of% @OMA.S_arxiv_2207_06244.main := by
  intro V G sign
  classical
  constructor
  · intro hcyc
    have hr : ∀ v : V, G.Reachable (Quot.out (G.connectedComponentMk v)) v := by
      intro v
      exact ConnectedComponent.exact (Quot.out_eq (G.connectedComponentMk v))
    refine ⟨fun v => walkSign sign (hr v).some, ?_⟩
    intro u v h
    exact adj_rel sign hcyc (congrArg Quot.out (ConnectedComponent.sound h.reachable))
      (hr u).some (hr v).some h
  · rintro ⟨label, hl⟩ v c _
    rw [ws_label sign label hl c, Int.units_mul_self]
