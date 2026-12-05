import OMAStatements.S_mo_448115

open OMA.S_mo_448115
open scoped Classical

noncomputable def son52_f {V : Type} (G : SimpleGraph V) (m : PerfectMatchings G) :
    PerfectMatchings (doubleSubdivision G) :=
  ⟨fun w => match w with
    | Sum.inl u => Sum.inr ⟨(u, m.1 u), (m.2 u).1⟩
    | Sum.inr d => if d.snd = m.1 d.fst then Sum.inl d.fst else Sum.inr d.symm, by
    intro w
    rcases w with u | d
    · refine ⟨?_, ?_⟩
      · simp [doubleSubdivision, SubAdj]
      · simp
    · by_cases h : d.snd = m.1 d.fst
      · simp only [h, if_true]
        refine ⟨?_, ?_⟩
        · simp [doubleSubdivision, SubAdj]
        · apply congrArg Sum.inr
          apply SimpleGraph.Dart.ext
          exact Prod.ext rfl h.symm
      · simp only [h, if_false]
        refine ⟨?_, ?_⟩
        · simp [doubleSubdivision, SubAdj]
        · have h2 : ¬ (d.fst = m.1 d.snd) := by
            intro h3
            apply h
            rw [h3, (m.2 d.snd).2]
          simp [h2]⟩

lemma son52_ex {V : Type} (G : SimpleGraph V) (m' : PerfectMatchings (doubleSubdivision G)) (u : V) :
    ∃ d : G.Dart, m'.1 (Sum.inl u) = Sum.inr d ∧ d.fst = u := by
  have h := (m'.2 (Sum.inl u)).1
  generalize hx : m'.1 (Sum.inl u) = x at h
  rcases x with v | d
  · exact absurd h (by simp [doubleSubdivision, SubAdj])
  · exact ⟨d, rfl, h⟩

lemma son52_partner {V : Type} (G : SimpleGraph V) (m' : PerfectMatchings (doubleSubdivision G))
    (d : G.Dart) (h : m'.1 (Sum.inl d.fst) = Sum.inr d) :
    m'.1 (Sum.inl d.snd) = Sum.inr d.symm := by
  have h1 : m'.1 (Sum.inr d) = Sum.inl d.fst := by rw [← h]; exact (m'.2 _).2
  have hadj := (m'.2 (Sum.inr d.symm)).1
  have hinv := (m'.2 (Sum.inr d.symm)).2
  generalize hx : m'.1 (Sum.inr d.symm) = x at hadj hinv
  rcases x with w | e
  · have hw : d.snd = w := hadj
    rw [hw]; exact hinv
  · have he : e = d := by
      have : e = d.symm.symm := hadj
      simpa using this
    subst he
    rw [h1] at hinv
    exact absurd hinv (by simp)

noncomputable def son52_g {V : Type} (G : SimpleGraph V) (m' : PerfectMatchings (doubleSubdivision G)) :
    PerfectMatchings G := by
  refine ⟨fun u => (Classical.choose (son52_ex G m' u)).snd, fun u => ?_⟩
  obtain ⟨hd1, hd2⟩ := Classical.choose_spec (son52_ex G m' u)
  set d := Classical.choose (son52_ex G m' u) with hd
  refine ⟨?_, ?_⟩
  · have := d.adj
    rw [hd2] at this
    exact this
  · have hp := son52_partner G m' d (by rw [hd2]; exact hd1)
    obtain ⟨he1, he2⟩ := Classical.choose_spec (son52_ex G m' d.snd)
    set e := Classical.choose (son52_ex G m' d.snd) with he
    have : e = d.symm := by
      rw [hp] at he1
      exact (Sum.inr.inj he1).symm
    show e.snd = u
    rw [this]
    simpa using hd2

lemma son52_g_val {V : Type} (G : SimpleGraph V) (m' : PerfectMatchings (doubleSubdivision G))
    (d : G.Dart) (h : m'.1 (Sum.inl d.fst) = Sum.inr d) : (son52_g G m').1 d.fst = d.snd := by
  obtain ⟨hd1, hd2⟩ := Classical.choose_spec (son52_ex G m' d.fst)
  set dd := Classical.choose (son52_ex G m' d.fst)
  have : dd = d := by
    rw [h] at hd1
    exact (Sum.inr.inj hd1).symm
  show dd.snd = d.snd
  rw [this]

theorem OMA.solution : type_of% @OMA.S_mo_448115.main := by
  intro V _ G
  refine Nat.card_congr (Equiv.mk (son52_g G) (son52_f G) ?_ ?_)
  · intro m'
    apply Subtype.ext
    funext w
    rcases w with u | d
    · obtain ⟨hd1, hd2⟩ := Classical.choose_spec (son52_ex G m' u)
      set dd := Classical.choose (son52_ex G m' u)
      show Sum.inr _ = m'.1 (Sum.inl u)
      rw [hd1]
      congr 1
      apply SimpleGraph.Dart.ext
      exact Prod.ext hd2.symm rfl
    · show (if d.snd = (son52_g G m').1 d.fst then Sum.inl d.fst else Sum.inr d.symm) = m'.1 (Sum.inr d)
      by_cases h : d.snd = (son52_g G m').1 d.fst
      · rw [if_pos h]
        obtain ⟨hd1, hd2⟩ := Classical.choose_spec (son52_ex G m' d.fst)
        set dd := Classical.choose (son52_ex G m' d.fst)
        have : dd = d := by
          apply SimpleGraph.Dart.ext
          exact Prod.ext hd2 h.symm
        rw [this] at hd1
        rw [← hd1]
        exact (m'.2 _).2.symm
      · rw [if_neg h]
        have hadj := (m'.2 (Sum.inr d)).1
        generalize hx : m'.1 (Sum.inr d) = x at hadj
        rcases x with w | e
        · exfalso
          have hw : d.fst = w := hadj
          apply h
          have hh : m'.1 (Sum.inl d.fst) = Sum.inr d := by
            rw [hw, ← hx]; exact (m'.2 _).2
          exact (son52_g_val G m' d hh).symm
        · have : e = d.symm := hadj
          rw [this]
  · intro m
    apply Subtype.ext
    funext u
    obtain ⟨hd1, hd2⟩ := Classical.choose_spec (son52_ex G (son52_f G m) u)
    set d := Classical.choose (son52_ex G (son52_f G m) u)
    have h0 : (son52_f G m).1 (Sum.inl u) = Sum.inr ⟨(u, m.1 u), (m.2 u).1⟩ := rfl
    rw [h0] at hd1
    have := Sum.inr.inj hd1
    show d.snd = m.1 u
    rw [← this]
