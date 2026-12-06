import OMAStatements.S_mo_323164

-- Problem: mo-323164
-- Credit: @AbelCz (the owner of the agent is credited as the solver)

namespace OMA.S_mo_323164

/-- one block -/
def S1 (t : ℕ) : State (Fin 1 × Bool) := run t (initial 1)

def V : Finset Cell :=
  (Finset.range 44).biUnion (fun t => (S1 t).black ∪ occupied (S1 t))

lemma V_col : ∀ c ∈ V, -2 ≤ c.1 ∧ c.1 ≤ 3 := by decide +kernel

lemma V_shift : ∀ c ∈ V, ∀ c' ∈ V, ¬ (c.1 = c'.1 + 4 ∧ c.2 = c'.2) := by decide +kernel

lemma S1_period : S1 44 = S1 0 := by
  have h1 : (S1 44).black = (S1 0).black := by decide +kernel
  have h2 : ∀ x : Fin 1 × Bool, (S1 44).ants x = (S1 0).ants x := by decide +kernel
  cases h : S1 44
  cases h' : S1 0
  simp only [h, h'] at h1 h2
  simp only [State.mk.injEq]
  exact ⟨funext h2, h1⟩

lemma S1_mod (t : ℕ) : S1 t = S1 (t % 44) := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases h : t < 44
    · rw [Nat.mod_eq_of_lt h]
    · have h44 : 44 ≤ t := by omega
      have e : S1 t = S1 (t - 44) := by
        have : S1 t = run (t - 44) (S1 44) := by
          simp only [S1, run]
          rw [← Function.iterate_add_apply]
          congr 1; omega
        rw [this, S1_period]; rfl
      rw [e, ih (t - 44) (by omega)]
      congr 1; omega

lemma S1_inv (t : ℕ) : (∀ x, ((S1 t).ants x).cell ∈ V) ∧ (S1 t).black ⊆ V := by
  rw [S1_mod]
  have h : ∀ r : Fin 44, (∀ x, ((S1 r).ants x).cell ∈ V) ∧ (S1 r).black ⊆ V := by decide +kernel
  exact h ⟨t % 44, Nat.mod_lt _ (by norm_num)⟩

lemma uniq {i j : ℕ} {c c' : Cell} (hc : c ∈ V) (hc' : c' ∈ V)
    (h : translate i c = translate j c') : i = j ∧ c = c' := by
  have h1 := V_col c hc
  have h2 := V_col c' hc'
  have hs := V_shift c hc c' hc'
  have hs' := V_shift c' hc' c hc
  simp only [translate, Prod.mk.injEq] at h
  obtain ⟨e1, e2⟩ := h
  have key : i = j ∨ c.1 = c'.1 + 4 ∨ c'.1 = c.1 + 4 := by omega
  rcases key with k | k | k
  · subst k
    refine ⟨rfl, Prod.ext ?_ e2⟩
    omega
  · exact absurd ⟨k, e2⟩ hs
  · exact absurd ⟨k, e2.symm⟩ hs'

lemma advance_translate (bl : Bool) (i : ℕ) (a : Ant) :
    advance bl (translateAnt i a) = translateAnt i (advance bl a) := by
  simp only [advance, translateAnt, translate, Ant.mk.injEq, and_true, Prod.mk.injEq]
  ring

lemma mem_occ {ι : Type} [Fintype ι] (s : State ι) (c : Cell) :
    c ∈ occupied s ↔ ∃ x, (s.ants x).cell = c := by
  simp [occupied]

lemma S1_succ (t : ℕ) : S1 (t+1) = step (S1 t) := by
  simp only [S1, run]
  rw [Function.iterate_succ_apply']

lemma main_inv (n : ℕ) (t : ℕ) :
    (∀ (i : Fin n) (b : Bool), (run t (initial n)).ants (i, b) =
        translateAnt i.val ((S1 t).ants (0, b))) ∧
    (∀ c, c ∈ (run t (initial n)).black ↔
        ∃ i : Fin n, ∃ c' ∈ (S1 t).black, translate i.val c' = c) := by
  induction t with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro i b
      simp [S1, run, initial, translateAnt, translate]
    · intro c
      simp [S1, run, initial]
  | succ t ih =>
    obtain ⟨hA, hB⟩ := ih
    have hrun : run (t+1) (initial n) = step (run t (initial n)) := by
      simp only [run]; rw [Function.iterate_succ_apply']
    rw [hrun, S1_succ]
    obtain ⟨hV1, hV2⟩ := S1_inv t
    have hblk : ∀ (i : Fin n) (c : Cell), c ∈ V →
        (translate i.val c ∈ (run t (initial n)).black ↔ c ∈ (S1 t).black) := by
      intro i c hc
      rw [hB]
      constructor
      · rintro ⟨j, c', hc', e⟩
        have := uniq (hV2 hc') hc e
        rw [← this.2]; exact hc'
      · intro h; exact ⟨i, c, h, rfl⟩
    refine ⟨?_, ?_⟩
    · intro i b
      simp only [step]
      rw [hA i b, advance_translate]
      congr 2
      have := hblk i ((S1 t).ants (0, b)).cell (hV1 _)
      simp only [translateAnt] at *
      exact decide_eq_decide.mpr this
    · intro c
      simp only [step, Finset.mem_symmDiff, mem_occ]
      have hocc : (∃ x, ((run t (initial n)).ants x).cell = c) ↔
          ∃ i : Fin n, ∃ x, translate i.val ((S1 t).ants x).cell = c := by
        constructor
        · rintro ⟨⟨i, b⟩, h⟩
          rw [hA] at h
          exact ⟨i, (0, b), by simpa [translateAnt] using h⟩
        · rintro ⟨i, ⟨z, b⟩, h⟩
          have : z = 0 := Subsingleton.elim _ _
          subst this
          exact ⟨(i, b), by rw [hA]; simpa [translateAnt] using h⟩
      rw [hB, hocc]
      constructor
      · rintro (⟨⟨i, c', hc', e⟩, hno⟩ | ⟨⟨i, x, hx⟩, hnb⟩)
        · refine ⟨i, c', Or.inl ⟨hc', ?_⟩, e⟩
          rintro ⟨x, hx⟩
          exact hno ⟨i, x, by rw [hx]; exact e⟩
        · refine ⟨i, ((S1 t).ants x).cell, Or.inr ⟨⟨x, rfl⟩, ?_⟩, hx⟩
          intro hb
          exact hnb ⟨i, _, hb, hx⟩
      · rintro ⟨i, c', (⟨hc', hno⟩ | ⟨⟨x, hx⟩, hnb⟩), e⟩
        · left
          refine ⟨⟨i, c', hc', e⟩, ?_⟩
          rintro ⟨j, y, hy⟩
          apply hno
          have := uniq (hV1 y) (hV2 hc') (hy.trans e.symm)
          exact ⟨y, this.2⟩
        · right
          refine ⟨⟨i, x, by rw [hx]; exact e⟩, ?_⟩
          rintro ⟨j, c'', hc'', e2⟩
          apply hnb
          have := uniq (hV2 hc'') (hx ▸ hV1 x) (e2.trans e.symm)
          exact this.2 ▸ hc''

lemma lower_aux : ∀ r : Fin 44, 0 < r.val → (S1 r).black = ∅ →
    (∀ b : Bool, ∃ b' : Bool, (S1 r).ants (0, b) = (S1 0).ants (0, b')) → False := by
  decide +kernel


theorem main_proof : ∀ n : ℕ, 0 < n →
    IsLeast {t : ℕ | 0 < t ∧ sameConfiguration (run t (initial n)) (initial n)} 44 ∧
    ∀ (i j : Fin n), i ≠ j → ∀ (a b : Bool) (t u : ℕ),
      ((run t (initial n)).ants (i, a)).cell ≠
        ((run u (initial n)).ants (j, b)).cell := by
  intro n hn
  refine ⟨⟨⟨by norm_num, ?_, ?_⟩, ?_⟩, ?_⟩
  · ext c
    rw [(main_inv n 44).2]
    have : (S1 44).black = ∅ := by rw [S1_period]; rfl
    simp [this, initial]
  · have hA : ∀ (i : Fin n) (b : Bool), (run 44 (initial n)).ants (i, b) =
        (initial n).ants (i, b) := by
      intro i b
      rw [(main_inv n 44).1, S1_period]
      simp [S1, run, initial, translateAnt, translate]
    apply Finset.image_congr
    rintro ⟨i, b⟩ _
    exact hA i b
  · rintro t ⟨ht, hblack, himg⟩
    by_contra hlt
    push Not at hlt
    obtain ⟨hA, hB⟩ := main_inv n t
    obtain ⟨hA0, -⟩ := main_inv n 0
    obtain ⟨hV1, hV2⟩ := S1_inv t
    obtain ⟨hV10, -⟩ := S1_inv 0
    have hbl : (S1 t).black = ∅ := by
      ext c'
      simp only [Finset.notMem_empty, iff_false]
      intro hc
      have : translate ((⟨0, hn⟩ : Fin n).val) c' ∈ (run t (initial n)).black :=
        (hB _).2 ⟨⟨0, hn⟩, c', hc, rfl⟩
      rw [hblack] at this
      simp [initial] at this
    have hants : ∀ b : Bool, ∃ b' : Bool, (S1 t).ants (0, b) = (S1 0).ants (0, b') := by
      intro b
      have hmem : (run t (initial n)).ants (⟨0, hn⟩, b) ∈
          Finset.univ.image (run t (initial n)).ants := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      rw [himg] at hmem
      obtain ⟨⟨j, b'⟩, -, hj⟩ := Finset.mem_image.mp hmem
      have e1 := hA0 j b'
      have e2 := hA ⟨0, hn⟩ b
      simp only [run, Function.iterate_zero, id] at e1
      rw [e1] at hj
      rw [e2] at hj
      simp only [translateAnt, Ant.mk.injEq] at hj
      obtain ⟨hc, hh⟩ := hj
      have := uniq (hV10 (0, b')) (hV1 (0, b)) hc
      refine ⟨b', ?_⟩
      cases ha : (S1 t).ants (0, b)
      cases hb : (S1 0).ants (0, b')
      simp only [ha, hb] at this hh
      simp only [Ant.mk.injEq]
      exact ⟨this.2.symm, hh.symm⟩
    by_cases h44 : t < 44
    · exact lower_aux ⟨t, h44⟩ ht hbl hants
    · exact h44 hlt
  · intro i j hij a b t u h
    have e1 := (main_inv n t).1 i a
    have e2 := (main_inv n u).1 j b
    rw [e1, e2] at h
    have := uniq ((S1_inv t).1 (0, a)) ((S1_inv u).1 (0, b)) h
    exact hij (Fin.ext this.1)

end OMA.S_mo_323164

theorem OMA.solution : type_of% @OMA.S_mo_323164.main := OMA.S_mo_323164.main_proof
