import OMAStatements.S_arxiv_2307_00416

-- Problem: On the stability of vanishing cycles of étale sheaves in positive characteristic
-- Upstream: formal-conjectures statements/arxiv-2307.00416.lean:0 (declaration OMA.S_arxiv_2307_00416.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_arxiv_2307_00416 in
lemma OMA.thickness_spec {R : Type*} [CommRing R] [IsNoetherianRing R] (I : Ideal R) :
    I.radical ^ thickness I ≤ I := by
  classical
  unfold thickness
  exact Nat.find_spec (I.exists_radical_pow_le_of_fg I.radical.fg_of_isNoetherianRing)

open OMA.S_arxiv_2307_00416 in
lemma OMA.thickness_le {R : Type*} [CommRing R] [IsNoetherianRing R] (I : Ideal R) (n : ℕ)
    (h : I.radical ^ n ≤ I) : thickness I ≤ n := by
  classical
  unfold thickness
  exact Nat.find_min' _ h

open OMA.S_arxiv_2307_00416 in
lemma OMA.local_le {R : Type*} [CommRing R] [IsNoetherianRing R] (I : Ideal R)
    (P : {P : Ideal R // P.IsMaximal}) : localThickness I P ≤ thickness I := by
  let _ : P.val.IsPrime := P.property.isPrime
  unfold localThickness
  apply OMA.thickness_le
  rw [← IsLocalization.map_radical P.val.primeCompl, ← Ideal.map_pow]
  exact Ideal.map_mono (OMA.thickness_spec I)

open OMA.S_arxiv_2307_00416 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2307_00416.main := by
  intro R _ _ I
  have hb : BddAbove (Set.range fun P : {P : Ideal R // P.IsMaximal} => localThickness I P) :=
    ⟨thickness I, by rintro _ ⟨P, rfl⟩; exact OMA.local_le I P⟩
  apply le_antisymm
  · apply OMA.thickness_le
    apply Ideal.le_of_localization_maximal
    intro P hP
    have hP' : P.IsPrime := hP.isPrime
    have h1 : localThickness I ⟨P, hP⟩ ≤ ⨆ P : {P : Ideal R // P.IsMaximal}, localThickness I P :=
      le_ciSup hb ⟨P, hP⟩
    have h2 := OMA.thickness_spec (I.map (algebraMap R (Localization.AtPrime P)))
    rw [Ideal.map_pow, IsLocalization.map_radical P.primeCompl]
    refine le_trans (Ideal.pow_le_pow_right h1) ?_
    exact h2
  · rcases isEmpty_or_nonempty {P : Ideal R // P.IsMaximal} with he | hne
    · simp
    · exact ciSup_le fun P => OMA.local_le I P
