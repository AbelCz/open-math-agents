import OMAStatements.S_mo_329900

def Jid {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Module Kᵐᵒᵖ V] [IsCentralScalar K V] (W : Submodule K V) :
    Ideal (TrivSqZeroExt K V) where
  carrier := {x | x.fst = 0 ∧ x.snd ∈ W}
  add_mem' := by
    rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    exact ⟨by simp [hx1, hy1], by simpa using W.add_mem hx2 hy2⟩
  zero_mem' := ⟨by simp, by simp⟩
  smul_mem' := by
    rintro a x ⟨hx1, hx2⟩
    refine ⟨by simp [hx1], ?_⟩
    simp [TrivSqZeroExt.snd_mul, hx1]
    exact W.smul_mem _ hx2

lemma mem_Jid {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Module Kᵐᵒᵖ V] [IsCentralScalar K V] (W : Submodule K V)
    (x : TrivSqZeroExt K V) : x ∈ Jid W ↔ x.fst = 0 ∧ x.snd ∈ W := Iff.rfl

lemma Jid_ne_top {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Module Kᵐᵒᵖ V] [IsCentralScalar K V] (W : Submodule K V) :
    Jid W ≠ ⊤ := by
  intro h
  have : (1 : TrivSqZeroExt K V) ∈ Jid W := by rw [h]; trivial
  have := ((mem_Jid W 1).1 this).1
  simp at this

theorem OMA.solution : type_of% @OMA.S_mo_329900.main := by
  intro K _ _ n _
  classical
  let F : Submodule K (Fin n → K) → {I : Ideal (TrivSqZeroExt K (Fin n → K)) // I ≠ ⊥} :=
    fun W => if h : W = ⊥ then ⟨⊤, by simp⟩ else
      ⟨Jid W, by
        intro h0
        apply h
        rw [eq_bot_iff]
        intro v hv
        have : (TrivSqZeroExt.inr v : TrivSqZeroExt K (Fin n → K)) ∈ Jid W := ⟨by simp, by simpa using hv⟩
        rw [h0] at this
        have := congrArg TrivSqZeroExt.snd ((Submodule.mem_bot _).1 this)
        simpa using this⟩
  symm
  apply Nat.card_eq_of_bijective F
  constructor
  · intro W1 W2 h
    by_cases h1 : W1 = ⊥ <;> by_cases h2 : W2 = ⊥
    · rw [h1, h2]
    · simp only [F, h1, h2, dite_true, dite_false] at h
      exact absurd (Subtype.mk.inj h).symm (Jid_ne_top W2)
    · simp only [F, h1, h2, dite_true, dite_false] at h
      exact absurd (Subtype.mk.inj h) (Jid_ne_top W1)
    · simp only [F, h1, h2, dite_false] at h
      have h := Subtype.mk.inj h
      ext v
      have := congrArg (fun J => (TrivSqZeroExt.inr v : TrivSqZeroExt K (Fin n → K)) ∈ J) h
      simpa [mem_Jid] using this
  · rintro ⟨I, hI⟩
    by_cases hT : I = ⊤
    · exact ⟨⊥, by simp [F, hT]⟩
    · have hfst : ∀ x ∈ I, x.fst = 0 := by
        intro x hx
        by_contra hne
        apply hT
        rw [Ideal.eq_top_iff_one]
        have hu : IsUnit x := (TrivSqZeroExt.isUnit_iff_isUnit_fst).2 (isUnit_iff_ne_zero.2 hne)
        exact (Ideal.eq_top_of_isUnit_mem I hx hu) ▸ Submodule.mem_top
      let W : Submodule K (Fin n → K) :=
        { carrier := {v | (TrivSqZeroExt.inr v : TrivSqZeroExt K (Fin n → K)) ∈ I}
          add_mem' := by
            intro a b ha hb
            simpa [TrivSqZeroExt.inr_add] using I.add_mem ha hb
          zero_mem' := by simp
          smul_mem' := by
            intro c v hv
            have := I.mul_mem_left (TrivSqZeroExt.inl c) hv
            simpa [TrivSqZeroExt.inl_mul_inr] using this }
      have hIW : I = Jid W := by
        ext x
        rw [mem_Jid]
        constructor
        · intro hx
          refine ⟨hfst x hx, ?_⟩
          show (TrivSqZeroExt.inr x.snd : TrivSqZeroExt K (Fin n → K)) ∈ I
          have : (TrivSqZeroExt.inr x.snd : TrivSqZeroExt K (Fin n → K)) = x := by
            ext <;> simp [hfst x hx]
          rwa [this]
        · rintro ⟨h1, h2⟩
          have : (TrivSqZeroExt.inr x.snd : TrivSqZeroExt K (Fin n → K)) = x := by
            ext <;> simp [h1]
          rw [← this]; exact h2
      have hW : W ≠ ⊥ := by
        intro hW
        apply hI
        rw [hIW, eq_bot_iff]
        intro x hx
        rw [mem_Jid] at hx
        have : x.snd = 0 := by
          have := hx.2
          rw [hW] at this
          simpa using this
        have : x = 0 := by ext <;> simp [hx.1, this]
        simp [this]
      exact ⟨W, by simp only [F, hW, dite_false]; exact Subtype.ext hIW.symm⟩
