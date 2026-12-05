import OMAStatements.S_mo_419963

open TrivSqZeroExt OMA.S_mo_419963

lemma memU {k : Type*} [Field k] (x : A k) :
    x ∈ U k ↔ x.fst = 0 ∧ x.snd.2 = 0 := by
  unfold U
  rw [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨r, rfl⟩
    simp [u]
  · rintro ⟨h1, h2⟩
    refine ⟨inl x.snd.1, ?_⟩
    apply TrivSqZeroExt.ext <;> simp [u, h1]
    exact Prod.ext (by simp) (by simpa using h2.symm)

lemma memV {k : Type*} [Field k] (x : A k) :
    x ∈ V k ↔ x.fst = 0 ∧ x.snd.1 = 0 := by
  unfold V
  rw [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨r, rfl⟩
    simp [v]
  · rintro ⟨h1, h2⟩
    refine ⟨inl x.snd.2, ?_⟩
    apply TrivSqZeroExt.ext <;> simp [v, h1]
    exact Prod.ext (by simpa using h2.symm) (by simp)

lemma atomU {k : Type*} [Field k] : IsAtom (U k) := by
  refine ⟨?_, fun J hJ => ?_⟩
  · intro h
    have : u k ∈ U k := Ideal.subset_span rfl
    rw [h] at this
    have h1 := congrArg (fun x : A k => x.snd.1) ((Ideal.mem_bot).1 this)
    simp [u] at h1
  · by_contra hne
    obtain ⟨x, hxJ, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hxU : x ∈ U k := hJ.le hxJ
    rw [memU] at hxU
    have hc : x.snd.1 ≠ 0 := by
      intro h
      apply hx0
      apply TrivSqZeroExt.ext <;> simp [hxU.1]
      exact Prod.ext (by simpa using h) (by simpa using hxU.2)
    have : u k ∈ J := by
      have := J.mul_mem_left (inl (x.snd.1)⁻¹) hxJ
      convert this using 1
      apply TrivSqZeroExt.ext <;> simp [u, hxU.1]
      exact Prod.ext (by simp [inv_mul_cancel₀ hc]) (by simp [hxU.2])
    have h2 : U k ≤ J := Ideal.span_le.2 (by simpa using this)
    exact absurd (lt_of_lt_of_le hJ h2) (lt_irrefl _)

lemma atomV {k : Type*} [Field k] : IsAtom (V k) := by
  refine ⟨?_, fun J hJ => ?_⟩
  · intro h
    have : v k ∈ V k := Ideal.subset_span rfl
    rw [h] at this
    have h1 := congrArg (fun x : A k => x.snd.2) ((Ideal.mem_bot).1 this)
    simp [v] at h1
  · by_contra hne
    obtain ⟨x, hxJ, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hxU : x ∈ V k := hJ.le hxJ
    rw [memV] at hxU
    have hc : x.snd.2 ≠ 0 := by
      intro h
      apply hx0
      apply TrivSqZeroExt.ext <;> simp [hxU.1]
      exact Prod.ext (by simpa using hxU.2) (by simpa using h)
    have : v k ∈ J := by
      have := J.mul_mem_left (inl (x.snd.2)⁻¹) hxJ
      convert this using 1
      apply TrivSqZeroExt.ext <;> simp [v, hxU.1]
      exact Prod.ext (by simp [hxU.2]) (by simp [inv_mul_cancel₀ hc])
    have h2 : V k ≤ J := Ideal.span_le.2 (by simpa using this)
    exact absurd (lt_of_lt_of_le hJ h2) (lt_irrefl _)

theorem OMA.solution : type_of% @OMA.S_mo_419963.main := by
  intro k _
  refine ⟨atomU, atomV, ?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro x hU hV
    rw [memU] at hU
    rw [memV] at hV
    apply TrivSqZeroExt.ext
    · simpa using hU.1
    · exact Prod.ext hV.2 hU.2
  · rintro ⟨e, he, himg⟩
    have hf : e.fst * e.fst = e.fst := by
      have := congrArg TrivSqZeroExt.fst he.eq
      simpa using this
    have hs : e.fst • e.snd + e.fst • e.snd = e.snd := by
      have := congrArg TrivSqZeroExt.snd he.eq
      simpa using this
    have hu : u k ∈ ((U k ⊔ V k : Ideal (A k)) : Set (A k)) := by
      exact (le_sup_left : U k ≤ U k ⊔ V k) (Ideal.subset_span rfl)
    have hv : v k ∈ ((U k ⊔ V k : Ideal (A k)) : Set (A k)) := by
      exact (le_sup_right : V k ≤ U k ⊔ V k) (Ideal.subset_span rfl)
    have hu' : u k ∈ (fun x : A k => x * e) '' ((U k ⊔ V k : Ideal (A k)) : Set (A k)) := by
      rw [himg]; exact Ideal.subset_span rfl
    have hfe : e.fst = 0 ∨ e.fst = 1 := by
      have : e.fst * (e.fst - 1) = 0 := by rw [mul_sub, hf]; ring
      rcases mul_eq_zero.1 this with h | h
      · exact Or.inl h
      · exact Or.inr (by linear_combination h)
    rcases hfe with h | h
    · have hm : e.snd = 0 := by simpa [h] using hs.symm
      have he0 : e = 0 := by apply TrivSqZeroExt.ext <;> simp [h, hm]
      obtain ⟨x, _, hx⟩ := hu'
      simp only [he0, mul_zero] at hx
      have h1 := congrArg (fun x : A k => x.snd.1) hx
      simp [u] at h1
    · have hm : e.snd = 0 := by
        have : e.snd + e.snd = e.snd := by simpa [h] using hs
        simpa using this
      have he1 : e = 1 := by apply TrivSqZeroExt.ext <;> simp [h, hm]
      have hv' : v k ∈ (U k : Set (A k)) := by
        rw [← himg]; exact ⟨v k, hv, by simp [he1]⟩
      have := (memU (v k)).1 hv'
      simp [v] at this
