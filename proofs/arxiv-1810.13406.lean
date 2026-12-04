import OMAStatements.S_arxiv_1810_13406
import Mathlib

-- Credit: @AbelCz
theorem prodSplit {E V : Type} [DecidableEq E] (label : E → V) (A B : Finset E) (h : Disjoint A B) :
    OMA.S_arxiv_1810_13406.edgeProduct label (A ∪ B) =
      OMA.S_arxiv_1810_13406.edgeProduct label A * OMA.S_arxiv_1810_13406.edgeProduct label B := by
  unfold OMA.S_arxiv_1810_13406.edgeProduct
  exact Finset.prod_union h

open OMA.S_arxiv_1810_13406 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1810_13406.main := by
  intro E V edges src dst label n h
  classical
  set I := vertexIdeal edges src dst label n with hI
  let cut : ℕ → Finset E := fun k => edges.filter (fun e => src e < k ∧ k ≤ dst e)
  have step : ∀ k, 1 ≤ k → k ≤ n →
      Ideal.Quotient.mk I (edgeProduct label (cut k)) = Ideal.Quotient.mk I (edgeProduct label (cut (k + 1))) := by
    intro k hk1 hkn
    let R : Finset E := edges.filter (fun e => src e < k ∧ k < dst e)
    have h1 : cut k = R ∪ incoming edges dst k := by
      ext e
      simp only [cut, R, incoming, Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨he, h1, h2⟩
        by_cases hd : dst e = k
        · exact Or.inr ⟨he, hd⟩
        · exact Or.inl ⟨he, h1, by omega⟩
      · rintro (⟨he, h1, h2⟩ | ⟨he, hd⟩)
        · exact ⟨he, h1, by omega⟩
        · exact ⟨he, by have := (h e he).1; omega, by omega⟩
    have h2 : cut (k + 1) = R ∪ outgoing edges src k := by
      ext e
      simp only [cut, R, outgoing, Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨he, h1, h2⟩
        by_cases hs : src e = k
        · exact Or.inr ⟨he, hs⟩
        · exact Or.inl ⟨he, by omega, by omega⟩
      · rintro (⟨he, h1, h2⟩ | ⟨he, hs⟩)
        · exact ⟨he, by omega, by omega⟩
        · exact ⟨he, by omega, by have := (h e he).1; omega⟩
    have d1 : Disjoint R (incoming edges dst k) := by
      rw [Finset.disjoint_left]
      intro e he he'
      simp only [R, incoming, Finset.mem_filter] at he he'
      omega
    have d2 : Disjoint R (outgoing edges src k) := by
      rw [Finset.disjoint_left]
      intro e he he'
      simp only [R, outgoing, Finset.mem_filter] at he he'
      omega
    have hmem : edgeProduct label (incoming edges dst k) - edgeProduct label (outgoing edges src k) ∈ I :=
      Ideal.subset_span ⟨k, hk1, hkn, rfl⟩
    have : Ideal.Quotient.mk I (edgeProduct label (incoming edges dst k)) =
        Ideal.Quotient.mk I (edgeProduct label (outgoing edges src k)) :=
      Ideal.Quotient.eq.2 hmem
    rw [h1, h2, prodSplit label _ _ d1, prodSplit label _ _ d2, map_mul, map_mul, this]
  have chain : ∀ k, 1 ≤ k → k ≤ n + 1 →
      Ideal.Quotient.mk I (edgeProduct label (cut 1)) = Ideal.Quotient.mk I (edgeProduct label (cut k)) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => intro _; rfl
    | succ k hk ih =>
      intro hk2
      rw [ih (by omega), step k hk (by omega)]
  have e1 : outgoing edges src 0 = cut 1 := by
    ext e
    simp only [outgoing, cut, Finset.mem_filter]
    constructor
    · rintro ⟨he, hs⟩; exact ⟨he, by omega, by have := (h e he).1; omega⟩
    · rintro ⟨he, hs, _⟩; exact ⟨he, by omega⟩
  have e2 : incoming edges dst (n + 1) = cut (n + 1) := by
    ext e
    simp only [incoming, cut, Finset.mem_filter]
    constructor
    · rintro ⟨he, hs⟩; exact ⟨he, by have := (h e he).1; omega, by omega⟩
    · rintro ⟨he, _, hs⟩; exact ⟨he, by have := (h e he).2; omega⟩
  rw [e1, e2]
  exact chain (n + 1) (by omega) le_rfl
