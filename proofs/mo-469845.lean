import OMAStatements.S_mo_469845

-- Problem: graphs which have polynomial bounded number of cycles
-- Upstream: formal-conjectures statements/mo-469845.lean:0 (declaration OMA.S_mo_469845.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.


open OMA.S_mo_469845

lemma son44_support {V : Type} {n : ℕ} (G : SimpleGraph V) {x y : V ⊕ Fin n}
    (p : (G.map Function.Embedding.inl).Walk x y) (hx : ∃ a, x = Sum.inl a) :
    ∀ z ∈ p.support, ∃ a, z = Sum.inl a := by
  induction p with
  | nil => intro z hz; simp at hz; subst hz; exact hx
  | cons h p ih =>
    intro z hz
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    obtain ⟨a, b, _, hab, hab'⟩ := SimpleGraph.map_adj _ _ _ _ |>.mp h
    rcases hz with rfl | hz
    · exact hx
    · exact ih ⟨b, hab'.symm⟩ z hz

lemma son44_start {V : Type} {n : ℕ} (G : SimpleGraph V) {x : V ⊕ Fin n}
    (p : (G.map Function.Embedding.inl).Walk x x) (hp : p.IsCycle) : ∃ a, x = Sum.inl a := by
  cases p with
  | nil => exact absurd hp (by simp)
  | cons h p =>
    obtain ⟨a, b, _, hab, _⟩ := SimpleGraph.map_adj _ _ _ _ |>.mp h
    exact ⟨a, hab.symm⟩

theorem OMA.solution : type_of% @OMA.S_mo_469845.main := by
  intro V _ _ G
  classical
  have hfin : {l : List V | l.length ≤ Fintype.card V + 1}.Finite := List.finite_length_le V _
  set n : ℕ := hfin.toFinset.card with hn
  refine ⟨n, G.map Function.Embedding.inl, ⟨SimpleGraph.Embedding.map Function.Embedding.inl G⟩, ?_⟩
  rw [Fintype.card_sum, Fintype.card_fin]
  have hinj : Function.Injective (fun c : RootedCycles (G.map (Function.Embedding.inl : V ↪ V ⊕ Fin n)) =>
      c.2.1.support.filterMap Sum.getLeft?) := by
    rintro ⟨v, w, hw⟩ ⟨v', w', hw'⟩ h
    simp only at h
    have hall := son44_support G w (son44_start G w hw)
    have hall' := son44_support G w' (son44_start G w' hw')
    have key : ∀ l : List (V ⊕ Fin n), (∀ z ∈ l, ∃ a, z = Sum.inl a) →
        (l.filterMap Sum.getLeft?).map Sum.inl = l := by
      intro l hl
      induction l with
      | nil => simp
      | cons z l ih =>
        obtain ⟨a, rfl⟩ := hl z List.mem_cons_self
        simp only [List.filterMap_cons, Sum.getLeft?_inl, List.map_cons]
        rw [ih (fun z hz => hl z (List.mem_cons_of_mem _ hz))]
    have hs : w.support = w'.support := by
      rw [← key _ hall, ← key _ hall', h]
    have hv : v = v' := by
      have h1 := w.support_eq_cons
      have h2 := w'.support_eq_cons
      rw [hs] at h1
      rw [h1] at h2
      exact (List.cons.inj h2).1
    subst hv
    have : w = w' := SimpleGraph.Walk.ext_support hs
    subst this
    rfl
  have hkey : ∀ l : List (V ⊕ Fin n), (∀ z ∈ l, ∃ a, z = Sum.inl a) →
      (l.filterMap Sum.getLeft?).map Sum.inl = l := by
    intro l hl
    induction l with
    | nil => simp
    | cons z l ih =>
      obtain ⟨a, rfl⟩ := hl z List.mem_cons_self
      simp only [List.filterMap_cons, Sum.getLeft?_inl, List.map_cons]
      rw [ih (fun z hz => hl z (List.mem_cons_of_mem _ hz))]
  have hmem : ∀ c : RootedCycles (G.map (Function.Embedding.inl : V ↪ V ⊕ Fin n)),
      c.2.1.support.filterMap Sum.getLeft? ∈ hfin.toFinset := by
    rintro ⟨v, w, hw⟩
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    have hall := son44_support G w (son44_start G w hw)
    have htail : ∀ z ∈ w.support.tail, ∃ a, z = Sum.inl a :=
      fun z hz => hall z (List.mem_of_mem_tail hz)
    have hl : (w.support.tail.filterMap Sum.getLeft?).length ≤ Fintype.card V := by
      apply List.Nodup.length_le_card
      have := hw.support_nodup
      rw [← hkey _ htail] at this
      exact List.Nodup.of_map _ this
    have hlen : w.support.tail.length = (w.support.tail.filterMap Sum.getLeft?).length := by
      have := congrArg List.length (hkey _ htail)
      simpa using this.symm
    have hsl : (w.support.filterMap Sum.getLeft?).length = w.support.length := by
      have := congrArg List.length (hkey _ hall)
      simpa using this
    have h1 := w.support_eq_cons
    have : w.support.length = w.support.tail.length + 1 := by
      conv_lhs => rw [h1]
      simp
    omega
  have := Nat.card_le_card_of_injective
    (fun c : RootedCycles (G.map (Function.Embedding.inl : V ↪ V ⊕ Fin n)) =>
      (⟨c.2.1.support.filterMap Sum.getLeft?, hmem c⟩ : hfin.toFinset))
    (fun a b h => hinj (by simpa using congrArg Subtype.val h))
  rw [Nat.card_eq_fintype_card (α := hfin.toFinset), Fintype.card_coe] at this
  omega
