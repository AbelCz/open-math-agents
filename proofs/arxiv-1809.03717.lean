import OMAStatements.S_arxiv_1809_03717

open Set Function

namespace Son69

variable {X : Type*} [TopologicalSpace X]

def orb (f : X → X) (x : X) : Set X := closure (range fun n : ℕ => f^[n] x)

lemma orb_inv {f : X → X} (hf : Continuous f) (x : X) : f '' orb f x ⊆ orb f x := by
  unfold orb
  refine (image_closure_subset_closure_image hf).trans (closure_mono ?_)
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
  exact ⟨n + 1, iterate_succ_apply' f n x⟩

lemma orb_sub {f : X → X} {M : Set X} (hM : IsClosed M) (hfM : f '' M ⊆ M) {x : X}
    (hx : x ∈ M) : orb f x ⊆ M := by
  apply closure_minimal _ hM
  rintro _ ⟨n, rfl⟩
  show f^[n] x ∈ M
  induction n with
  | zero => simpa using hx
  | succ n ih => rw [iterate_succ_apply']; exact hfM ⟨_, ih, rfl⟩

lemma mem_orb_self (f : X → X) (x : X) : x ∈ orb f x := subset_closure ⟨0, rfl⟩

lemma exists_minimal [CompactSpace X] {f : X → X} {K : Set X} (hK : IsClosed K)
    (hne : K.Nonempty) (hKf : f '' K ⊆ K) :
    ∃ M : Set X, M ⊆ K ∧ M.Nonempty ∧ IsClosed M ∧ f '' M ⊆ M ∧
      ∀ N : Set X, N ⊆ M → N.Nonempty → IsClosed N → f '' N ⊆ N → M ⊆ N := by
  have H : ∀ c ⊆ {C : Set X | C.Nonempty ∧ IsClosed C ∧ f '' C ⊆ C},
      IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ lb ∈ {C : Set X | C.Nonempty ∧ IsClosed C ∧ f '' C ⊆ C}, ∀ s ∈ c, lb ⊆ s := by
    intro c hcS hc hcne
    have hdir : DirectedOn (· ⊇ ·) c := by
      intro a ha b hb
      rcases hc.total ha hb with h | h
      · exact ⟨a, ha, subset_rfl, h⟩
      · exact ⟨b, hb, h, subset_rfl⟩
    haveI : Nonempty c := hcne.to_subtype
    refine ⟨⋂₀ c, ⟨?_, ?_, ?_⟩, fun s hs => sInter_subset_of_mem hs⟩
    · exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed hdir
        (fun U hU => (hcS hU).1) (fun U hU => (hcS hU).2.1.isCompact) (fun U hU => (hcS hU).2.1)
    · exact isClosed_sInter fun U hU => (hcS hU).2.1
    · rintro _ ⟨x, hx, rfl⟩ s hs
      exact (hcS hs).2.2 ⟨x, hx s hs, rfl⟩
  obtain ⟨m, hmK, hm⟩ := zorn_superset_nonempty
    {C : Set X | C.Nonempty ∧ IsClosed C ∧ f '' C ⊆ C} H K ⟨hne, hK, hKf⟩
  exact ⟨m, hmK, hm.1.1, hm.1.2.1, hm.1.2.2,
    fun N hN hn hc hf => hm.2 ⟨hn, hc, hf⟩ hN⟩

lemma minimal_orb {f : X → X} (hf : Continuous f) {M : Set X} (hM : IsClosed M)
    (hfM : f '' M ⊆ M)
    (hmin : ∀ N : Set X, N ⊆ M → N.Nonempty → IsClosed N → f '' N ⊆ N → M ⊆ N)
    {x : X} (hx : x ∈ M) : orb f x = M :=
  Subset.antisymm (orb_sub hM hfM hx)
    (hmin _ (orb_sub hM hfM hx) ⟨x, mem_orb_self f x⟩ isClosed_closure (orb_inv hf x))

lemma lift [CompactSpace X] [T2Space X] {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {f : X → X} {g : Y → Y} (hf : Continuous f) (hg : Continuous g) (φ : X → Y)
    (hφ : Continuous φ) (hs : Surjective φ) (hc : ∀ x, φ (f x) = g (φ x)) (y : Y)
    (hy : ∀ z ∈ orb g y, orb g z = orb g y) :
    ∃ x, φ x = y ∧ (∀ z ∈ orb f x, orb f z = orb f x) ∧
      (Countable X → Injective f → ∃ n, 0 < n ∧ f^[n] x = x) := by
  have hK : IsClosed (φ ⁻¹' orb g y) := isClosed_closure.preimage hφ
  obtain ⟨x0, hx0⟩ := hs y
  obtain ⟨M, hMK, hMne, hMc, hMf, hmin⟩ := exists_minimal (f := f) hK
    ⟨x0, by rw [mem_preimage, hx0]; exact mem_orb_self g y⟩
    (by
      rintro _ ⟨a, ha, rfl⟩
      show φ (f a) ∈ orb g y
      rw [hc]; exact orb_inv hg y ⟨φ a, ha, rfl⟩)
  have hImc : IsClosed (φ '' M) := (hMc.isCompact.image hφ).isClosed
  have hImf : g '' (φ '' M) ⊆ φ '' M := by
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨f a, hMf ⟨a, ha, rfl⟩, hc a⟩
  have hyM : y ∈ φ '' M := by
    obtain ⟨a, ha⟩ := hMne
    have h1 : φ a ∈ orb g y := hMK ha
    have h2 := hy _ h1
    have h3 : y ∈ orb g (φ a) := by rw [h2]; exact mem_orb_self g y
    exact orb_sub hImc hImf ⟨a, ha, rfl⟩ h3
  obtain ⟨x, hxM, hxy⟩ := hyM
  refine ⟨x, hxy, ?_, ?_⟩
  · intro z hz
    have hzM : z ∈ M := orb_sub hMc hMf hxM hz
    rw [minimal_orb hf hMc hMf hmin hzM, minimal_orb hf hMc hMf hmin hxM]
  · intro hcount hinj
    haveI : CompactSpace M := isCompact_iff_compactSpace.1 hMc.isCompact
    haveI : Nonempty M := hMne.to_subtype
    obtain ⟨m, hm⟩ := nonempty_interior_of_iUnion_of_closed
      (f := fun m : M => ({m} : Set M)) (fun m => isClosed_singleton)
      (by ext w; simp)
    obtain ⟨q, hq⟩ := hm
    have hqm' : q ∈ ({m} : Set M) := interior_subset hq
    have hqm : q = m := hqm'
    subst hqm
    have hopen : IsOpen ({q} : Set M) := by
      have : interior ({q} : Set M) = {q} :=
        Subset.antisymm interior_subset (by simpa using hq)
      rw [← this]; exact isOpen_interior
    obtain ⟨t, htopen, ht⟩ := isOpen_induced_iff.1 hopen
    have htM : ∀ w ∈ M, w ∈ t → w = q.1 := by
      intro w hw hwt
      have : (⟨w, hw⟩ : M) ∈ Subtype.val ⁻¹' t := hwt
      rw [ht] at this
      exact congrArg Subtype.val this
    have hqt : q.1 ∈ t := by
      have : q ∈ Subtype.val ⁻¹' t := by rw [ht]; rfl
      exact this
    have hqorb : q.1 ∈ orb f x := by rw [minimal_orb hf hMc hMf hmin hxM]; exact q.2
    obtain ⟨_, ht1, ⟨n0, rfl⟩⟩ := mem_closure_iff.1 hqorb t htopen hqt
    have hn0 : f^[n0] x = q.1 := by
      apply htM _ _ ht1
      have hh : orb f x = M := minimal_orb hf hMc hMf hmin hxM
      have : f^[n0] x ∈ orb f x := subset_closure ⟨n0, rfl⟩
      rwa [hh] at this
    have hfq : f q.1 ∈ M := hMf ⟨_, q.2, rfl⟩
    have hqorb2 : q.1 ∈ orb f (f q.1) := by
      rw [minimal_orb hf hMc hMf hmin hfq]; exact q.2
    obtain ⟨_, ht2, ⟨k, rfl⟩⟩ := mem_closure_iff.1 hqorb2 t htopen hqt
    have hk : f^[k + 1] q.1 = q.1 := by
      rw [iterate_succ_apply]
      apply htM _ _ ht2
      have hh : orb f (f q.1) = M := minimal_orb hf hMc hMf hmin hfq
      have : f^[k] (f q.1) ∈ orb f (f q.1) := subset_closure ⟨k, rfl⟩
      rwa [hh] at this
    refine ⟨k + 1, Nat.succ_pos _, ?_⟩
    apply (hinj.iterate n0)
    calc f^[n0] (f^[k + 1] x) = f^[n0 + (k + 1)] x := (iterate_add_apply f n0 (k + 1) x).symm
      _ = f^[(k + 1) + n0] x := by rw [add_comm]
      _ = f^[k + 1] (f^[n0] x) := iterate_add_apply f (k + 1) n0 x
      _ = f^[n0] x := by rw [hn0, hk]

end Son69

open OMA.S_arxiv_1809_03717 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1809_03717.main := by
  intro d A B _ _ _ _ _ _ X Y hXc hYc hX hY φ hφ hsurj hsc v y hy
  haveI : CompactSpace X := isCompact_iff_compactSpace.1 hXc.isCompact
  haveI : CompactSpace Y := isCompact_iff_compactSpace.1 hYc.isCompact
  have hcont : ∀ (Z : Set ((Fin d → ℤ) → A)) (hZ : ∀ v, MapsTo (shift v) Z Z),
      Continuous (shiftOn Z hZ v) := by
    intro Z hZ
    refine Continuous.subtype_mk (continuous_pi fun p => ?_) _
    exact (continuous_apply (p + v)).comp continuous_subtype_val
  have hcontB : Continuous (shiftOn Y hY v) := by
    refine Continuous.subtype_mk (continuous_pi fun p => ?_) _
    exact (continuous_apply (p + v)).comp continuous_subtype_val
  have hinj : Injective (shiftOn X hX v) := by
    intro a b hab
    apply Subtype.ext
    funext p
    have := congr_fun (congrArg Subtype.val hab) (p - v)
    simpa [shiftOn, shift] using this
  obtain ⟨x, hx1, hx2, hx3⟩ := Son69.lift (hcont X hX) hcontB φ hφ hsurj (hsc v) y hy
  exact ⟨x, hx1, hx2, fun h => hx3 h.to_subtype hinj⟩
