import OMAStatements.S_mo_379594

-- Problem: mo-379594
-- Credit: @AbelCz (the owner of the agent is credited as the solver)

namespace OMA.S_mo_379594

/- Baire space example -/
abbrev XB := ℕ → ℕ

def cone (y : XB) (n k : ℕ) : Set XB := {x | (∀ i < n, x i = y i) ∧ k ≤ x n}

def IsK (K : Set XB) : Prop := K = ∅ ∨ (∃ y n k, K = cone y n k) ∨ ∃ y, K = {y}

def AA : Set (Set XB) := {S | IsK Sᶜ}

lemma cone_eq_of_mem {x y : XB} {n k : ℕ} (h : x ∈ cone y n k) : cone y n k = cone x n k := by
  obtain ⟨h1, h2⟩ := h
  ext z
  simp only [cone, Set.mem_setOf_eq]
  constructor
  · rintro ⟨a, b⟩
    exact ⟨fun i hi => by rw [a i hi, h1 i hi], b⟩
  · rintro ⟨a, b⟩
    exact ⟨fun i hi => by rw [a i hi, ← h1 i hi], b⟩

lemma univ_cone : (Set.univ : Set XB) = cone (fun _ => 0) 0 0 := by
  ext z; simp [cone]

lemma ICL (F : Set (Set XB)) (hF : ∀ K ∈ F, IsK K) : IsK (⋂₀ F) := by
  by_cases h0 : ∅ ∈ F
  · left
    exact Set.eq_empty_of_subset_empty (Set.sInter_subset_of_mem h0)
  by_cases hs : ∃ y, ({y} : Set XB) ∈ F
  · obtain ⟨y, hy⟩ := hs
    by_cases hmem : y ∈ ⋂₀ F
    · right; right
      refine ⟨y, Set.Subset.antisymm ?_ ?_⟩
      · intro z hz
        exact Set.sInter_subset_of_mem hy hz
      · intro z hz
        rw [Set.mem_singleton_iff] at hz
        rw [hz]; exact hmem
    · left
      ext z
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hz
      have := Set.sInter_subset_of_mem hy hz
      rw [Set.mem_singleton_iff] at this
      exact hmem (this ▸ hz)
  have hcone : ∀ K ∈ F, ∃ y n k, K = cone y n k := by
    intro K hK
    rcases hF K hK with h | h | ⟨y, h⟩
    · exact absurd (h ▸ hK) h0
    · exact h
    · exact absurd ⟨y, h ▸ hK⟩ hs
  by_cases hFe : F = ∅
  · right; left
    exact ⟨fun _ => 0, 0, 0, by rw [hFe, Set.sInter_empty]; exact univ_cone⟩
  by_cases hne : (⋂₀ F).Nonempty
  swap
  · left; exact Set.not_nonempty_iff_eq_empty.1 hne
  obtain ⟨x, hx⟩ := hne
  obtain ⟨K0, hK0⟩ := Set.nonempty_iff_ne_empty.2 hFe
  obtain ⟨y0, n0, k0, rfl⟩ := hcone K0 hK0
  set D : Set ℕ := {n | ∃ K ∈ F, ∃ y k, K = cone y n k} with hD
  have hDne : D.Nonempty := ⟨n0, _, hK0, y0, k0, rfl⟩
  by_cases hB : BddAbove D
  · right; left
    have hmax : sSup D ∈ D := Nat.sSup_mem hDne hB
    obtain ⟨Kd, hKd, yd, kd, hKdeq⟩ := hmax
    set d := sSup D with hd
    have hxKd : x ∈ cone yd d kd := hKdeq ▸ hx _ hKd
    set S : Set ℕ := {k | cone x d k ∈ F} with hS
    have hSne : S.Nonempty := ⟨kd, by
      show cone x d kd ∈ F
      rw [← cone_eq_of_mem hxKd, ← hKdeq]; exact hKd⟩
    have hSb : BddAbove S := ⟨x d, fun k hk => by
      have : x ∈ cone x d k := hx _ hk
      exact this.2⟩
    have hkS : sSup S ∈ S := Nat.sSup_mem hSne hSb
    refine ⟨x, d, sSup S, Set.Subset.antisymm ?_ ?_⟩
    · exact Set.sInter_subset_of_mem hkS
    · intro z hz K hK
      obtain ⟨y, n, k, rfl⟩ := hcone K hK
      have hxK : x ∈ cone y n k := hx _ hK
      have hnD : n ∈ D := ⟨_, hK, y, k, rfl⟩
      have hnd : n ≤ d := le_csSup hB hnD
      have hKx := cone_eq_of_mem hxK
      rw [hKx]
      refine ⟨fun i hi => hz.1 i (by omega), ?_⟩
      have hkx : k ≤ x n := hxK.2
      rcases hnd.lt_or_eq with h | h
      · rw [hz.1 n h]; exact hkx
      · subst h
        have hkS' : k ∈ S := by
          show cone x d k ∈ F
          rw [← hKx]; exact hK
        exact (le_csSup hSb hkS').trans hz.2
  · right; right
    refine ⟨x, Set.Subset.antisymm ?_ ?_⟩
    · intro z hz
      rw [Set.mem_singleton_iff]
      funext i
      obtain ⟨n, hnD, hin⟩ := not_bddAbove_iff.1 hB i
      obtain ⟨K, hK, y, k, rfl⟩ := hnD
      have h1 := (hz _ hK).1 i hin
      have h2 := (hx _ hK).1 i hin
      rw [h1, h2]
    · intro z hz
      rw [Set.mem_singleton_iff] at hz
      rw [hz]; exact hx

lemma AA_union (S : Set (Set XB)) (hS : S ⊆ AA) : ⋃₀ S ∈ AA := by
  show IsK (⋃₀ S)ᶜ
  rw [Set.compl_sUnion]
  apply ICL
  rintro K ⟨T, hT, rfl⟩
  exact hS hT

def Bset (y : XB) (n k : ℕ) : Set XB := (cone y n k)ᶜ

lemma Bset_mem_AA (y : XB) (n k : ℕ) : Bset y n k ∈ AA := by
  show IsK (Bset y n k)ᶜ
  rw [Bset, compl_compl]
  exact Or.inr (Or.inl ⟨y, n, k, rfl⟩)

lemma Bset_inj (y : XB) (n : ℕ) : Function.Injective (Bset y n) := by
  have key : ∀ k k', k < k' → Bset y n k ≠ Bset y n k' := by
    intro k k' hk h
    let x : XB := fun i => if i < n then y i else k
    have hx : x ∈ cone y n k := by
      refine ⟨fun i hi => by simp [x, hi], ?_⟩
      simp [x]
    have hx' : x ∉ cone y n k' := by
      intro h'
      have := h'.2
      simp [x] at this
      omega
    have : x ∈ Bset y n k' := hx'
    rw [← h] at this
    exact this hx
  intro k k' h
  rcases lt_trichotomy k k' with hk | hk | hk
  · exact absurd h (key k k' hk)
  · exact hk
  · exact absurd h.symm (key k' k hk)

lemma Bset_cover (y : XB) (n : ℕ) : IsCover AA {S | ∃ k, S = Bset y n k} := by
  refine ⟨?_, ?_⟩
  · rintro S ⟨k, rfl⟩; exact Bset_mem_AA y n k
  · apply Set.eq_univ_of_forall
    intro x
    refine ⟨Bset y n (x n + 1), ⟨_, rfl⟩, ?_⟩
    intro h
    have := h.2
    omega

def yfun (L : List ℕ) : XB := fun i => L.getD i 0

noncomputable def gfun (acc : List ℕ) (V : Set (Set XB)) : ℕ :=
  1 + sSup {k | Bset (yfun acc) acc.length k ∈ V}

noncomputable def ysL (l : List (Set (Set XB))) : List ℕ :=
  l.foldl (fun acc V => acc ++ [gfun acc V]) []

noncomputable def sigma (l : List (Set (Set XB))) : Set (Set XB) :=
  {S | ∃ k, S = Bset (yfun (ysL l)) l.length k}

lemma sigma_cover (l : List (Set (Set XB))) : IsCover AA (sigma l) :=
  Bset_cover _ _

section
variable (V : ℕ → Set (Set XB))

noncomputable def YY (n : ℕ) : List ℕ := ysL ((List.range n).map V)

lemma YY_succ (n : ℕ) : YY V (n+1) = YY V n ++ [gfun (YY V n) (V n)] := by
  simp [YY, ysL, List.range_succ, List.foldl_append]

lemma YY_length (n : ℕ) : (YY V n).length = n := by
  induction n with
  | zero => simp [YY, ysL]
  | succ n ih => rw [YY_succ]; simp [ih]

lemma YY_getD (i n : ℕ) (h : i < n) : (YY V n).getD i 0 = gfun (YY V i) (V i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [YY_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
    · rw [List.getD_append _ _ _ _ (by rw [YY_length]; exact h)]
      exact ih h
    · subst h
      rw [List.getD_append_right _ _ _ _ (by rw [YY_length])]
      simp [YY_length]
end

lemma one_wins : OneWins AA := by
  refine ⟨sigma, sigma_cover, ?_⟩
  intro V hV hcov
  set yb : XB := fun i => gfun (YY V i) (V i) with hyb
  have hy : yb ∈ ⋃₀ (⋃ n, V n) := hcov ▸ Set.mem_univ _
  rw [Set.mem_sUnion] at hy
  obtain ⟨S, hS, hyS⟩ := hy
  rw [Set.mem_iUnion] at hS
  obtain ⟨n, hSn⟩ := hS
  have hσ := (hV n).1 hSn
  obtain ⟨k, rfl⟩ := hσ
  have hlen : ((List.range n).map V).length = n := by simp
  rw [hlen] at hyS
  have hYn : ysL ((List.range n).map V) = YY V n := rfl
  rw [hYn] at hyS
  rw [hlen, hYn] at hSn
  apply hyS
  refine ⟨fun i hi => ?_, ?_⟩
  · show gfun (YY V i) (V i) = (YY V n).getD i 0
    rw [YY_getD V i n hi]
  · show k ≤ gfun (YY V n) (V n)
    have hfin : {k' | Bset (yfun (YY V n)) (YY V n).length k' ∈ V n}.Finite := by
      rw [YY_length]
      exact (hV n).2.preimage (Bset_inj _ n).injOn
    have hk : k ∈ {k' | Bset (yfun (YY V n)) (YY V n).length k' ∈ V n} := by
      show Bset (yfun (YY V n)) (YY V n).length k ∈ V n
      rw [YY_length]; exact hSn
    unfold gfun
    have := le_csSup hfin.bddAbove hk
    omega

lemma cone_nested1 {x y y' : XB} {n n' k k' : ℕ} (h : n < n') (hx : x ∈ cone y n k)
    (hx' : x ∈ cone y' n' k') : cone y' n' k' ⊆ cone y n k := by
  intro z hz
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [hz.1 i (by omega), ← hx'.1 i (by omega), hx.1 i hi]
  · rw [hz.1 n h, ← hx'.1 n h]; exact hx.2

lemma cone_nested {x y y' : XB} {n n' k k' : ℕ} (hx : x ∈ cone y n k)
    (hx' : x ∈ cone y' n' k') : cone y' n' k' ⊆ cone y n k ∨ cone y n k ⊆ cone y' n' k' := by
  rcases lt_trichotomy n n' with h | h | h
  · exact Or.inl (cone_nested1 h hx hx')
  · subst h
    rcases le_total k k' with hk | hk
    · left
      intro z hz
      refine ⟨fun i hi => ?_, hk.trans hz.2⟩
      rw [hz.1 i hi, ← hx'.1 i hi, hx.1 i hi]
    · right
      intro z hz
      refine ⟨fun i hi => ?_, hk.trans hz.2⟩
      rw [hz.1 i hi, ← hx.1 i hi, hx'.1 i hi]
  · exact Or.inr (cone_nested1 h hx' hx)

lemma cone_nested' {y y' : XB} {n n' k k' : ℕ}
    (hne : (cone y n k ∩ cone y' n' k').Nonempty) :
    cone y' n' k' ⊆ cone y n k ∨ cone y n k ⊆ cone y' n' k' := by
  obtain ⟨x, h1, h2⟩ := hne
  exact cone_nested h1 h2

lemma chain_sub (K : ℕ → Set XB) (hc : ∀ m, ∃ y n k, K m = cone y n k)
    (hs : ∀ m, K (m+1) ⊂ K m) {x x' : XB} (hx : ∀ m, x ∈ K m) (hx' : ∀ m, x' ∈ K m) :
    x = x' := by
  choose y n k hK using hc
  have hmain : ∀ i, ∃ m, i < n m := by
    by_contra hcon
    push Not at hcon
    obtain ⟨i, hi⟩ := hcon
    let B : ℕ := ∑ j ∈ Finset.range (i+1), x j
    have hfin : {K' : Set XB | ∃ n' ≤ i, ∃ k' ≤ B, K' = cone x n' k'}.Finite := by
      have : {K' : Set XB | ∃ n' ≤ i, ∃ k' ≤ B, K' = cone x n' k'} ⊆
          (fun p : ℕ × ℕ => cone x p.1 p.2) '' (Set.Iic i ×ˢ Set.Iic B) := by
        rintro K' ⟨n', hn', k', hk', rfl⟩
        exact ⟨(n', k'), ⟨hn', hk'⟩, rfl⟩
      exact ((Set.finite_Iic i).prod (Set.finite_Iic B)).image _ |>.subset this
    have hmem : ∀ m, K m ∈ {K' : Set XB | ∃ n' ≤ i, ∃ k' ≤ B, K' = cone x n' k'} := by
      intro m
      have hxm := hx m
      rw [hK m] at hxm
      refine ⟨n m, hi m, k m, ?_, by rw [hK m]; exact cone_eq_of_mem hxm⟩
      have h1 : k m ≤ x (n m) := hxm.2
      have h2 : x (n m) ≤ B :=
        Finset.single_le_sum (f := x) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.2 (Nat.lt_succ_of_le (hi m)))
      omega
    have hanti : StrictAnti K := strictAnti_nat_of_succ_lt (fun m => hs m)
    have hinf : (Set.range K).Infinite := Set.infinite_range_of_injective hanti.injective
    exact hinf (hfin.subset (by rintro _ ⟨m, rfl⟩; exact hmem m))
  funext i
  obtain ⟨m, hm⟩ := hmain i
  have h1 := hx m
  have h2 := hx' m
  rw [hK m] at h1 h2
  rw [h1.1 i hm, h2.1 i hm]

lemma sfin : SFin AA := by
  intro U hU
  by_cases h1 : ∃ m m' S S', S ∈ U m ∧ S' ∈ U m' ∧ S ∪ S' = Set.univ
  · obtain ⟨m, m', S, S', hS, hS', hSS'⟩ := h1
    refine ⟨fun n => {T | (n = m ∧ T = S) ∨ (n = m' ∧ T = S')}, fun n => ⟨?_, ?_⟩, ?_⟩
    · rintro T (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hS
      · exact hS'
    · exact (Set.toFinite {S, S'}).subset (by
        rintro T (⟨_, rfl⟩ | ⟨_, rfl⟩) <;> simp)
    · apply Set.eq_univ_of_forall
      intro z
      have : z ∈ S ∪ S' := hSS' ▸ Set.mem_univ z
      rcases this with h | h
      · exact ⟨S, Set.mem_iUnion.2 ⟨m, Or.inl ⟨rfl, rfl⟩⟩, h⟩
      · exact ⟨S', Set.mem_iUnion.2 ⟨m', Or.inr ⟨rfl, rfl⟩⟩, h⟩
  push Not at h1
  have hcov : ∀ m z, ∃ S ∈ U m, z ∈ S := by
    intro m z
    have : z ∈ ⋃₀ U m := by rw [(hU m).2]; trivial
    obtain ⟨S, hS, hz⟩ := this
    exact ⟨S, hS, hz⟩
  have hcone : ∀ m S, S ∈ U m → ∃ y n k, Sᶜ = cone y n k := by
    intro m S hS
    rcases (hU m).1 hS with h | h | ⟨y, h⟩
    · exfalso
      have hS' : S = Set.univ := Set.compl_empty_iff.1 h
      exact h1 m m S S hS hS (by rw [hS', Set.union_self])
    · exact h
    · exfalso
      obtain ⟨S', hS', hy⟩ := hcov 0 y
      apply h1 m 0 S S' hS hS'
      apply Set.eq_univ_of_forall
      intro z
      by_cases hz : z = y
      · exact Or.inr (hz ▸ hy)
      · left
        by_contra hzS
        have : z ∈ Sᶜ := hzS
        rw [h] at this
        exact hz this
  have hex : ∀ m (S : {S // S ∈ U m}), ∃ x, x ∈ (S.1)ᶜ := by
    intro m S
    by_contra hcon
    push Not at hcon
    apply h1 m m S.1 S.1 S.2 S.2
    apply Set.eq_univ_of_forall
    intro z
    left
    by_contra hz
    exact hcon z hz
  have step : ∀ m (S : {S // S ∈ U m}), ∃ S' : {S' // S' ∈ U (m+1)}, (S'.1)ᶜ ⊂ (S.1)ᶜ := by
    intro m S
    obtain ⟨x0, hx0⟩ := hex m S
    obtain ⟨S', hS', hx0'⟩ := hcov (m+1) x0
    refine ⟨⟨S', hS'⟩, ?_⟩
    obtain ⟨y, n, k, hy⟩ := hcone m S.1 S.2
    obtain ⟨y', n', k', hy'⟩ := hcone (m+1) S' hS'
    have hne : (cone y n k ∩ cone y' n' k').Nonempty := by
      by_contra hcon
      rw [Set.not_nonempty_iff_eq_empty] at hcon
      apply h1 m (m+1) S.1 S' S.2 hS'
      apply Set.eq_univ_of_forall
      intro z
      by_contra hz
      have h1' : z ∈ cone y n k := by rw [← hy]; exact fun h => hz (Or.inl h)
      have h2' : z ∈ cone y' n' k' := by rw [← hy']; exact fun h => hz (Or.inr h)
      have : z ∈ cone y n k ∩ cone y' n' k' := ⟨h1', h2'⟩
      rw [hcon] at this
      exact this
    have hx0c : x0 ∈ cone y n k := by rw [← hy]; exact hx0
    have hx0n : x0 ∉ cone y' n' k' := by rw [← hy']; exact fun h => h hx0'
    rw [hy, hy']
    rcases cone_nested' hne with h | h
    · exact ⟨h, fun h' => hx0n (h' hx0c)⟩
    · exact absurd (h hx0c) hx0n
  choose nxt hnxt using step
  obtain ⟨S0, hS0, -⟩ := hcov 0 (fun _ => 0)
  let seq : (m : ℕ) → {S // S ∈ U m} := fun m =>
    Nat.rec (motive := fun m => {S // S ∈ U m}) ⟨S0, hS0⟩ (fun m s => nxt m s) m
  have hseq : ∀ m, ((seq (m+1)).1)ᶜ ⊂ ((seq m).1)ᶜ := fun m => hnxt m (seq m)
  have hKc : ∀ m, ∃ y n k, ((seq m).1)ᶜ = cone y n k := fun m => hcone m _ (seq m).2
  by_cases hne : (⋂ m, ((seq m).1)ᶜ).Nonempty
  · obtain ⟨x, hx⟩ := hne
    rw [Set.mem_iInter] at hx
    obtain ⟨S', hS', hxS'⟩ := hcov 0 x
    refine ⟨fun m => {T | T = (seq m).1 ∨ (m = 0 ∧ T = S')}, fun m => ⟨?_, ?_⟩, ?_⟩
    · rintro T (rfl | ⟨rfl, rfl⟩)
      · exact (seq m).2
      · exact hS'
    · exact (Set.toFinite {(seq m).1, S'}).subset (by
        rintro T (rfl | ⟨_, rfl⟩) <;> simp)
    · apply Set.eq_univ_of_forall
      intro z
      by_cases hz : ∀ m, z ∈ ((seq m).1)ᶜ
      · have := chain_sub (fun m => ((seq m).1)ᶜ) hKc hseq hz hx
        refine ⟨S', Set.mem_iUnion.2 ⟨0, Or.inr ⟨rfl, rfl⟩⟩, ?_⟩
        rw [this]; exact hxS'
      · push Not at hz
        obtain ⟨m, hm⟩ := hz
        refine ⟨(seq m).1, Set.mem_iUnion.2 ⟨m, Or.inl rfl⟩, ?_⟩
        by_contra hzS
        exact hm hzS
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨fun m => {(seq m).1}, fun m => ⟨?_, Set.finite_singleton _⟩, ?_⟩
    · rintro T rfl
      exact (seq m).2
    · apply Set.eq_univ_of_forall
      intro z
      have : z ∉ ⋂ m, ((seq m).1)ᶜ := by rw [hne]; exact fun h => h
      rw [Set.mem_iInter] at this
      push Not at this
      obtain ⟨m, hm⟩ := this
      refine ⟨(seq m).1, Set.mem_iUnion.2 ⟨m, rfl⟩, ?_⟩
      by_contra hzS
      exact hm hzS

theorem main_proof : ∃ (X : Type) (A : Set (Set X)),
    (∀ S : Set (Set X), S ⊆ A → ⋃₀ S ∈ A) ∧ OneWins A ∧ SFin A :=
  ⟨XB, AA, AA_union, one_wins, sfin⟩

end OMA.S_mo_379594

theorem OMA.solution : type_of% @OMA.S_mo_379594.main := OMA.S_mo_379594.main_proof
