import OMAStatements.S_mo_136499

-- Problem: Partial sums of partitions
-- Upstream: formal-conjectures statements/mo-136499.lean:0 (declaration OMA.S_mo_136499.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)

open OMA.S_mo_136499 Equiv.Perm Finset

namespace SON

noncomputable def ext (n : ℕ) (σ : Equiv.Perm (Fin n)) : Nat.Partition n where
  parts := σ.cycleType + Multiset.replicate (n - σ.cycleType.sum) 1
  parts_pos := by
    intro k hk
    rcases Multiset.mem_add.1 hk with h | h
    · exact lt_of_lt_of_le (by norm_num) (Equiv.Perm.two_le_of_mem_cycleType h)
    · rw [Multiset.eq_of_mem_replicate h]; norm_num
  parts_sum := by
    have := Equiv.Perm.sum_cycleType_le σ
    simp only [Fintype.card_fin] at this
    simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
    omega

lemma filter_ext (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (ext n σ).parts.filter (fun k => 2 ≤ k) = σ.cycleType := by
  simp only [ext]
  rw [Multiset.filter_add, Multiset.filter_eq_self.2 fun _ => Equiv.Perm.two_le_of_mem_cycleType,
    Multiset.filter_eq_nil.2 fun a h => ?_, add_zero]
  rw [Multiset.eq_of_mem_replicate h]; decide

/-- every partition is an extended cycle type of a multiset m with parts ≥ 2 -/
lemma parts_eq (n : ℕ) (p : Nat.Partition n) :
    p.parts = p.parts.filter (fun k => 2 ≤ k) +
      Multiset.replicate (n - (p.parts.filter (fun k => 2 ≤ k)).sum) 1 := by
  set m := p.parts.filter (fun k => 2 ≤ k) with hm
  have h1 : p.parts.filter (fun k => ¬ 2 ≤ k) = Multiset.replicate (p.parts.filter (fun k => ¬ 2 ≤ k)).card 1 := by
    apply Multiset.eq_replicate_card.2
    intro k hk
    rw [Multiset.mem_filter] at hk
    have := p.parts_pos hk.1
    omega
  have h2 : p.parts = m + p.parts.filter (fun k => ¬ 2 ≤ k) := (Multiset.filter_add_not _ _).symm
  have h3 : p.parts.sum = m.sum + (p.parts.filter (fun k => ¬ 2 ≤ k)).card := by
    conv_lhs => rw [h2, h1]
    simp
  have h4 : (p.parts.filter (fun k => ¬ 2 ≤ k)).card = n - m.sum := by
    have := p.parts_sum; omega
  rw [h4] at h1
  rw [← h1]; exact h2

end SON

namespace SON

def z {n : ℕ} (p : Nat.Partition n) : ℕ :=
  ∏ k ∈ p.parts.toFinset, k ^ p.parts.count k * (p.parts.count k).factorial

lemma z_eq (m : Multiset ℕ) (hm : ∀ a ∈ m, 2 ≤ a) (j : ℕ) :
    ∏ k ∈ (m + Multiset.replicate j 1).toFinset,
        k ^ (m + Multiset.replicate j 1).count k * ((m + Multiset.replicate j 1).count k).factorial
      = j.factorial * m.prod * ∏ k ∈ m.toFinset, (m.count k).factorial := by
  set P := m + Multiset.replicate j 1 with hP
  have h1 : (1:ℕ) ∉ m.toFinset := by
    intro h; have := hm 1 (Multiset.mem_toFinset.1 h); omega
  have hcnt : ∀ k, k ≠ 1 → P.count k = m.count k := by
    intro k hk
    simp [hP, Multiset.count_add, Multiset.count_replicate, Ne.symm hk]
  have hc1 : P.count 1 = j := by
    have : m.count 1 = 0 := Multiset.count_eq_zero.2 (fun h => by have := hm 1 h; omega)
    rw [hP, Multiset.count_add, Multiset.count_replicate_self, this, zero_add]
  have hsub : P.toFinset ⊆ insert 1 m.toFinset := by
    intro k hk
    rw [Multiset.mem_toFinset, hP, Multiset.mem_add] at hk
    rw [Finset.mem_insert, Multiset.mem_toFinset]
    rcases hk with h | h
    · exact Or.inr h
    · exact Or.inl (Multiset.eq_of_mem_replicate h)
  rw [Finset.prod_subset hsub (fun k _ hk => by
    have : P.count k = 0 := Multiset.count_eq_zero.2 (fun h => hk (Multiset.mem_toFinset.2 h))
    simp [this])]
  rw [Finset.prod_insert h1, hc1]
  have hprod : ∏ k ∈ m.toFinset, k ^ P.count k * (P.count k).factorial
      = (∏ k ∈ m.toFinset, k ^ m.count k) * ∏ k ∈ m.toFinset, (m.count k).factorial := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro k hk
    have : k ≠ 1 := fun h => h1 (h ▸ hk)
    rw [hcnt k this]
  rw [hprod, ← Finset.prod_multiset_count m]
  simp only [one_pow, one_mul]
  ring

end SON

namespace SON

lemma fiber_card (n : ℕ) (p : Nat.Partition n) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ext n σ = p)).card * z p = n.factorial := by
  set m := p.parts.filter (fun k => 2 ≤ k) with hm
  have hmge : ∀ a ∈ m, 2 ≤ a := fun a ha => (Multiset.mem_filter.1 ha).2
  have hpe := parts_eq n p
  have hsum : m.sum ≤ n := by
    have := p.parts_sum
    have h2 : p.parts = m + p.parts.filter (fun k => ¬ 2 ≤ k) := (Multiset.filter_add_not _ _).symm
    rw [h2] at this; simp at this; omega
  have hset : (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ext n σ = p))
      = Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.cycleType = m) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      rw [← filter_ext n σ, h]
    · intro h
      apply Nat.Partition.ext
      simp only [ext]
      rw [h]; exact hpe.symm
  rw [hset]
  have := Equiv.Perm.card_of_cycleType_mul_eq (α := Fin n) m
  simp only [Fintype.card_fin] at this
  rw [if_pos ⟨hsum, hmge⟩] at this
  have hz : z p = (n - m.sum).factorial * m.prod * ∏ k ∈ m.toFinset, (m.count k).factorial := by
    unfold z
    conv_lhs => rw [hpe]
    exact z_eq m hmge _
  rw [hz]; exact this

end SON

namespace SON

lemma le_map_exists {α β : Type*} [DecidableEq β] (f : α → β) :
    ∀ (A : Multiset β) (X : Multiset α), A ≤ X.map f → ∃ S ≤ X, S.map f = A := by
  intro A
  induction A using Multiset.induction_on with
  | empty => intro X _; exact ⟨0, Multiset.zero_le _, by simp⟩
  | cons a A ih =>
    intro X h
    have ha : a ∈ X.map f := Multiset.mem_of_le h (Multiset.mem_cons_self _ _)
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 ha
    obtain ⟨X', rfl⟩ := Multiset.exists_cons_of_mem hx
    rw [Multiset.map_cons, Multiset.cons_le_cons_iff] at h
    obtain ⟨S, hS, hSA⟩ := ih X' h
    exact ⟨x ::ₘ S, Multiset.cons_le_cons _ hS, by simp [hSA]⟩

lemma supp_inv {n : ℕ} (σ c : Equiv.Perm (Fin n)) (hc : c ∈ σ.cycleFactorsFinset) (x : Fin n)
    (hx : x ∈ c.support) : σ x ∈ c.support := by
  have := (Equiv.Perm.mem_cycleFactorsFinset_iff.1 hc).2 x hx
  rw [← this]
  exact Equiv.Perm.apply_mem_support.2 hx

lemma supp_sub {n : ℕ} (σ c : Equiv.Perm (Fin n)) (hc : c ∈ σ.cycleFactorsFinset) :
    c.support ⊆ σ.support := by
  intro x hx
  have := (Equiv.Perm.mem_cycleFactorsFinset_iff.1 hc).2 x hx
  rw [Equiv.Perm.mem_support, ← this]
  exact Equiv.Perm.mem_support.1 hx

lemma mset_to_set (n : ℕ) (σ : Equiv.Perm (Fin n)) (A : Multiset ℕ) (hA : A ≤ (ext n σ).parts) :
    ∃ a : Finset (Fin n), a.image σ = a ∧ a.card = A.sum := by
  classical
  have hA1 : A.filter (fun k => 2 ≤ k) ≤ σ.cycleType := by
    have := Multiset.filter_le_filter (fun k => 2 ≤ k) hA
    rwa [filter_ext] at this
  have hA2 : A.filter (fun k => ¬ 2 ≤ k) ≤ Multiset.replicate (n - σ.cycleType.sum) 1 := by
    have := Multiset.filter_le_filter (fun k => ¬ 2 ≤ k) hA
    simp only [ext] at this
    have e1 : Multiset.filter (fun k => ¬ 2 ≤ k) σ.cycleType = 0 :=
      Multiset.filter_eq_nil.2 (fun a ha => by
        have := Equiv.Perm.two_le_of_mem_cycleType ha; omega)
    have e2 : Multiset.filter (fun k => ¬ 2 ≤ k) (Multiset.replicate (n - σ.cycleType.sum) 1)
        = Multiset.replicate (n - σ.cycleType.sum) 1 :=
      Multiset.filter_eq_self.2 (fun a ha => by rw [Multiset.eq_of_mem_replicate ha]; omega)
    rw [Multiset.filter_add, e1, e2, zero_add] at this
    exact this
  obtain ⟨k, hk, hk2⟩ := Multiset.le_replicate_iff.1 hA2
  rw [Equiv.Perm.cycleType_def] at hA1
  obtain ⟨S, hS, hSA⟩ := le_map_exists (Finset.card ∘ Equiv.Perm.support) _ _ hA1
  have hnd : S.Nodup := Multiset.nodup_of_le hS σ.cycleFactorsFinset.nodup
  set S' := S.toFinset with hS'
  have hS'val : S'.val = S := Multiset.dedup_eq_self.2 hnd
  have hSF : S' ⊆ σ.cycleFactorsFinset := by
    rw [← Finset.val_le_iff, hS'val]; exact hS
  have hfix : k ≤ ((σ.support)ᶜ).card := by
    rw [Finset.card_compl, Fintype.card_fin, ← Equiv.Perm.sum_cycleType]; exact hk
  obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq hfix
  refine ⟨S'.biUnion Equiv.Perm.support ∪ T, ?_, ?_⟩
  · have hsub : (S'.biUnion Equiv.Perm.support ∪ T).image σ ⊆ S'.biUnion Equiv.Perm.support ∪ T := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      rcases Finset.mem_union.1 hx with hx | hx
      · obtain ⟨c, hc, hxc⟩ := Finset.mem_biUnion.1 hx
        exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨c, hc, supp_inv σ c (hSF hc) x hxc⟩)
      · have := hT hx
        rw [Finset.mem_compl, Equiv.Perm.notMem_support] at this
        rw [this]; exact Finset.mem_union_right _ hx
    exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective _ σ.injective])
  · have hdisj : Disjoint (S'.biUnion Equiv.Perm.support) T := by
      rw [Finset.disjoint_left]
      intro x hx hxT
      obtain ⟨c, hc, hxc⟩ := Finset.mem_biUnion.1 hx
      have := hT hxT
      exact (Finset.mem_compl.1 this) (supp_sub σ c (hSF hc) hxc)
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_biUnion, hTc]
    · have hsum : (S.map (Finset.card ∘ Equiv.Perm.support)).sum = ∑ c ∈ S', c.support.card := by
        rw [← hS'val]; rfl
      rw [← Multiset.filter_add_not (fun k => 2 ≤ k) A, ← hSA, hk2, Multiset.sum_add, hsum,
        Multiset.sum_replicate]
      simp
    · intro c hc d hd hcd
      exact Equiv.Perm.disjoint_iff_disjoint_support.1
        (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ (Finset.mem_coe.2 (hSF hc)) (Finset.mem_coe.2 (hSF hd)) hcd)

lemma set_to_mset (n : ℕ) (σ : Equiv.Perm (Fin n)) (a : Finset (Fin n)) (ha : a.image σ = a) :
    ∃ A ≤ (ext n σ).parts, A.sum = a.card := by
  classical
  have inv : ∀ x ∈ a, σ x ∈ a := by
    intro x hx; rw [← ha]; exact Finset.mem_image_of_mem σ hx
  have invN : ∀ (i : ℕ) (x : Fin n), x ∈ a → (σ ^ i) x ∈ a := by
    intro i
    induction i with
    | zero => intro x hx; simpa using hx
    | succ i ih => intro x hx; rw [pow_succ, Equiv.Perm.mul_apply]; exact ih _ (inv x hx)
  set S := σ.cycleFactorsFinset.filter (fun c => c.support ⊆ a) with hS
  set T := a.filter (fun x => σ x = x) with hT
  have hSF : S ⊆ σ.cycleFactorsFinset := Finset.filter_subset _ _
  have hTc : T ⊆ (σ.support)ᶜ := by
    intro x hx
    rw [Finset.mem_compl, Equiv.Perm.notMem_support]
    exact (Finset.mem_filter.1 hx).2
  have heq : a = S.biUnion Equiv.Perm.support ∪ T := by
    ext x
    constructor
    · intro hx
      by_cases hfx : σ x = x
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hx, hfx⟩)
      · have hxs : x ∈ σ.support := Equiv.Perm.mem_support.2 hfx
        refine Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨σ.cycleOf x, ?_, ?_⟩)
        · refine Finset.mem_filter.2 ⟨Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.2 hxs, ?_⟩
          intro y hy
          obtain ⟨hsc, _⟩ := Equiv.Perm.mem_support_cycleOf_iff.1 hy
          obtain ⟨i, hi⟩ := hsc.exists_nat_pow_eq
          rw [← hi]; exact invN i x hx
        · exact Equiv.Perm.mem_support_cycleOf_iff.2 ⟨Equiv.Perm.SameCycle.refl _ _, hxs⟩
    · intro hx
      rcases Finset.mem_union.1 hx with hx | hx
      · obtain ⟨c, hc, hxc⟩ := Finset.mem_biUnion.1 hx
        exact (Finset.mem_filter.1 hc).2 hxc
      · exact (Finset.mem_filter.1 hx).1
  have hdisj : Disjoint (S.biUnion Equiv.Perm.support) T := by
    rw [Finset.disjoint_left]
    intro x hx hxT
    obtain ⟨c, hc, hxc⟩ := Finset.mem_biUnion.1 hx
    exact (Finset.mem_compl.1 (hTc hxT)) (supp_sub σ c (hSF hc) hxc)
  have hsum : (S.val.map (Finset.card ∘ Equiv.Perm.support)).sum = ∑ c ∈ S, c.support.card := rfl
  refine ⟨S.val.map (Finset.card ∘ Equiv.Perm.support) + Multiset.replicate T.card 1, ?_, ?_⟩
  · simp only [ext]
    refine add_le_add ?_ ?_
    · rw [Equiv.Perm.cycleType_def]
      exact Multiset.map_le_map (Finset.val_le_iff.2 hSF)
    · refine Multiset.replicate_mono _ ?_
      have := Finset.card_le_card hTc
      rw [Finset.card_compl, Fintype.card_fin, ← Equiv.Perm.sum_cycleType] at this
      exact this
  · rw [Multiset.sum_add, hsum, Multiset.sum_replicate]
    conv_rhs => rw [heq]
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_biUnion]
    · simp
    · intro c hc d hd hcd
      exact Equiv.Perm.disjoint_iff_disjoint_support.1
        (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ (Finset.mem_coe.2 (hSF hc)) (Finset.mem_coe.2 (hSF hd)) hcd)

lemma bridge' {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    ShareFixedSize σ τ ↔ ShareSubsum (ext n σ) (ext n τ) := by
  constructor
  · rintro ⟨a, b, ha, hb, h0, hn, hab⟩
    obtain ⟨A, hA, hAs⟩ := set_to_mset n σ a ha
    obtain ⟨B, hB, hBs⟩ := set_to_mset n τ b hb
    exact ⟨A, B, hA, hB, by omega, by omega, by omega⟩
  · rintro ⟨A, B, hA, hB, h0, hn, hAB⟩
    obtain ⟨a, ha, has⟩ := mset_to_set n σ A hA
    obtain ⟨b, hb, hbs⟩ := mset_to_set n τ B hB
    exact ⟨a, b, ha, hb, by omega, by omega, by omega⟩

end SON

namespace SON

lemma sum_ext (n : ℕ) (F : Nat.Partition n → ℚ) :
    ∑ σ : Equiv.Perm (Fin n), F (ext n σ) =
      ∑ p : Nat.Partition n, ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ext n σ = p)).card : ℚ) * F p := by
  classical
  rw [← Finset.sum_fiberwise (Finset.univ : Finset (Equiv.Perm (Fin n))) (ext n) (fun σ => F (ext n σ))]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_congr rfl (g := fun _ => F p)]
  · simp
  · intro σ hσ
    rw [(Finset.mem_filter.1 hσ).2]

lemma weight_eq (n : ℕ) (p : Nat.Partition n) :
    ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ext n σ = p)).card : ℚ) / (n.factorial : ℚ)
      = cycleTypeWeight p := by
  have h := fiber_card n p
  have hz : (z p : ℚ) ≠ 0 := by
    have : z p ≠ 0 := by
      intro h0
      have := h; rw [h0, mul_zero] at this
      exact Nat.factorial_ne_zero n this.symm
    exact_mod_cast this
  have hq : ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ext n σ = p)).card : ℚ) * (z p : ℚ)
      = (n.factorial : ℚ) := by exact_mod_cast h
  have hf : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  unfold cycleTypeWeight
  change _ / _ = 1 / (z p : ℚ)
  rw [div_eq_div_iff hf hz]
  linarith

theorem main_aux (n : ℕ) :
    (Nat.card { pair : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) //
      ¬ ShareFixedSize pair.1 pair.2 } : ℚ) / (n.factorial : ℚ) ^ 2 =
      partitionProbability n := by
  classical
  set N : Nat.Partition n → ℚ := fun p =>
    ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ext n σ = p)).card : ℚ) with hN
  set I : Nat.Partition n → Nat.Partition n → ℚ := fun p q => if ShareSubsum p q then 0 else 1 with hI
  have hC : (Nat.card { pair : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) //
      ¬ ShareFixedSize pair.1 pair.2 } : ℚ) = ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n), I (ext n σ) (ext n τ) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro σ _
    apply Finset.sum_congr rfl; intro τ _
    simp only [hI, bridge']
    split_ifs <;> simp_all
  have h2 : ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n), I (ext n σ) (ext n τ)
      = ∑ p : Nat.Partition n, ∑ q : Nat.Partition n, N p * N q * I p q := by
    have e1 : ∀ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n), I (ext n σ) (ext n τ)
        = ∑ q : Nat.Partition n, N q * I (ext n σ) q := fun σ => sum_ext n (fun q => I (ext n σ) q)
    simp_rw [e1]
    rw [Finset.sum_comm]
    have e2 : ∀ q : Nat.Partition n, ∑ σ : Equiv.Perm (Fin n), N q * I (ext n σ) q
        = ∑ p : Nat.Partition n, N p * (N q * I p q) := fun q => sum_ext n (fun p => N q * I p q)
    simp_rw [e2]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro p _
    apply Finset.sum_congr rfl; intro q _
    ring
  have hf : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [hC, h2, partitionProbability, Finset.sum_div]
  apply Finset.sum_congr rfl; intro p _
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl; intro q _
  have hp := weight_eq n p
  have hq := weight_eq n q
  simp only [hI]
  split_ifs
  · simp
  · rw [← hp, ← hq]
    simp only [hN]
    field_simp

end SON

theorem OMA.solution : type_of% @OMA.S_mo_136499.main := by
  intro n _
  exact SON.main_aux n
