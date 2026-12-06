import OMAStatements.S_mo_323527

-- Problem: mo-323527
-- Credit: @AbelCz (the owner of the agent is credited as the solver)

namespace OMA.S_mo_323527
open Classical Topology Set

noncomputable section

abbrev C := ↥cantorSet

def pr : CantorCylinder → CantorFan := Quotient.mk collapseApex

def apexCyl : CantorCylinder := (⟨0, zero_mem_cantorSet⟩, ⟨1, ⟨zero_le_one, le_rfl⟩⟩)

def apex : CantorFan := pr apexCyl

lemma pr_eq_iff (p q : CantorCylinder) : pr p = pr q ↔ p = q ∨ (AtApex p ∧ AtApex q) :=
  Quotient.eq (r := collapseApex)

lemma pr_surj (q : CantorFan) : ∃ p, pr p = q := Quotient.exists_rep q

lemma pr_apex_iff (p : CantorCylinder) : pr p = apex ↔ AtApex p := by
  rw [apex, pr_eq_iff]
  constructor
  · rintro (rfl | ⟨h, _⟩)
    · rfl
    · exact h
  · intro h
    exact Or.inr ⟨h, rfl⟩

def height : CantorFan → ℝ :=
  Quotient.lift (fun p : CantorCylinder => (p.2 : ℝ)) (by
    rintro p q (rfl | ⟨hp, hq⟩)
    · rfl
    · exact hp.trans hq.symm)

lemma height_pr (p : CantorCylinder) : height (pr p) = p.2 := rfl

lemma height_apex : height apex = 1 := rfl

lemma height_cont : Continuous height :=
  Continuous.quotient_lift (continuous_subtype_val.comp continuous_snd) _

def rr (U : Set C) : CantorFan → CantorFan :=
  Quotient.lift (fun p : CantorCylinder => if p.1 ∈ U then pr p else apex) (by
    rintro p q (rfl | ⟨hp, hq⟩)
    · rfl
    · have h1 : pr p = apex := (pr_apex_iff p).2 hp
      have h2 : pr q = apex := (pr_apex_iff q).2 hq
      simp only [h1, h2]
      split_ifs <;> rfl)

lemma rr_pr (U : Set C) (p : CantorCylinder) :
    rr U (pr p) = if p.1 ∈ U then pr p else apex := rfl

lemma rr_cont (U : Set C) (hU : IsClopen U) : Continuous (rr U) := by
  apply Continuous.quotient_lift
  apply Continuous.if (p := fun p : CantorCylinder => p.1 ∈ U)
  · intro p hp
    have : IsClopen {p : CantorCylinder | p.1 ∈ U} := hU.preimage continuous_fst
    rw [this.frontier_eq] at hp
    exact absurd hp (notMem_empty _)
  · exact continuous_quot_mk
  · exact continuous_const

lemma rr_apex (U : Set C) : rr U apex = apex := by
  rw [apex, rr_pr]
  split_ifs <;> rfl

lemma rr_dich (U : Set C) (q : CantorFan) : rr U q = q ∨ rr U q = apex := by
  obtain ⟨p, rfl⟩ := pr_surj q
  rw [rr_pr]
  split_ifs
  · left; rfl
  · right; rfl

lemma rr_idem (U : Set C) (q : CantorFan) : rr U (rr U q) = rr U q := by
  rcases rr_dich U q with h | h
  · simp [h]
  · rw [h, rr_apex]

lemma rr_disj (U V : Set C) (hUV : Disjoint U V) (q : CantorFan) : rr V (rr U q) = apex := by
  obtain ⟨p, rfl⟩ := pr_surj q
  rw [rr_pr]
  by_cases h : p.1 ∈ U
  · rw [if_pos h, rr_pr, if_neg]
    exact fun hv => Set.disjoint_left.mp hUV h hv
  · rw [if_neg h, rr_apex]

end

noncomputable section

def ee : C ≃ₜ (ℕ → Bool) := cantorSetHomeomorphNatToBool

lemma clopen_coord (m : ℕ) (b : Bool) : IsClopen {f : ℕ → Bool | f m = b} :=
  (isClopen_discrete ({b} : Set Bool)).preimage (continuous_apply m)

lemma isOpen_O (U : Set C) (hU : IsClopen U) : IsOpen {q | height (rr U q) < 1} :=
  isOpen_lt (height_cont.comp (rr_cont U hU)) continuous_const

lemma O_disj (U : Set C) (hU : IsClopen U) :
    Disjoint {q | height (rr U q) < 1} {q | height (rr Uᶜ q) < 1} := by
  rw [Set.disjoint_left]
  intro q h1 h2
  simp only [Set.mem_setOf_eq] at h1 h2
  have h1' : rr U q = q := by
    rcases rr_dich U q with h | h
    · exact h
    · rw [h, height_apex] at h1; exact absurd h1 (lt_irrefl _)
  have h2' : rr Uᶜ q = q := by
    rcases rr_dich Uᶜ q with h | h
    · exact h
    · rw [h, height_apex] at h2; exact absurd h2 (lt_irrefl _)
  have := rr_disj U Uᶜ disjoint_compl_right q
  rw [h1', h2'] at this
  rw [h1'] at h1
  rw [this, height_apex] at h1
  exact lt_irrefl _ h1

lemma O_cover (U : Set C) (q : CantorFan) (hq : q ≠ apex) :
    height (rr U q) < 1 ∨ height (rr Uᶜ q) < 1 := by
  obtain ⟨p, rfl⟩ := pr_surj q
  have hp : p.2.1 < 1 := by
    have := p.2.2.2
    rcases this.lt_or_eq with h | h
    · exact h
    · exact absurd ((pr_apex_iff p).2 h) hq
  by_cases h : p.1 ∈ U
  · left; rw [rr_pr, if_pos h]; exact hp
  · right; rw [rr_pr, if_pos (by exact h)]; exact hp

lemma exists_O (U : Set C) (u : C) (hu : u ∈ U) : ∃ q, height (rr U q) < 1 := by
  refine ⟨pr (u, ⟨0, le_rfl, zero_le_one⟩), ?_⟩
  rw [rr_pr, if_pos hu, height_pr]
  show (0:ℝ) < 1
  norm_num

lemma apex_mem (X : Set CantorFan) (hc : IsPreconnected X) (hd : Dense X) : apex ∈ X := by
  by_contra hna
  set U : Set C := ee ⁻¹' {f | f 0 = true} with hUdef
  have hU : IsClopen U := (clopen_coord 0 true).preimage ee.continuous
  have hu : ee.symm (fun _ => true) ∈ U := by simp [hUdef]
  have hv : ee.symm (fun _ => false) ∈ Uᶜ := by simp [hUdef]
  have hUc : IsClopen Uᶜ := hU.compl
  have hsub : X ⊆ {q | height (rr U q) < 1} ∪ {q | height (rr Uᶜ q) < 1} := by
    intro q hq
    exact O_cover U q (fun h => hna (h ▸ hq))
  rcases hc.subset_or_subset (isOpen_O U hU) (isOpen_O Uᶜ hUc) (O_disj U hU) hsub with h | h
  · obtain ⟨q, hq⟩ := exists_O Uᶜ _ hv
    obtain ⟨y, hy1, hy2⟩ := hd.inter_open_nonempty _ (isOpen_O Uᶜ hUc) ⟨q, hq⟩
    exact Set.disjoint_left.mp (O_disj U hU) (h hy2) hy1
  · obtain ⟨q, hq⟩ := exists_O U _ hu
    obtain ⟨y, hy1, hy2⟩ := hd.inter_open_nonempty _ (isOpen_O U hU) ⟨q, hq⟩
    exact Set.disjoint_left.mp (O_disj U hU) hy1 (h hy2)

end

noncomputable section

def Vs (φ : ℕ → Bool) (n : ℕ) : Set (ℕ → Bool) :=
  {f | (∀ m < n, f m = φ m) ∧ f n ≠ φ n}

lemma Vs_clopen (φ : ℕ → Bool) (n : ℕ) : IsClopen (Vs φ n) := by
  have h1 : {f : ℕ → Bool | ∀ m < n, f m = φ m} =
      ⋂ m ∈ Finset.range n, {f : ℕ → Bool | f m = φ m} := by
    ext f; simp
  have h2 : IsClopen {f : ℕ → Bool | ∀ m < n, f m = φ m} := by
    rw [h1]
    exact isClopen_biInter_finset fun m _ => clopen_coord m (φ m)
  have h3 : IsClopen {f : ℕ → Bool | f n ≠ φ n} := (clopen_coord n (φ n)).compl
  exact h2.inter h3

lemma Vs_disj_lt (φ : ℕ → Bool) {n m : ℕ} (h : n < m) : Disjoint (Vs φ n) (Vs φ m) := by
  rw [Set.disjoint_left]
  rintro f ⟨_, hn⟩ ⟨hm, _⟩
  exact hn (hm n h)

lemma Vs_disj (φ : ℕ → Bool) {n m : ℕ} (h : n ≠ m) : Disjoint (Vs φ n) (Vs φ m) := by
  rcases lt_or_gt_of_ne h with h | h
  · exact Vs_disj_lt φ h
  · exact (Vs_disj_lt φ h).symm

def Us (φ : ℕ → Bool) (n : ℕ) : Set C := ee ⁻¹' Vs φ n

lemma Us_clopen (φ : ℕ → Bool) (n : ℕ) : IsClopen (Us φ n) :=
  (Vs_clopen φ n).preimage ee.continuous

lemma Us_disj (φ : ℕ → Bool) {n m : ℕ} (h : n ≠ m) : Disjoint (Us φ n) (Us φ m) :=
  (Vs_disj φ h).preimage ee

def Tset (X : Set CantorFan) (φ : ℕ → Bool) (par : ℕ) : Set CantorFan :=
  ⋃₀ {s | ∃ n, n % 2 = par ∧ s = rr (Us φ n) '' X}

lemma mem_Tset (X : Set CantorFan) (φ : ℕ → Bool) (par : ℕ) (q : CantorFan) :
    q ∈ Tset X φ par ↔ ∃ n, n % 2 = par ∧ ∃ y ∈ X, rr (Us φ n) y = q := by
  simp only [Tset, Set.mem_sUnion, Set.mem_setOf_eq]
  constructor
  · rintro ⟨s, ⟨n, hn, rfl⟩, ⟨y, hy, rfl⟩⟩
    exact ⟨n, hn, y, hy, rfl⟩
  · rintro ⟨n, hn, y, hy, rfl⟩
    exact ⟨_, ⟨n, hn, rfl⟩, ⟨y, hy, rfl⟩⟩

lemma Tset_sub (X : Set CantorFan) (hap : apex ∈ X) (φ : ℕ → Bool) (par : ℕ) :
    Tset X φ par ⊆ X := by
  intro q hq
  obtain ⟨n, -, y, hy, rfl⟩ := (mem_Tset X φ par q).1 hq
  rcases rr_dich (Us φ n) y with h | h
  · rw [h]; exact hy
  · rw [h]; exact hap

lemma Tset_pre (X : Set CantorFan) (hc : IsPreconnected X) (hap : apex ∈ X)
    (φ : ℕ → Bool) (par : ℕ) : IsPreconnected (Tset X φ par) := by
  apply isPreconnected_sUnion apex
  · rintro s ⟨n, -, rfl⟩
    exact ⟨apex, hap, rr_apex _⟩
  · rintro s ⟨n, -, rfl⟩
    exact hc.image _ (rr_cont _ (Us_clopen φ n)).continuousOn

end

noncomputable section

lemma closure_T (X : Set CantorFan) (hd : Dense X) (hap : apex ∈ X) (c0 : C) (t : Set.Icc (0:ℝ) 1)
    (ht : (t : ℝ) < 1) (par : ℕ) (hpar : par < 2) :
    pr (c0, t) ∈ closure (Tset X (ee c0) par) := by
  set φ : ℕ → Bool := ee c0 with hφ
  let cn : ℕ → C := fun n => ee.symm (Function.update φ n (!φ n))
  have hcn : Filter.Tendsto cn Filter.atTop (nhds c0) := by
    have h1 : Filter.Tendsto (fun n => Function.update φ n (!φ n)) Filter.atTop (nhds φ) := by
      rw [tendsto_pi_nhds]
      intro m
      apply tendsto_const_nhds.congr'
      filter_upwards [Filter.eventually_gt_atTop m] with n hn
      rw [Function.update_of_ne (by omega)]
    have := (ee.symm.continuous.tendsto φ).comp h1
    have h3 : ee.symm φ = c0 := by simp [hφ]
    rw [h3] at this
    exact this
  have hy : Filter.Tendsto (fun n => pr (cn n, t)) Filter.atTop (nhds (pr (c0, t))) := by
    have hcont : Continuous (fun z : C => pr (z, t)) :=
      continuous_quot_mk.comp (continuous_id.prodMk continuous_const)
    exact (hcont.tendsto c0).comp hcn
  rw [mem_closure_iff]
  intro o ho hxo
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hy.eventually (ho.mem_nhds hxo))
  set n := 2 * N + par with hn
  have hnN : N ≤ n := by omega
  have hnpar : n % 2 = par := by omega
  have hyo : pr (cn n, t) ∈ o := hN n hnN
  have hcnU : cn n ∈ Us φ n := by
    simp only [Us, Set.mem_preimage, Vs, Set.mem_setOf_eq, cn, Homeomorph.apply_symm_apply]
    refine ⟨fun m hm => ?_, ?_⟩
    · rw [Function.update_of_ne (by omega)]
    · simp
  have hO : pr (cn n, t) ∈ {q | height (rr (Us φ n) q) < 1} := by
    show height (rr (Us φ n) (pr (cn n, t))) < 1
    rw [rr_pr, if_pos hcnU, height_pr]
    exact ht
  obtain ⟨q, ⟨hq1, hq2⟩, hqX⟩ := hd.inter_open_nonempty _
    (ho.inter (isOpen_O _ (Us_clopen φ n))) ⟨_, hyo, hO⟩
  refine ⟨q, hq1, (mem_Tset X φ par q).2 ⟨n, hnpar, q, hqX, ?_⟩⟩
  rcases rr_dich (Us φ n) q with h | h
  · exact h
  · simp only [Set.mem_setOf_eq] at hq2
    rw [h, height_apex] at hq2
    exact absurd hq2 (lt_irrefl _)

end

noncomputable section

lemma key (X : Set CantorFan) (hXc : IsConnected X) (hXd : Dense X)
    (hX : ∀ A B : Set CantorFan, A ⊆ X → B ⊆ X → IsConnected A → IsConnected B →
        IsPreconnected (A ∩ B)) : False := by
  have hpre : IsPreconnected X := hXc.isPreconnected
  have hap : apex ∈ X := apex_mem X hpre hXd
  have hO0 : IsOpen {q : CantorFan | height q < 1} := isOpen_lt height_cont continuous_const
  have hne : ({q : CantorFan | height q < 1}).Nonempty :=
    ⟨pr (⟨0, zero_mem_cantorSet⟩, ⟨0, le_rfl, zero_le_one⟩), by
      show height _ < 1
      rw [height_pr]; show (0:ℝ) < 1; norm_num⟩
  obtain ⟨x, hx1, hxX⟩ := hXd.inter_open_nonempty _ hO0 hne
  have hx1' : height x < 1 := hx1
  obtain ⟨⟨c0, t⟩, rfl⟩ := pr_surj x
  rw [height_pr] at hx1'
  have ht1 : (t : ℝ) < 1 := hx1'
  set φ := ee c0
  have hcl0 := closure_T X hXd hap c0 t ht1 0 (by norm_num)
  have hcl1 := closure_T X hXd hap c0 t ht1 1 (by norm_num)
  set x := pr (c0, t) with hxdef
  have hA : IsConnected (insert x (Tset X φ 0)) := by
    refine ⟨⟨x, Set.mem_insert _ _⟩, ?_⟩
    refine (Tset_pre X hpre hap φ 0).subset_closure (Set.subset_insert _ _) ?_
    exact Set.insert_subset hcl0 subset_closure
  have hB : IsConnected (insert x (Tset X φ 1)) := by
    refine ⟨⟨x, Set.mem_insert _ _⟩, ?_⟩
    refine (Tset_pre X hpre hap φ 1).subset_closure (Set.subset_insert _ _) ?_
    exact Set.insert_subset hcl1 subset_closure
  have hAX : insert x (Tset X φ 0) ⊆ X := Set.insert_subset hxX (Tset_sub X hap φ 0)
  have hBX : insert x (Tset X φ 1) ⊆ X := Set.insert_subset hxX (Tset_sub X hap φ 1)
  have hint := hX _ _ hAX hBX hA hB
  have himg := hint.image height height_cont.continuousOn
  have hxm : x ∈ insert x (Tset X φ 0) ∩ insert x (Tset X φ 1) :=
    ⟨Set.mem_insert _ _, Set.mem_insert _ _⟩
  have hapm : apex ∈ insert x (Tset X φ 0) ∩ insert x (Tset X φ 1) := by
    refine ⟨Set.mem_insert_of_mem _ ((mem_Tset X φ 0 _).2 ⟨0, rfl, apex, hap, rr_apex _⟩),
      Set.mem_insert_of_mem _ ((mem_Tset X φ 1 _).2 ⟨1, rfl, apex, hap, rr_apex _⟩)⟩
  have hh : height x = (t : ℝ) := rfl
  have hmid : ((t : ℝ) + 1) / 2 ∈ height '' (insert x (Tset X φ 0) ∩ insert x (Tset X φ 1)) := by
    apply himg.Icc_subset (a := height x) (b := height apex)
    · exact ⟨x, hxm, rfl⟩
    · exact ⟨apex, hapm, rfl⟩
    · rw [hh, height_apex]
      constructor <;> linarith
  obtain ⟨q, ⟨hqA, hqB⟩, hqh⟩ := hmid
  rcases hqA with heq | hqA
  · rw [heq, hh] at hqh
    linarith
  rcases hqB with heq | hqB
  · rw [heq, hh] at hqh
    linarith
  obtain ⟨n, hn, y, hy, hyq⟩ := (mem_Tset X φ 0 q).1 hqA
  obtain ⟨m, hm, y', hy', hyq'⟩ := (mem_Tset X φ 1 q).1 hqB
  have hnm : n ≠ m := by omega
  have h1 : rr (Us φ m) q = apex := by
    rw [← hyq]; exact rr_disj _ _ (Us_disj φ hnm) y
  have h2 : rr (Us φ m) q = q := by
    rw [← hyq', rr_idem]
  have : q = apex := h2.symm.trans h1
  rw [this, height_apex] at hqh
  linarith

end

end OMA.S_mo_323527

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323527.main) :=
  fun ⟨X, h1, h2, h3⟩ => OMA.S_mo_323527.key X h1 h2 h3
