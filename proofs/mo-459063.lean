import OMAStatements.S_mo_459063
import Mathlib

-- Problem: Relationship between two types of partition functions
-- Upstream: formal-conjectures statements/mo-459063.lean:0 (declaration OMA.S_mo_459063.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)




open OMA.S_mo_459063


lemma exists_pb (d : ℕ) (hd : 2 ≤ d) : ∃ b, IsPrimitiveBase b ∧ ∃ k, 1 ≤ k ∧ b ^ k = d := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    by_cases hp : IsPrimitiveBase d
    · exact ⟨d, hp, 1, le_refl _, by simp⟩
    · simp only [IsPrimitiveBase, not_and_or, not_le] at hp
      rcases hp with h | h
      · omega
      · push Not at h
        obtain ⟨a, k, ha, hk, hak⟩ := h
        have hlt : a < d := by
          rw [← hak]
          calc a = a ^ 1 := (pow_one a).symm
            _ < a ^ k := Nat.pow_lt_pow_right ha hk
        obtain ⟨b, hb, j, hj, hbj⟩ := ih a hlt ha
        exact ⟨b, hb, j * k, Nat.one_le_iff_ne_zero.2 (by positivity), by rw [pow_mul, hbj, hak]⟩

lemma pb_unique {b c k j : ℕ} (hb : IsPrimitiveBase b) (hc : IsPrimitiveBase c) (hk : 1 ≤ k) (hj : 1 ≤ j)
    (h : b ^ k = c ^ j) : b = c := by
  obtain ⟨u, hu1, hu2⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inl (by omega : k ≠ 0)) h
  have hg : 0 < Nat.gcd k j := Nat.gcd_pos_of_pos_left _ hk
  have hu : 2 ≤ u := by
    by_contra hu
    have : u = 0 ∨ u = 1 := by omega
    have hb2 := hb.1
    rcases this with rfl | rfl
    · have : 0 < j / Nat.gcd k j := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right k j)) hg
      rw [hu1, zero_pow (by omega)] at hb2; omega
    · rw [hu1] at hb2; simp at hb2
  have h1 : j / Nat.gcd k j = 1 := by
    by_contra hne
    have : 0 < j / Nat.gcd k j := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right k j)) hg
    exact hb.2 u _ hu (by omega) hu1.symm
  have h2 : k / Nat.gcd k j = 1 := by
    by_contra hne
    have : 0 < k / Nat.gcd k j := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left k j)) hg
    exact hc.2 u _ hu (by omega) hu2.symm
  rw [hu1, h1, hu2, h2]

noncomputable def pbOf (d : ℕ) : ℕ :=
  if h : 2 ≤ d then Classical.choose (exists_pb d h) else 0

lemma pbOf_spec {d : ℕ} (hd : 2 ≤ d) : IsPrimitiveBase (pbOf d) ∧ ∃ k, 1 ≤ k ∧ (pbOf d) ^ k = d := by
  unfold pbOf; rw [dif_pos hd]; exact Classical.choose_spec (exists_pb d hd)

lemma two_le_pow {b k : ℕ} (hb : 2 ≤ b) (hk : 1 ≤ k) : 2 ≤ b ^ k :=
  calc 2 ≤ b := hb
    _ = b ^ 1 := (pow_one b).symm
    _ ≤ b ^ k := Nat.pow_le_pow_right (by omega) hk

lemma pbOf_pow {b k : ℕ} (hb : IsPrimitiveBase b) (hk : 1 ≤ k) : pbOf (b ^ k) = b := by
  obtain ⟨h1, j, hj, h2⟩ := pbOf_spec (two_le_pow hb.1 hk)
  exact pb_unique h1 hb hj hk h2

noncomputable def exOf (d : ℕ) : ℕ := Nat.log (pbOf d) d

lemma exOf_pow {b k : ℕ} (hb : IsPrimitiveBase b) (hk : 1 ≤ k) : exOf (b ^ k) = k := by
  unfold exOf; rw [pbOf_pow hb hk]; exact Nat.log_pow (by have := hb.1; omega) k

lemma pbOf_pow_exOf {d : ℕ} (hd : 2 ≤ d) : (pbOf d) ^ (exOf d) = d := by
  obtain ⟨h1, j, hj, h2⟩ := pbOf_spec hd
  have : exOf d = j := by
    conv_lhs => rw [← h2]
    exact exOf_pow h1 hj
  rw [this, h2]

lemma one_le_exOf {d : ℕ} (hd : 2 ≤ d) : 1 ≤ exOf d := by
  obtain ⟨h1, j, hj, h2⟩ := pbOf_spec hd
  have : exOf d = j := by
    conv_lhs => rw [← h2]
    exact exOf_pow h1 hj
  omega

open scoped Classical

noncomputable def bindF {m : ℕ} (f : Base m → Multiset ℕ) : Multiset ℕ :=
  Finset.univ.val.bind (fun b => (f b).map (fun k => b.val.val ^ k))

lemma prod_pow_map (c : ℕ) (t : Multiset ℕ) : (t.map (fun k => c ^ k)).prod = c ^ t.sum := by
  induction t using Multiset.induction with
  | empty => simp
  | cons a t ih => simp [ih, pow_add]

lemma prod_bindF {m : ℕ} (f : Base m → Multiset ℕ) :
    (bindF f).prod = ∏ b : Base m, b.val.val ^ (f b).sum := by
  unfold bindF
  rw [Multiset.prod_bind]
  simp only [prod_pow_map]
  rfl

lemma filter_map_bindF {m : ℕ} (f : Base m → Multiset ℕ) (hpos : ∀ b, ∀ k ∈ f b, 1 ≤ k)
    (b0 : Base m) :
    ((bindF f).filter (fun d => pbOf d = b0.val.val)).map exOf = f b0 := by
  unfold bindF
  rw [Multiset.filter_bind, Multiset.map_bind]
  have : ∀ b : Base m, (((f b).map (fun k => b.val.val ^ k)).filter
      (fun d => pbOf d = b0.val.val)).map exOf = if b = b0 then f b0 else 0 := by
    intro b
    by_cases hb : b = b0
    · subst hb
      rw [if_pos rfl, Multiset.filter_eq_self.2, Multiset.map_map]
      · conv_rhs => rw [← Multiset.map_id (f b)]
        apply Multiset.map_congr rfl
        intro k hk
        simp [exOf_pow b.2 (hpos b k hk)]
      · intro d hd
        obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.1 hd
        exact pbOf_pow b.2 (hpos b k hk)
    · rw [if_neg hb, Multiset.filter_eq_nil.2]
      · simp
      · intro d hd
        obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.1 hd
        rw [pbOf_pow b.2 (hpos b k hk)]
        intro h
        exact hb (Subtype.ext (Fin.ext h))
  simp only [this]
  change (∑ b : Base m, (if b = b0 then f b0 else 0)) = f b0
  simp

noncomputable def fS {m : ℕ} (s : Multiset ℕ) (b : Base m) : Multiset ℕ :=
  (s.filter (fun d => pbOf d = b.val.val)).map exOf

lemma bindF_fS {m : ℕ} (s : Multiset ℕ) (h2 : ∀ d ∈ s, 2 ≤ d) (hm : ∀ d ∈ s, pbOf d ≤ m) :
    bindF (fS (m := m) s) = s := by
  ext a
  unfold bindF
  rw [Multiset.count_bind]
  have h1 : ∀ b : Base m, Multiset.count a ((fS s b).map (fun k => b.val.val ^ k)) =
      if pbOf a = b.val.val then Multiset.count a s else 0 := by
    intro b
    have : (fS s b).map (fun k => b.val.val ^ k) = s.filter (fun d => pbOf d = b.val.val) := by
      unfold fS
      rw [Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id (s.filter (fun d => pbOf d = b.val.val))]
      apply Multiset.map_congr rfl
      intro d hd
      have hd' := Multiset.mem_filter.1 hd
      simp only [Function.comp, id]
      rw [← hd'.2]
      exact pbOf_pow_exOf (h2 d hd'.1)
    rw [this, Multiset.count_filter]
  simp only [h1]
  by_cases ha : a ∈ s
  · have hp := (pbOf_spec (h2 a ha)).1
    have hlt : pbOf a < m + 1 := by have := hm a ha; omega
    let b0 : Base m := ⟨⟨pbOf a, hlt⟩, hp⟩
    change (Finset.univ.val.map _).sum = _
    change (∑ b : Base m, (if pbOf a = b.val.val then Multiset.count a s else 0)) = _
    rw [Finset.sum_eq_single b0]
    · simp [b0]
    · intro b _ hb
      rw [if_neg]
      intro h; apply hb; exact Subtype.ext (Fin.ext h.symm)
    · simp
  · have : Multiset.count a s = 0 := Multiset.count_eq_zero.2 ha
    simp [this]

abbrev FB (m : ℕ) :=
  {f : Base m → Multiset ℕ // (∀ b, ∀ k ∈ f b, 1 ≤ k) ∧ ∏ b : Base m, b.val.val ^ (f b).sum = m}

lemma mem_bindF {m : ℕ} (f : Base m → Multiset ℕ) (d : ℕ) (h : d ∈ bindF f) :
    ∃ b : Base m, ∃ k ∈ f b, b.val.val ^ k = d := by
  unfold bindF at h
  obtain ⟨b, _, hb⟩ := Multiset.mem_bind.1 h
  obtain ⟨k, hk, hkd⟩ := Multiset.mem_map.1 hb
  exact ⟨b, k, hk, hkd⟩

noncomputable def PhiFB {m : ℕ} (f : FB m) : Factorizations m :=
  ⟨bindF f.1, by
    constructor
    · intro d hd
      obtain ⟨b, k, hk, rfl⟩ := mem_bindF f.1 d hd
      exact two_le_pow b.2.1 (f.2.1 b k hk)
    · rw [prod_bindF]; exact f.2.2⟩

lemma PhiFB_bij (m : ℕ) (hm1 : 1 ≤ m) : Function.Bijective (PhiFB (m := m)) := by
  constructor
  · intro f f' h
    apply Subtype.ext
    funext b
    have h1 := filter_map_bindF f.1 f.2.1 b
    have h2 := filter_map_bindF f'.1 f'.2.1 b
    have : bindF f.1 = bindF f'.1 := congrArg Subtype.val h
    rw [← h1, ← h2, this]
  · intro s
    have h2 := s.2.1
    have hm : ∀ d ∈ s.1, pbOf d ≤ m := by
      intro d hd
      have hdm : d ∣ m := s.2.2 ▸ Multiset.dvd_prod hd
      have hdle : d ≤ m := Nat.le_of_dvd (by omega) hdm
      obtain ⟨h1, j, hj, h3⟩ := pbOf_spec (h2 d hd)
      calc pbOf d = pbOf d ^ 1 := (pow_one _).symm
        _ ≤ pbOf d ^ j := Nat.pow_le_pow_right (by have := h1.1; omega) hj
        _ = d := h3
        _ ≤ m := hdle
    have hb := bindF_fS (m := m) s.1 h2 hm
    refine ⟨⟨fS s.1, ?_, ?_⟩, ?_⟩
    · intro b k hk
      obtain ⟨d, hd, rfl⟩ := Multiset.mem_map.1 hk
      exact one_le_exOf (h2 d (Multiset.mem_filter.1 hd).1)
    · rw [← prod_bindF, hb]; exact s.2.2
    · apply Subtype.ext
      exact hb


abbrev SigmaT (m : ℕ) := Σ e : Profiles m, ∀ b : Base m, Nat.Partition (e.1 b).val

noncomputable def ThetaS {m : ℕ} (x : SigmaT m) : FB m :=
  ⟨fun b => (x.2 b).parts, fun b k hk => (x.2 b).parts_pos hk, by
    refine Eq.trans (Finset.prod_congr rfl (fun b _ => ?_)) x.1.2
    show (b.val.val : ℕ) ^ ((x.2 b).parts).sum = _
    rw [(x.2 b).parts_sum]⟩

lemma ThetaS_bij (m : ℕ) (hm1 : 1 ≤ m) : Function.Bijective (ThetaS (m := m)) := by
  constructor
  · rintro ⟨e, P⟩ ⟨e', P'⟩ h
    have h1 : ∀ b, (P b).parts = (P' b).parts := fun b => congrFun (congrArg Subtype.val h) b
    have h2 : e = e' := by
      apply Subtype.ext
      funext b
      apply Fin.ext
      rw [← (P b).parts_sum, ← (P' b).parts_sum, h1 b]
    subst h2
    have h3 : P = P' := by
      funext b
      exact Nat.Partition.ext (h1 b)
    rw [h3]
  · intro f
    have hlt : ∀ b : Base m, (f.1 b).sum < m + 1 := by
      intro b
      have hd : b.val.val ^ (f.1 b).sum ∣ m := by
        have h := Finset.dvd_prod_of_mem (fun b : Base m => b.val.val ^ (f.1 b).sum)
          (Finset.mem_univ b)
        rwa [f.2.2] at h
      have hle := Nat.le_of_dvd (by omega) hd
      have hb2 := b.2.1
      have := Nat.lt_pow_self (n := (f.1 b).sum) (by omega : 1 < b.val.val)
      omega
    refine ⟨⟨⟨fun b => ⟨(f.1 b).sum, hlt b⟩, ?_⟩, fun b => ⟨f.1 b, fun {i} hi => f.2.1 b i hi, rfl⟩⟩, ?_⟩
    · simpa using f.2.2
    · rfl


theorem OMA.solution : type_of% @OMA.S_mo_459063.main := by
  intro m hm1
  have e1 : Nat.card (Factorizations m) = Nat.card (FB m) :=
    (Nat.card_congr (Equiv.ofBijective _ (PhiFB_bij m hm1))).symm
  have e2 : Nat.card (SigmaT m) = Nat.card (FB m) :=
    Nat.card_congr (Equiv.ofBijective _ (ThetaS_bij m hm1))
  rw [e1, ← e2, Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [Fintype.card_pi]
