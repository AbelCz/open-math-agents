import OMAStatements.S_mo_434721

open OMA.S_mo_434721

lemma chain_le (n r : ℕ) (a : ℕ → ℕ) (h : IsAddChain n r a) : ∀ i, i ≤ r → a i ≤ 2 ^ i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · simp [h.1]
    · obtain ⟨j, k, hkj, hji, hsum⟩ := h.2.2.2 i hpos hi
      have h1 := ih j hji (by omega)
      have h2 := ih k (by omega) (by omega)
      have p1 : 2 ^ j ≤ 2 ^ (i - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have p2 : 2 ^ k ≤ 2 ^ (i - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 2 ^ i = 2 * 2 ^ (i - 1) := by
        rw [← pow_succ']; congr 1; omega
      omega

lemma chain_pow (e : ℕ) : IsAddChain (2 ^ e) e (fun i => 2 ^ i) := by
  refine ⟨by simp, rfl, fun i _ => ?_, fun i hi _ => ⟨i - 1, i - 1, le_rfl, by omega, ?_⟩⟩
  · exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  · rw [← two_mul, ← pow_succ']; congr 1; omega

lemma chain_two (e f : ℕ) (hf : f < e) :
    IsAddChain (2 ^ e + 2 ^ f) (e + 1) (fun i => if i ≤ e then 2 ^ i else 2 ^ e + 2 ^ f) := by
  refine ⟨by simp, by simp, fun i hi => ?_, fun i hi1 hi2 => ?_⟩
  · by_cases h : i + 1 ≤ e
    · have : i ≤ e := by omega
      simp only [this, h, if_true]
      exact Nat.pow_lt_pow_right (by norm_num) (by omega)
    · have : i = e := by omega
      subst this
      simp
  · by_cases h : i ≤ e
    · refine ⟨i - 1, i - 1, le_rfl, by omega, ?_⟩
      have h' : i - 1 ≤ e := by omega
      simp only [h, h', if_true]
      rw [← two_mul, ← pow_succ']; congr 1; omega
    · have : i = e + 1 := by omega
      subst this
      refine ⟨e, f, by omega, by omega, ?_⟩
      have : f ≤ e := by omega
      simp [this]

theorem OMA.solution : type_of% @OMA.S_mo_434721.main := by
  have part1 : ∀ n r a, IsAddChain n r a → Nat.log 2 n ≤ r := by
    intro n r a h
    have := chain_le n r a h r le_rfl
    rw [h.2.1] at this
    calc Nat.log 2 n ≤ Nat.log 2 (2 ^ r) := Nat.log_mono_right this
      _ = r := Nat.log_pow (by norm_num) r
  refine ⟨part1, ?_, ?_⟩
  · intro n hn
    constructor
    · intro hc
      by_cases hne : {r | ∃ a, IsAddChain n r a}.Nonempty
      · obtain ⟨a, ha⟩ := Nat.sInf_mem hne
        have h1 := chain_le _ _ a ha _ le_rfl
        rw [ha.2.1] at h1
        have h2 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
        refine ⟨Nat.log 2 n, ?_⟩
        have : sInf {r | ∃ a, IsAddChain n r a} = Nat.log 2 n := hc
        rw [this] at h1
        omega
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        have : chainLength n = 0 := by simp [chainLength, hne]
        have h0 : Nat.log 2 n = 0 := by rw [← hc, this]
        have : n < 2 := by
          rcases Nat.log_eq_zero_iff.mp h0 with h | h
          · exact h
          · omega
        exact ⟨0, by omega⟩
    · rintro ⟨e, rfl⟩
      have hne : {r | ∃ a, IsAddChain (2 ^ e) r a}.Nonempty := ⟨e, _, chain_pow e⟩
      obtain ⟨a, ha⟩ := Nat.sInf_mem hne
      have h1 := part1 _ _ a ha
      have h2 : chainLength (2 ^ e) ≤ e := Nat.sInf_le ⟨_, chain_pow e⟩
      rw [Nat.log_pow (by norm_num)] at *
      show chainLength (2 ^ e) = e
      have : chainLength (2 ^ e) = sInf {r | ∃ a, IsAddChain (2 ^ e) r a} := rfl
      omega
  · intro e f hf
    have hlog : Nat.log 2 (2 ^ e + 2 ^ f) = e := by
      apply Nat.log_eq_of_pow_le_of_lt_pow
      · exact Nat.le_add_right _ _
      · have : 2 ^ f < 2 ^ e := Nat.pow_lt_pow_right (by norm_num) hf
        rw [pow_succ]; omega
    rw [hlog]
    have hne : {r | ∃ a, IsAddChain (2 ^ e + 2 ^ f) r a}.Nonempty := ⟨e + 1, _, chain_two e f hf⟩
    have hle : chainLength (2 ^ e + 2 ^ f) ≤ e + 1 := Nat.sInf_le ⟨_, chain_two e f hf⟩
    obtain ⟨a, ha⟩ := Nat.sInf_mem hne
    have h1 := part1 _ _ a ha
    rw [hlog] at h1
    have h2 := chain_le _ _ a ha _ le_rfl
    rw [ha.2.1] at h2
    have hc : chainLength (2 ^ e + 2 ^ f) = sInf {r | ∃ a, IsAddChain (2 ^ e + 2 ^ f) r a} := rfl
    have hfe : 2 ^ f > 0 := by positivity
    by_contra hne2
    have : chainLength (2 ^ e + 2 ^ f) = e := by omega
    rw [hc] at this
    rw [this] at h2
    omega
