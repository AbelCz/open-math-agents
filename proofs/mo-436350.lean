import OMAStatements.S_mo_436350

-- Problem: Ways to tell from residues modulo prime factors if $z$ is below half point
-- Upstream: formal-conjectures statements/mo-436350.lean:0 (declaration OMA.S_mo_436350.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.


open OMA.S_mo_436350

lemma son44_combine (N : ℕ) (hN : 0 < N) (l : List ℕ) (h : ∀ a ∈ l, a < N) :
    combine N l = l.sum % N := by
  induction l with
  | nil => simp [combine]
  | cons a t ih =>
    have ht : ∀ x ∈ t, x < N := fun x hx => h x (List.mem_cons_of_mem _ hx)
    have ha : a < N := h a List.mem_cons_self
    simp only [combine, ih ht, List.sum_cons]
    have h1 : t.sum % N < N := Nat.mod_lt _ hN
    have h2 : (a + t.sum) % N = (a + t.sum % N) % N := (Nat.add_mod_mod a t.sum N).symm
    rw [h2]
    generalize t.sum % N = m at h1 ⊢
    by_cases hle : N ≤ a + m
    · rw [if_pos hle, Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (by omega)]
    · rw [if_neg hle, Nat.mod_eq_of_lt (by omega)]

theorem OMA.solution : type_of% @OMA.S_mo_436350.main := by
  intro k p hp hc hpo N z hz0 hzN
  have hNdef : ((List.finRange k).map p).prod = N := by
    simp [N, List.ofFn_eq_map]
  have hNpos : 0 < N := by omega
  have hco : (List.finRange k).Pairwise (Function.onFun Nat.Coprime p) := hc
  have hlt : ∀ i, lookup p hp hc i (z % p i) < N := by
    intro i
    unfold lookup
    rw [← hNdef]
    exact Nat.chineseRemainderOfList_lt_prod _ _ _ _ (fun j _ => hp j)
  have hmod : ∀ i j, lookup p hp hc i (z % p i) % p j = (if j = i then z % p i else 0) % p j := by
    intro i j
    unfold lookup
    exact (Nat.chineseRemainderOfList (fun j => if j = i then z % p i else 0) p (List.finRange k) hco).prop
      j (List.mem_finRange j)
  set S := ∑ i, lookup p hp hc i (z % p i) with hS
  have hSj : ∀ j, S % p j = z % p j := by
    intro j
    rw [hS, Finset.sum_nat_mod]
    simp only [hmod]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [Ne.symm hij]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hSN : S ≡ z [MOD N] := by
    rw [← hNdef]
    exact (Nat.modEq_list_map_prod_iff hco).mpr (fun j _ => hSj j)
  have hcomb : combine N (List.ofFn (fun i => lookup p hp hc i (z % p i))) = z := by
    rw [son44_combine N hNpos _ (by simpa using hlt)]
    rw [List.sum_ofFn]
    show S % N = z
    rw [hSN]
    exact Nat.mod_eq_of_lt hzN
  rw [hcomb]
  have hodd : Odd N := by
    rw [← Nat.coprime_two_left, ← hNdef]
    rw [Nat.coprime_list_prod_right_iff]
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact Nat.coprime_two_left.mpr (hpo i).2
  obtain ⟨r, hr⟩ := hodd
  omega
