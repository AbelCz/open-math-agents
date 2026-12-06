import OMAStatements.S_arxiv_2403_03754

-- Problem: Twisted Knots and the Perturbed Alexander Invariant
-- Upstream: formal-conjectures statements/arxiv-2403.03754.lean:0 (declaration OMA.S_arxiv_2403_03754.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace Son65
open OMA.S_arxiv_2403_03754 Polynomial


noncomputable def Rm (n m : ℕ) : Matrix (Fin n) (Fin n) ℤ[X] := fun i j =>
  if (i:ℕ)=0 then (if (j:ℕ) < m then X^(j:ℕ)*(1-X) else if (j:ℕ)=m then X^m else 0)
  else if (i:ℕ) ≤ m then (if (j:ℕ) + 1 = i then 1 else 0) else if (i:ℕ)=(j:ℕ) then 1 else 0

lemma sig_other (n m : ℕ) (l j : Fin n) (h1 : (j:ℕ) ≠ m) (h2 : (j:ℕ) ≠ m+1) :
    sigma n (m+1) l j = if l = j then 1 else 0 := by
  unfold sigma
  have e : (l = j) ↔ ((l:ℕ) = j) := Fin.ext_iff
  simp only [e]
  split_ifs <;> first | rfl | omega

lemma sig_m (n m : ℕ) (l j : Fin n) (h1 : (j:ℕ) = m) :
    sigma n (m+1) l j = if (l:ℕ) = m then 1 - X else if (l:ℕ) = m + 1 then 1 else 0 := by
  unfold sigma
  split_ifs <;> first | rfl | omega

lemma sig_m1 (n m : ℕ) (l j : Fin n) (h1 : (j:ℕ) = m + 1) :
    sigma n (m+1) l j = if (l:ℕ) = m then X else 0 := by
  unfold sigma
  split_ifs <;> first | rfl | omega

lemma Rm_step (n m : ℕ) (hm : m + 1 < n) : Rm n m * sigma n (m+1) = Rm n (m+1) := by
  have hm0 : m < n := by omega
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_apply]
  by_cases hj1 : (j:ℕ) = m
  · rw [Finset.sum_eq_add (⟨m,hm0⟩ : Fin n) ⟨m+1,hm⟩ (by simp [Fin.ext_iff])]
    · rw [sig_m n m _ j hj1, sig_m n m _ j hj1]
      simp only [Rm, hj1]
      split_ifs <;> first | ring1 | (exfalso; omega) | (simp only [show (j:ℕ) = n-1 by omega, hX]; ring1)
    · intro c _ hc
      rw [sig_m n m _ j hj1]
      have h1 : (c:ℕ) ≠ m := fun e => hc.1 (Fin.ext e)
      have h2 : (c:ℕ) ≠ m+1 := fun e => hc.2 (Fin.ext e)
      simp [h1, h2]
    · simp
    · simp
  by_cases hj2 : (j:ℕ) = m + 1
  · rw [Finset.sum_eq_single (⟨m,hm0⟩ : Fin n)]
    · rw [sig_m1 n m _ j hj2]
      simp only [Rm, hj2]
      split_ifs <;> first | ring1 | (exfalso; omega) | (simp only [show (j:ℕ) = n-1 by omega, hX]; ring1)
    · intro c _ hc
      rw [sig_m1 n m _ j hj2]
      have h1 : (c:ℕ) ≠ m := fun e => hc (Fin.ext e)
      simp [h1]
    · simp
  · rw [Finset.sum_congr rfl (fun l _ => by rw [sig_other n m l j hj1 hj2])]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp only [Rm]
    split_ifs <;> first | ring1 | (exfalso; omega) | (simp only [show (j:ℕ) = n-1 by omega, hX]; ring1)

lemma prod_eq (n : ℕ) : ∀ m, m + 1 ≤ n → 
    ((List.range m).map (fun k => sigma n (k + 1))).prod = Rm n m := by
  intro m
  induction m with
  | zero =>
    intro _
    refine Matrix.ext fun i j => ?_
    simp only [Rm, List.range_zero, List.map_nil, List.prod_nil, Matrix.one_apply, Fin.ext_iff]
    split_ifs <;> first | rfl | (exfalso; omega)
  | succ m ih =>
    intro h
    rw [List.range_succ, List.map_append, List.prod_append, ih (by omega)]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    exact Rm_step n m (by omega)

lemma mulP (n : ℕ) (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℤ[X]) (i j : Fin n) :
    (M * Rm n (n-1)) i j = M i ⟨0, hn⟩ * Rm n (n-1) ⟨0, hn⟩ j +
      (if h : (j:ℕ) + 1 < n then M i ⟨(j:ℕ)+1, h⟩ else 0) := by
  rw [Matrix.mul_apply]
  by_cases h : (j:ℕ) + 1 < n
  · rw [Finset.sum_eq_add (⟨0,hn⟩ : Fin n) ⟨(j:ℕ)+1,h⟩ (by simp [Fin.ext_iff])]
    · simp only [h, dif_pos]
      congr 1
      simp only [Rm]
      split_ifs <;> first | ring1 | (exfalso; omega)
    · intro c _ hc
      have h1 : (c:ℕ) ≠ 0 := fun e => hc.1 (Fin.ext e)
      have h2 : (c:ℕ) ≠ j+1 := fun e => hc.2 (Fin.ext e)
      have : Rm n (n-1) c j = 0 := by
        simp only [Rm]
        split_ifs <;> first | rfl | (exfalso; omega)
      simp [this]
    · simp
    · simp
  · rw [Finset.sum_eq_single (⟨0,hn⟩ : Fin n)]
    · simp [h]
    · intro c _ hc
      have h1 : (c:ℕ) ≠ 0 := fun e => hc (Fin.ext e)
      have : Rm n (n-1) c j = 0 := by
        simp only [Rm]
        have := c.2
        split_ifs <;> first | rfl | (exfalso; omega)
      simp [this]
    · simp

noncomputable def Pk (n k : ℕ) : Matrix (Fin n) (Fin n) ℤ[X] := fun i j =>
  (if (i:ℕ) = (j:ℕ) + k then 1 else 0) +
  (if (i:ℕ) < k then (X^(j:ℕ) * (1 - X) + if (j:ℕ) + k = n + i then X^n else 0) else 0)

set_option maxHeartbeats 4000000 in
lemma pow_eq (n : ℕ) (hn : 0 < n) : ∀ k, k ≤ n → (Rm n (n-1)) ^ k = Pk n k := by
  intro k
  induction k with
  | zero =>
    intro _
    refine Matrix.ext fun i j => ?_
    simp [Pk, Matrix.one_apply, Fin.ext_iff]
  | succ k ih =>
    intro hk
    rw [pow_succ, ih (by omega)]
    refine Matrix.ext fun i j => ?_
    rw [mulP n hn]
    have hX : (X:ℤ[X])^n = X^(n-1) * X := by rw [← pow_succ, Nat.sub_add_cancel hn]
    by_cases h : (j:ℕ) + 1 < n
    · simp only [h, dif_pos, Pk, Rm]
      split_ifs <;> first | ring1 | (exfalso; omega) | (simp only [show (j:ℕ) = n-1 by omega, hX]; ring1)
    · simp only [h, dif_neg, not_false_eq_true, add_zero, Pk, Rm]
      split_ifs <;> first | ring1 | (exfalso; omega) | (simp only [show (j:ℕ) = n-1 by omega, hX]; ring1)

theorem main_thm : ∀ n : ℕ, 2 ≤ n → ∀ i j : Fin n,
    fullTwist n i j =
      if i = j then 1 - (1 - X) * ∑ m ∈ Finset.univ.erase i, (X : ℤ[X]) ^ (m : ℕ)
      else X ^ (j : ℕ) * (1 - X) := by
  intro n hn i j
  have hn0 : 0 < n := by omega
  have hP : fullTwist n = Pk n n := by
    unfold fullTwist
    rw [prod_eq n (n-1) (by omega)]
    exact pow_eq n hn0 n le_rfl
  rw [hP]
  have hs : ∑ m ∈ Finset.univ.erase i, (X : ℤ[X]) ^ (m : ℕ) * (1 - X) = 1 - X^n - X^(i:ℕ) * (1 - X) := by
    rw [← Finset.sum_mul, Finset.sum_erase_eq_sub (Finset.mem_univ i),
      Fin.sum_univ_eq_sum_range (fun m => (X : ℤ[X]) ^ m) n, sub_mul, geom_sum_mul_neg]
  have hs2 : (1 - X) * ∑ m ∈ Finset.univ.erase i, (X : ℤ[X]) ^ (m : ℕ) =
      1 - X^n - X^(i:ℕ) * (1 - X) := by
    rw [mul_comm, Finset.sum_mul]; exact hs
  simp only [Pk]
  have hi := i.2
  have hj := j.2
  by_cases h : i = j
  · subst h
    rw [hs2]
    split_ifs <;> first | ring1 | (exfalso; omega)
  · have h' : (i:ℕ) ≠ j := fun e => h (Fin.ext e)
    rw [if_neg h]
    split_ifs <;> first | ring1 | (exfalso; omega)

end Son65

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_03754.main := by
  exact Son65.main_thm
