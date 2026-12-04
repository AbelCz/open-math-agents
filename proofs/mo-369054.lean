import OMAStatements.S_mo_369054

-- Problem: Periodics of Coxeter matrices for truncated Nakayama algebras
-- Upstream: formal-conjectures statements/mo-369054.lean:0 (declaration OMA.S_mo_369054.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.Aux369054
open OMA.S_mo_369054 Matrix

def M' (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := fun l j =>
  (if l.val + 1 = j.val then 1 else 0) + (if l.val + 1 = n then -1 else 0)

lemma sum_last {n : ℕ} (hn : 1 ≤ n) (f : Fin n → ℤ) :
    ∑ l : Fin n, (if l.val + 1 = n then f l else 0) = f ⟨n - 1, by omega⟩ := by
  rw [Finset.sum_eq_single ⟨n - 1, by omega⟩]
  · rw [if_pos]; show n - 1 + 1 = n; omega
  · intro b _ hb
    rw [if_neg]; intro h; apply hb; ext; show b.val = n - 1; omega
  · intro h; exact absurd (Finset.mem_univ _) h

lemma sum_shift {n : ℕ} (j : Fin n) (f : Fin n → ℤ) :
    ∑ l : Fin n, (if l.val + 1 = j.val then f l else 0)
      = if h : 0 < j.val then f ⟨j.val - 1, by have := j.isLt; omega⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j.val - 1, by have := j.isLt; omega⟩]
    · rw [if_pos]; show j.val - 1 + 1 = j.val; omega
    · intro b _ hb
      rw [if_neg]; intro h'; apply hb; ext; show b.val = j.val - 1; omega
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · apply Finset.sum_eq_zero; intro l _; rw [if_neg]; omega

lemma C_mul_M' {n : ℕ} (hn : 1 ≤ n) : C n * M' n = -(C n)ᵀ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.neg_apply, Matrix.transpose_apply, C, M']
  have e : ∀ l : Fin n, (if i ≤ l then (1:ℤ) else 0) *
      ((if l.val + 1 = j.val then 1 else 0) + (if l.val + 1 = n then -1 else 0))
      = (if l.val + 1 = j.val then (if i ≤ l then (1:ℤ) else 0) else 0)
        + (if l.val + 1 = n then (if i ≤ l then (-1:ℤ) else 0) else 0) := by
    intro l; split_ifs <;> simp
  simp only [e, Finset.sum_add_distrib]
  rw [sum_last hn, sum_shift]
  have hi := i.isLt
  have hj := j.isLt
  simp only [Fin.le_def]
  split_ifs <;> omega

def D (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := fun l j =>
  (if l = j then 1 else 0) + (if l.val + 1 = j.val then -1 else 0)

lemma C_mul_D (n : ℕ) : C n * D n = 1 := by
  ext i j
  simp only [Matrix.mul_apply, C, D]
  have e : ∀ l : Fin n, (if i ≤ l then (1:ℤ) else 0) *
      ((if l = j then 1 else 0) + (if l.val + 1 = j.val then -1 else 0))
      = (if l = j then (if i ≤ l then (1:ℤ) else 0) else 0)
        + (if l.val + 1 = j.val then (if i ≤ l then (-1:ℤ) else 0) else 0) := by
    intro l; split_ifs <;> simp
  simp only [e, Finset.sum_add_distrib]
  rw [sum_shift, Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ _)]
  have hi := i.isLt
  have hj := j.isLt
  simp only [Fin.le_def, Matrix.one_apply, Fin.ext_iff]
  split_ifs <;> omega

lemma M_eq {n : ℕ} (hn : 1 ≤ n) : M n = M' n := by
  have hinv : (C n)⁻¹ = D n := Matrix.inv_eq_right_inv (C_mul_D n)
  have hDC : D n * C n = 1 := mul_eq_one_comm.mp (C_mul_D n)
  have h : (C n).transpose = -(C n * M' n) := by rw [C_mul_M' hn, neg_neg]
  unfold M
  rw [hinv, h, Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc, hDC, Matrix.one_mul]

def J (n : ℕ) : Matrix (Fin (n+1)) (Fin n) ℤ :=
  fun c j => if c.val = n then -1 else if c.val = j.val then 1 else 0
def Q (n : ℕ) : Matrix (Fin n) (Fin (n+1)) ℤ := fun i a => if a = i.castSucc then 1 else 0
def R (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℤ := fun a b => if b = a + 1 then 1 else 0

lemma Q_mul (n : ℕ) (A : Matrix (Fin (n+1)) (Fin n) ℤ) (i j : Fin n) :
    (Q n * A) i j = A i.castSucc j := by
  simp [Matrix.mul_apply, Q]

lemma sh_succ (n k : ℕ) (a : Fin (n+1)) :
    a + Fin.ofNat (n+1) (k+1) = a + Fin.ofNat (n+1) k + 1 := by
  ext
  simp [Fin.val_add, Nat.add_mod, add_assoc]

lemma R_pow (n k : ℕ) (a b : Fin (n+1)) :
    (R n ^ k) a b = if b = a + Fin.ofNat (n+1) k then 1 else 0 := by
  induction k generalizing b with
  | zero =>
    have h0 : Fin.ofNat (n+1) 0 = 0 := rfl
    rw [h0, add_zero, pow_zero, Matrix.one_apply]
    simp only [eq_comm]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, sh_succ]
    simp only [ih, R, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma R_mul_J {n : ℕ} (hn : 1 ≤ n) : R n * J n = J n * M' n := by
  ext a j
  have hR : (R n * J n) a j = J n (a+1) j := by simp [Matrix.mul_apply, R]
  have e : ∀ l : Fin n, J n a l * M' n l j
      = (if l.val + 1 = j.val then J n a l else 0) + (if l.val + 1 = n then -J n a l else 0) := by
    intro l; simp only [M']; split_ifs <;> simp
  rw [hR, Matrix.mul_apply]
  simp only [e, Finset.sum_add_distrib]
  rw [sum_last hn, sum_shift]
  have hj := j.isLt
  have ha := a.isLt
  have hv : (a+1).val = if a.val = n then 0 else a.val + 1 := by
    rw [Fin.val_add_one]; simp [Fin.ext_iff]
  simp only [J, hv]
  split_ifs <;> omega

lemma pow_rel {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : R n ^ k * J n = J n * M' n ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, R_mul_J hn, Matrix.mul_assoc,
      ← pow_succ']

lemma Q_mul_J (n : ℕ) : Q n * J n = 1 := by
  ext i j
  rw [Q_mul]
  have := i.isLt
  simp only [J, Matrix.one_apply, Fin.ext_iff, Fin.val_castSucc]
  split_ifs <;> omega

lemma M'_pow {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (i j : Fin n) :
    (M' n ^ k) i j = J n (i.castSucc + Fin.ofNat (n+1) k) j := by
  have h : M' n ^ k = Q n * (R n ^ k * J n) := by
    rw [pow_rel hn, ← Matrix.mul_assoc, Q_mul_J, Matrix.one_mul]
  rw [h, Q_mul, Matrix.mul_apply]
  simp [R_pow]

end OMA.Aux369054

theorem OMA.solution : type_of% @OMA.S_mo_369054.main := by
  intro n hn
  rw [OMA.Aux369054.M_eq hn]
  constructor
  · ext i j
    rw [OMA.Aux369054.M'_pow hn]
    have h0 : Fin.ofNat (n+1) (n+1) = 0 := Fin.ofNat_self
    rw [h0, add_zero]
    have := i.isLt
    simp only [OMA.Aux369054.J, Matrix.one_apply, Fin.ext_iff, Fin.val_castSucc]
    split_ifs <;> omega
  · intro k hk1 hk2 h
    have h2 := congrFun (congrFun h ⟨n - k, by omega⟩) ⟨n - k, by omega⟩
    rw [OMA.Aux369054.M'_pow hn] at h2
    have hv : ((⟨n - k, by omega⟩ : Fin n).castSucc + Fin.ofNat (n+1) k).val = n := by
      rw [Fin.val_add, Fin.val_ofNat]
      simp only [Fin.val_castSucc]
      rw [Nat.mod_eq_of_lt (by omega : k < n + 1), Nat.sub_add_cancel hk2,
        Nat.mod_eq_of_lt (by omega)]
    simp only [OMA.Aux369054.J, hv] at h2
    simp at h2
