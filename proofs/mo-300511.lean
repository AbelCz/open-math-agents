import OMAStatements.S_mo_300511
import Mathlib

open OMA.S_mo_300511 Finset

noncomputable section

def son18W (d : ℕ) (x : ℝ) : ℝ := ∑ j ∈ range (d + 1), x ^ ((d : ℤ) - 2 * (j : ℤ))

theorem son18_base (p : Fin 2 → ℕ) (hp : Antitone p) (N : ℕ) (hN : p 0 ≤ N) (x : ℝ) (hx : x ≠ 0) :
    tableauSchur 2 (letters x x⁻¹ 0) p =
      ∑ d ∈ range (N + 1), (OMA.S_mo_300511.multiplicity d 0 p : ℝ) * son18W d x := by
  have h01 : p 1 ≤ p 0 := hp (by decide)
  have hR : ∑ d ∈ range (N + 1), (OMA.S_mo_300511.multiplicity d 0 p : ℝ) * son18W d x = son18W (p 0 - p 1) x := by
    simp only [OMA.S_mo_300511.multiplicity]
    rw [Finset.sum_eq_single (p 0 - p 1)]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · intro h
      exfalso; apply h
      simp; omega
  rw [hR]
  simp only [letters, tableauSchur, son18W]
  have e1 : ∀ c : Extensions p,
      (∑ c', (1:ℝ) * ![x, x⁻¹] (Fin.last 0).castSucc ^ (∑ i, child p c i - ∑ i, child (child p c) c' i)) *
        ![x, x⁻¹] (Fin.last 1) ^ (∑ i, p i - ∑ i, child p c i)
      = x ^ (p 1 + (c 0).val) * (x⁻¹) ^ (p 0 + p 1 - (p 1 + (c 0).val)) := by
    intro c
    simp [child, Fin.sum_univ_two]
  rw [Finset.sum_congr rfl (fun c _ => e1 c)]
  have e2 : ∑ c : Extensions p, x ^ (p 1 + (c 0).val) * (x⁻¹) ^ (p 0 + p 1 - (p 1 + (c 0).val))
      = ∑ c : Fin (p 0 - p 1 + 1), x ^ (p 1 + c.val) * (x⁻¹) ^ (p 0 + p 1 - (p 1 + c.val)) := by
    let e : Extensions p ≃ Fin (p 0 - p 1 + 1) :=
      { toFun := fun c => c 0
        invFun := fun a i => Fin.cast (by obtain rfl : i = 0 := Subsingleton.elim _ _; rfl) a
        left_inv := fun c => by
          funext i
          obtain rfl : i = 0 := Subsingleton.elim _ _
          rfl
        right_inv := fun a => rfl }
    exact Fintype.sum_equiv e _ _ (fun c => rfl)
  rw [e2]
  rw [Fin.sum_univ_eq_sum_range (fun c => x ^ (p 1 + c) * (x⁻¹) ^ (p 0 + p 1 - (p 1 + c))) (p 0 - p 1 + 1)]
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  obtain ⟨m, hm⟩ : ∃ m, p 0 = p 1 + m := ⟨p 0 - p 1, by omega⟩
  have e3 : p 0 - p 1 = m := by omega
  rw [e3] at hj ⊢
  rw [hm]
  have e5 : p 1 + m + p 1 - (p 1 + (m + 1 - 1 - j)) = p 1 + j := by omega
  have e6 : m + 1 - 1 - j = m - j := by omega
  rw [e5, e6, inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hx]
  congr 1
  push_cast
  omega

theorem son18_child_le {n : ℕ} (p : Fin (n + 1) → ℕ) (hp : Antitone p) (c : Extensions p) (i : Fin n) :
    child p c i ≤ p i.castSucc := by
  have := (c i).isLt
  have h := hp (Fin.castSucc_lt_succ (i := i)).le
  simp only [child]
  omega

theorem son18_child_anti {n : ℕ} (p : Fin (n + 2) → ℕ) (hp : Antitone p) (c : Extensions p) :
    Antitone (child p c) := by
  rw [Fin.antitone_iff_succ_le]
  intro i
  have h1 := son18_child_le p hp c i.succ
  have h2 : p i.castSucc.succ ≤ child p c i.castSucc := by simp [child]
  have h3 : i.succ.castSucc = i.castSucc.succ := Fin.succ_castSucc i
  rw [h3] at h1
  exact h1.trans h2

theorem son18_key (r : ℕ) : ∀ (p : Fin (r + 2) → ℕ), Antitone p → ∀ N : ℕ, p 0 ≤ N →
    ∀ x : ℝ, x ≠ 0 → tableauSchur (r + 2) (letters x x⁻¹ r) p =
      ∑ d ∈ range (N + 1), (OMA.S_mo_300511.multiplicity d r p : ℝ) * son18W d x := by
  induction r with
  | zero => intro p hp N hN x hx; exact son18_base p hp N hN x hx
  | succ r ih =>
    intro p hp N hN x hx
    have step : tableauSchur (r + 1 + 2) (letters x x⁻¹ (r + 1)) p =
        ∑ c : Extensions p, tableauSchur (r + 2) (letters x x⁻¹ r) (child p c) := by
      simp only [letters, tableauSchur]
      apply Finset.sum_congr rfl
      intro c _
      simp [Fin.snoc_castSucc, Fin.snoc_last]
    rw [step]
    have step2 : ∀ c : Extensions p, tableauSchur (r + 2) (letters x x⁻¹ r) (child p c) =
        ∑ d ∈ range (N + 1), (OMA.S_mo_300511.multiplicity d r (child p c) : ℝ) * son18W d x := by
      intro c
      apply ih _ (son18_child_anti p hp c) N _ x hx
      exact (son18_child_le p hp c 0).trans hN
    rw [Finset.sum_congr rfl (fun c _ => step2 c), Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d _
    simp only [OMA.S_mo_300511.multiplicity, Nat.cast_sum, Finset.sum_mul]

theorem son18_sumsq (a : ℝ) (n : ℕ) :
    6 * ∑ j ∈ range (n + 1), (a - 2 * (j : ℝ)) ^ 2 =
      6 * ((n : ℝ) + 1) * a ^ 2 - 12 * a * n * (n + 1) + 4 * n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem son18_choose (d : ℕ) : (6 : ℝ) * (Nat.choose (d + 2) 3 : ℕ) = d * (d + 1) * (d + 2) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h : Nat.choose (d + 1 + 2) 3 = Nat.choose (d + 2) 2 + Nat.choose (d + 2) 3 :=
      Nat.choose_succ_succ' (d + 2) 2
    rw [h]
    push_cast
    have h2 := Nat.cast_choose_two ℝ (d + 2)
    push_cast at h2 ih ⊢
    rw [mul_add, ih, h2]
    ring

theorem son18_euler {ι : Type*} (s : Finset ι) (a : ι → ℝ) (e : ι → ℤ) (x : ℝ) (hx : x ≠ 0) :
    euler (fun y : ℝ => ∑ i ∈ s, a i * y ^ (e i)) x = ∑ i ∈ s, (a i * (e i : ℝ)) * x ^ (e i) := by
  have hd : HasDerivAt (fun y : ℝ => ∑ i ∈ s, a i * y ^ (e i))
      (∑ i ∈ s, a i * ((e i : ℝ) * x ^ (e i - 1))) x := by
    apply HasDerivAt.fun_sum
    intro i _
    exact (hasDerivAt_zpow (e i) x (Or.inl hx)).const_mul (a i)
  unfold euler
  rw [hd.deriv, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have : x * x ^ (e i - 1) = x ^ (e i) := by
    rw [mul_comm, ← zpow_add_one₀ hx]; simp
  calc x * (a i * ((e i : ℝ) * x ^ (e i - 1))) = (a i * (e i : ℝ)) * (x * x ^ (e i - 1)) := by ring
    _ = _ := by rw [this]

theorem son18_main (r : ℕ) (p : Fin (r + 2) → ℕ) (hp : Antitone p) :
    euler (euler (fun x : ℝ => tableauSchur (r + 2) (letters x x⁻¹ r) p)) 1 / 2 =
      ((∑ d ∈ range (p 0 + 1), OMA.S_mo_300511.multiplicity d r p * (d + 2).choose 3 : ℕ) : ℝ) := by
  set N := p 0 with hN
  let ι := Σ _ : ℕ, ℕ
  let S : Finset ι := (range (N + 1)).sigma (fun d => range (d + 1))
  let m : ℕ → ℝ := fun d => (OMA.S_mo_300511.multiplicity d r p : ℝ)
  let a : ι → ℝ := fun i => m i.1
  let e : ι → ℤ := fun i => (i.1 : ℤ) - 2 * (i.2 : ℤ)
  let H0 : ℝ → ℝ := fun y => ∑ i ∈ S, a i * y ^ (e i)
  let H1 : ℝ → ℝ := fun y => ∑ i ∈ S, (a i * (e i : ℝ)) * y ^ (e i)
  have hF : ∀ x : ℝ, x ≠ 0 → tableauSchur (r + 2) (letters x x⁻¹ r) p = H0 x := by
    intro x hx
    rw [son18_key r p hp N le_rfl x hx]
    simp only [H0, S, son18W, a, e, m, Finset.mul_sum]
    rw [Finset.sum_sigma]
  have hnz : ∀ᶠ x : ℝ in nhds 1, x ≠ 0 := by
    have : IsOpen {x : ℝ | x ≠ 0} := isOpen_ne
    exact this.mem_nhds (by norm_num)
  have h1 : (fun x : ℝ => tableauSchur (r + 2) (letters x x⁻¹ r) p) =ᶠ[nhds 1] H0 :=
    hnz.mono (fun x hx => hF x hx)
  have h2 : euler (fun x : ℝ => tableauSchur (r + 2) (letters x x⁻¹ r) p) =ᶠ[nhds 1] H1 := by
    have h3 := h1.deriv
    filter_upwards [h3, hnz] with x hx1 hx2
    have := son18_euler S a e x hx2
    unfold euler at this ⊢
    rw [hx1]
    exact this
  have h4 : euler (euler (fun x : ℝ => tableauSchur (r + 2) (letters x x⁻¹ r) p)) 1 =
      euler H1 1 := by
    calc euler (euler (fun x : ℝ => tableauSchur (r + 2) (letters x x⁻¹ r) p)) 1
        = 1 * deriv (euler (fun x : ℝ => tableauSchur (r + 2) (letters x x⁻¹ r) p)) 1 := rfl
      _ = 1 * deriv H1 1 := by rw [h2.deriv_eq]
      _ = euler H1 1 := rfl
  rw [h4]
  rw [show euler H1 1 = ∑ i ∈ S, ((a i * (e i : ℝ)) * (e i : ℝ)) * (1:ℝ) ^ (e i) from
    son18_euler S (fun i => a i * (e i : ℝ)) e 1 one_ne_zero]
  simp only [one_zpow, mul_one, S]
  rw [Finset.sum_sigma]
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d _
  have hsq := son18_sumsq (d : ℝ) d
  have hch := son18_choose d
  simp only [a, e, m]
  have hS : ∑ j ∈ range (d + 1), ((d : ℝ) - 2 * (j : ℝ)) ^ 2 = 2 * (((d + 2).choose 3 : ℕ) : ℝ) := by
    linear_combination (hsq - 2 * hch) / 6
  have hT : ∑ x ∈ range (d + 1), (OMA.S_mo_300511.multiplicity d r p : ℝ) * ((((d : ℤ) - 2 * (x : ℤ) : ℤ)) : ℝ) *
      ((((d : ℤ) - 2 * (x : ℤ) : ℤ)) : ℝ) =
      (OMA.S_mo_300511.multiplicity d r p : ℝ) * ∑ j ∈ range (d + 1), ((d : ℝ) - 2 * (j : ℝ)) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    push_cast
    ring
  rw [hT, hS]
  ring

end

theorem OMA.solution : type_of% @OMA.S_mo_300511.main := by
  intro r p hp
  exact son18_main r p hp
