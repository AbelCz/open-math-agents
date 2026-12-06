import OMAStatements.S_arxiv_1904_11237

namespace Son70

noncomputable def betaF (f : ℝ) : ℝ := if f ≤ 1/2 then f/5 else 1/10 + (f-1/2)*(9/5)
noncomputable def gammaF (f : ℝ) : ℝ := if f ≤ 1/10 then 5*f else 1/2 + (f-1/10)*(5/9)

lemma betaF_mem {f : ℝ} (h0 : 0 ≤ f) (h1 : f < 1) : 0 ≤ betaF f ∧ betaF f < 1 := by
  unfold betaF; split_ifs <;> constructor <;> linarith

lemma gammaF_betaF {f : ℝ} (h0 : 0 ≤ f) (h1 : f < 1) : gammaF (betaF f) = f := by
  unfold betaF gammaF
  by_cases h : f ≤ 1/2
  · simp only [h, if_true]
    have : f/5 ≤ 1/10 := by linarith
    simp only [this, if_true]; ring
  · simp only [h, if_false]
    have : ¬ (1/10 + (f-1/2)*(9/5) ≤ 1/10) := by push_neg at h ⊢; linarith
    simp only [this, if_false]; ring

lemma betaF_gammaF {f : ℝ} (h0 : 0 ≤ f) (h1 : f < 1) : betaF (gammaF f) = f := by
  unfold betaF gammaF
  by_cases h : f ≤ 1/10
  · simp only [h, if_true]
    have : 5*f ≤ 1/2 := by linarith
    simp only [this, if_true]; ring
  · simp only [h, if_false]
    have : ¬ (1/2 + (f-1/10)*(5/9) ≤ 1/2) := by push_neg at h ⊢; linarith
    simp only [this, if_false]; ring

lemma gammaF_mem {f : ℝ} (h0 : 0 ≤ f) (h1 : f < 1) : 0 ≤ gammaF f ∧ gammaF f < 1 := by
  unfold gammaF; split_ifs <;> constructor <;> linarith

lemma betaF_mono {f g : ℝ} (h : f ≤ g) : betaF f ≤ betaF g := by
  unfold betaF; split_ifs <;> linarith

noncomputable def Bf (x : ℝ) : ℝ := ⌊x⌋ + betaF (Int.fract x)
noncomputable def Bif (x : ℝ) : ℝ := ⌊x⌋ + gammaF (Int.fract x)

lemma Bf_floor (x : ℝ) : ⌊Bf x⌋ = ⌊x⌋ := by
  have := betaF_mem (Int.fract_nonneg x) (Int.fract_lt_one x)
  unfold Bf
  rw [Int.floor_eq_iff]; constructor <;> push_cast <;> linarith [this.1, this.2]

lemma Bf_fract (x : ℝ) : Int.fract (Bf x) = betaF (Int.fract x) := by
  have := betaF_mem (Int.fract_nonneg x) (Int.fract_lt_one x)
  rw [Int.fract, Bf_floor]; unfold Bf; ring

lemma Bif_floor (x : ℝ) : ⌊Bif x⌋ = ⌊x⌋ := by
  have := gammaF_mem (Int.fract_nonneg x) (Int.fract_lt_one x)
  unfold Bif
  rw [Int.floor_eq_iff]; constructor <;> push_cast <;> linarith [this.1, this.2]

lemma Bif_fract (x : ℝ) : Int.fract (Bif x) = gammaF (Int.fract x) := by
  have := gammaF_mem (Int.fract_nonneg x) (Int.fract_lt_one x)
  rw [Int.fract, Bif_floor]; unfold Bif; ring

lemma Bif_Bf (x : ℝ) : Bif (Bf x) = x := by
  unfold Bif
  rw [Bf_floor, Bf_fract, gammaF_betaF (Int.fract_nonneg x) (Int.fract_lt_one x)]
  have := Int.floor_add_fract x; linarith

lemma Bf_Bif (x : ℝ) : Bf (Bif x) = x := by
  unfold Bf
  rw [Bif_floor, Bif_fract, betaF_gammaF (Int.fract_nonneg x) (Int.fract_lt_one x)]
  have := Int.floor_add_fract x; linarith

lemma Bf_add_one (x : ℝ) : Bf (x + 1) = Bf x + 1 := by
  unfold Bf
  rw [Int.floor_add_one, Int.fract_add_one]; push_cast; ring

lemma Bf_mono : Monotone Bf := by
  intro x y hxy
  have hx := betaF_mem (Int.fract_nonneg x) (Int.fract_lt_one x)
  have hy := betaF_mem (Int.fract_nonneg y) (Int.fract_lt_one y)
  rcases (Int.floor_mono hxy).lt_or_eq with h | h
  · have h1 : ((⌊x⌋ : ℤ) : ℝ) + 1 ≤ ⌊y⌋ := by exact_mod_cast h
    unfold Bf; linarith [hx.2, hy.1]
  · unfold Bf
    have : Int.fract x ≤ Int.fract y := by
      rw [Int.fract, Int.fract, h]; linarith
    have := betaF_mono this
    rw [h]; linarith

noncomputable def Bp : Equiv.Perm ℝ where
  toFun := Bf
  invFun := Bif
  left_inv := Bif_Bf
  right_inv := Bf_Bif


noncomputable def Ap : Equiv.Perm ℝ := Equiv.addRight (1/3 : ℝ)

def Good (σ : Equiv.Perm ℝ) : Prop := Monotone σ ∧ ∀ x, σ (x + 1) = σ x + 1

lemma Good.one : Good 1 := ⟨fun _ _ h => h, fun _ => rfl⟩

lemma Good.mul {σ τ : Equiv.Perm ℝ} (hσ : Good σ) (hτ : Good τ) : Good (σ * τ) :=
  ⟨fun _ _ h => hσ.1 (hτ.1 h), fun x => by
    simp only [Equiv.Perm.mul_apply, hτ.2, hσ.2]⟩

lemma Good.inv {σ : Equiv.Perm ℝ} (hσ : Good σ) : Good σ⁻¹ := by
  have hs : StrictMono σ := hσ.1.strictMono_of_injective σ.injective
  refine ⟨fun x y hxy => ?_, fun x => ?_⟩
  · by_contra h
    push Not at h
    have := hs h
    simp at this
    linarith
  · apply σ.injective
    simp [hσ.2]

lemma Good.add_int {σ : Equiv.Perm ℝ} (hσ : Good σ) (x : ℝ) (k : ℤ) : σ (x + k) = σ x + k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih => push_cast at ih ⊢; rw [← add_assoc, hσ.2, ih]; ring
  | pred n ih =>
    have := hσ.2 (x + ((-(n:ℤ) - 1 : ℤ) : ℝ))
    push_cast at this ih ⊢
    have h2 : x + (-(n:ℝ) - 1) + 1 = x + -(n:ℝ) := by ring
    rw [h2, ih] at this
    linarith

lemma Good.bound {σ : Equiv.Perm ℝ} (hσ : Good σ) (x : ℝ) : |σ x - σ 0 - x| ≤ 1 := by
  have h1 := hσ.add_int 0 ⌊x⌋
  have h2 := hσ.add_int 0 (⌊x⌋ + 1)
  simp only [zero_add] at h1 h2
  push_cast at h2
  have a1 := hσ.1 (Int.floor_le x)
  have a2 := hσ.1 (Int.lt_floor_add_one x).le
  have := Int.floor_le x
  have := Int.lt_floor_add_one x
  rw [abs_le]; constructor <;> linarith

lemma Good.pow {σ : Equiv.Perm ℝ} (hσ : Good σ) (n : ℕ) : Good (σ ^ n) := by
  induction n with
  | zero => simpa using Good.one
  | succ n ih => rw [pow_succ]; exact ih.mul hσ

lemma Good.pow_ge {σ : Equiv.Perm ℝ} (hσ : Good σ) (p : ℤ) (h : (p : ℝ) ≤ σ 0) (n : ℕ) :
    (n : ℝ) * p ≤ (σ ^ n) 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    have := hσ.1 ih
    have h3 := hσ.add_int 0 (n * p)
    simp only [zero_add] at h3
    push_cast at h3
    rw [Nat.cast_succ]
    have e : ((n:ℝ) + 1) * p = n * p + p := by ring
    rw [e]
    linarith

lemma Bf_good : Good Bp := ⟨Bf_mono, Bf_add_one⟩
lemma Ap_good : Good Ap := ⟨fun _ _ h => by simpa [Ap] using h, fun x => by simp [Ap]; ring⟩

noncomputable def gen (b : Bool) : Equiv.Perm ℝ := if b then Bp else Ap

noncomputable def rho : FreeGroup Bool →* Equiv.Perm ℝ := FreeGroup.lift gen
noncomputable def rho' : FreeGroup Bool →* Equiv.Perm ℝ := FreeGroup.lift (fun b => (gen b)⁻¹)

lemma rho_good (g : FreeGroup Bool) : Good (rho g) := by
  induction g using FreeGroup.induction_on with
  | C1 => simpa using Good.one
  | of b =>
    simp only [rho, FreeGroup.lift_apply_of, gen]
    split_ifs
    · exact Bf_good
    · exact Ap_good
  | inv_of b ih => rw [map_inv]; exact ih.inv
  | mul a b ha hb => rw [map_mul]; exact ha.mul hb

lemma rho'_good (g : FreeGroup Bool) : Good (rho' g) := by
  induction g using FreeGroup.induction_on with
  | C1 => simpa using Good.one
  | of b =>
    simp only [rho', FreeGroup.lift_apply_of, gen]
    split_ifs
    · exact Bf_good.inv
    · exact Ap_good.inv
  | inv_of b ih => rw [map_inv]; exact ih.inv
  | mul a b ha hb => rw [map_mul]; exact ha.mul hb


lemma Ap_apply (x : ℝ) : Ap x = x + 1/3 := by simp [Ap]
lemma Api_apply (x : ℝ) : Ap⁻¹ x = x - 1/3 := by
  have : Ap⁻¹ x = x - 1/3 := by
    apply Ap.injective; simp [Ap]
  exact this
lemma Bp_apply (x : ℝ) : Bp x = Bf x := rfl
lemma Bpi_apply (x : ℝ) : Bp⁻¹ x = Bif x := rfl


noncomputable def ga : FreeGroup Bool := FreeGroup.of false
noncomputable def gb : FreeGroup Bool := FreeGroup.of true

noncomputable def hw : FreeGroup Bool :=
  ga * gb * ga * gb⁻¹ * ga * gb⁻¹ * gb⁻¹ * ga * gb * ga * gb⁻¹ * ga * gb⁻¹ * gb⁻¹

lemma ev0 : Bp⁻¹ (0:ℝ) = (0:ℝ) := by
  rw [Bpi_apply]; norm_num [Bif, gammaF, Int.fract]

lemma ev1 : Ap (0:ℝ) = (1/3:ℝ) := by
  rw [Ap_apply]; norm_num

lemma ev2 : Bp⁻¹ (1/3:ℝ) = (17/27:ℝ) := by
  rw [Bpi_apply]; norm_num [Bif, gammaF, Int.fract]

lemma ev3 : Ap (17/27:ℝ) = (26/27:ℝ) := by
  rw [Ap_apply]; norm_num

lemma ev4 : Bp (26/27:ℝ) = (14/15:ℝ) := by
  rw [Bp_apply]; norm_num [Bf, betaF, Int.fract]

lemma ev5 : Ap (14/15:ℝ) = (19/15:ℝ) := by
  rw [Ap_apply]; norm_num

lemma ev6 : Bp⁻¹ (19/15:ℝ) = (43/27:ℝ) := by
  rw [Bpi_apply]; norm_num [Bif, gammaF, Int.fract]

lemma ev7 : Bp⁻¹ (43/27:ℝ) = (431/243:ℝ) := by
  rw [Bpi_apply]; norm_num [Bif, gammaF, Int.fract]

lemma ev8 : Ap (431/243:ℝ) = (512/243:ℝ) := by
  rw [Ap_apply]; norm_num

lemma ev9 : Bp⁻¹ (512/243:ℝ) = (5476/2187:ℝ) := by
  rw [Bpi_apply]; norm_num [Bif, gammaF, Int.fract]

lemma ev10 : Ap (5476/2187:ℝ) = (6205/2187:ℝ) := by
  rw [Ap_apply]; norm_num

lemma ev11 : Bp (6205/2187:ℝ) = (3289/1215:ℝ) := by
  rw [Bp_apply]; norm_num [Bf, betaF, Int.fract]

lemma ev12 : Ap (3289/1215:ℝ) = (3694/1215:ℝ) := by
  rw [Ap_apply]; norm_num

lemma ev13 : Bp (0:ℝ) = (0:ℝ) := by
  rw [Bp_apply]; norm_num [Bf, betaF, Int.fract]

lemma ev14 : Ap⁻¹ (0:ℝ) = (-1/3:ℝ) := by
  rw [Api_apply]; norm_num

lemma ev15 : Bp (-1/3:ℝ) = (-3/5:ℝ) := by
  rw [Bp_apply]; norm_num [Bf, betaF, Int.fract]

lemma ev16 : Ap⁻¹ (-3/5:ℝ) = (-14/15:ℝ) := by
  rw [Api_apply]; norm_num

lemma ev17 : Bp⁻¹ (-14/15:ℝ) = (-2/3:ℝ) := by
  rw [Bpi_apply]; norm_num [Bif, gammaF, Int.fract]

lemma ev18 : Ap⁻¹ (-2/3:ℝ) = (-1:ℝ) := by
  rw [Api_apply]; norm_num

lemma ev19 : Bp (-1:ℝ) = (-1:ℝ) := by
  rw [Bp_apply]; norm_num [Bf, betaF, Int.fract]

lemma ev20 : Ap⁻¹ (-1:ℝ) = (-4/3:ℝ) := by
  rw [Api_apply]; norm_num

lemma ev21 : Bp (-4/3:ℝ) = (-8/5:ℝ) := by
  rw [Bp_apply]; norm_num [Bf, betaF, Int.fract]

lemma ev22 : Ap⁻¹ (-8/5:ℝ) = (-29/15:ℝ) := by
  rw [Api_apply]; norm_num

lemma ev23 : Bp⁻¹ (-29/15:ℝ) = (-5/3:ℝ) := by
  rw [Bpi_apply]; norm_num [Bif, gammaF, Int.fract]

lemma ev24 : Ap⁻¹ (-5/3:ℝ) = (-2:ℝ) := by
  rw [Api_apply]; norm_num

lemma rho_hw : (3 : ℝ) ≤ rho hw 0 := by
  simp only [hw, ga, gb, map_mul, map_inv, rho, FreeGroup.lift_apply_of, gen, Equiv.Perm.mul_apply, Bool.false_eq_true, if_false, if_true, ev0, ev1, ev2, ev3, ev4, ev5, ev6, ev7, ev8, ev9, ev10, ev11, ev12, ev13, ev14, ev15, ev16, ev17, ev18, ev19, ev20, ev21, ev22, ev23, ev24]
  norm_num

lemma rho'_hw : (-2 : ℝ) ≤ rho' hw 0 := by
  simp only [hw, ga, gb, map_mul, map_inv, inv_inv, rho', FreeGroup.lift_apply_of, gen, Equiv.Perm.mul_apply, Bool.false_eq_true, if_false, if_true, ev0, ev1, ev2, ev3, ev4, ev5, ev6, ev7, ev8, ev9, ev10, ev11, ev12, ev13, ev14, ev15, ev16, ev17, ev18, ev19, ev20, ev21, ev22, ev23, ev24]
  norm_num



open OMA.S_arxiv_1904_11237

lemma rho'_pal {p : FreeGroup Bool} (hp : IsPalindrome p) : rho' p = (rho p)⁻¹ := by
  have hL : p.toWord.reverse = p.toWord := hp
  rw [← FreeGroup.mk_toWord (x := p)]
  simp only [rho, rho', FreeGroup.lift_mk]
  rw [List.prod_inv_reverse, List.map_map, ← List.map_reverse, hL]
  congr 1
  apply List.map_congr_left
  rintro ⟨a, b⟩ _
  cases b <;> simp

noncomputable def psi (g : FreeGroup Bool) : ℝ := rho g 0 + rho' g 0

lemma psi_mul (g h : FreeGroup Bool) : psi (g * h) ≤ psi g + psi h + 2 := by
  have e1 := (rho_good g).bound (rho h 0)
  have e2 := (rho'_good g).bound (rho' h 0)
  unfold psi
  simp only [map_mul, Equiv.Perm.mul_apply]
  rw [abs_le] at e1 e2
  linarith [e1.2, e2.2]

lemma psi_pal {p : FreeGroup Bool} (hp : IsPalindrome p) : psi p ≤ 1 := by
  have e := (rho_good p).bound ((rho p)⁻¹ 0)
  unfold psi
  rw [rho'_pal hp]
  have e0 : rho p ((rho p)⁻¹ 0) = 0 := by simp
  rw [e0] at e
  rw [abs_le] at e
  linarith [e.1]

lemma psi_list (xs : List (FreeGroup Bool)) (hx : ∀ h ∈ xs, IsPalindrome h) :
    psi xs.prod ≤ 3 * xs.length := by
  induction xs with
  | nil => simp [psi]
  | cons a l ih =>
    rw [List.prod_cons]
    have h1 := psi_mul a l.prod
    have h2 := psi_pal (hx a (by simp))
    have h3 := ih (fun h hh => hx h (by simp [hh]))
    simp only [List.length_cons]; push_cast; linarith

lemma psi_pow (n : ℕ) : (n : ℝ) ≤ psi (hw ^ n) := by
  unfold psi
  rw [map_pow, map_pow]
  have h1 := (rho_good hw).pow_ge 3 (by simpa using rho_hw) n
  have h2 := (rho'_good hw).pow_ge (-2) (by simpa using rho'_hw) n
  rw [show ((3:ℤ):ℝ) = 3 by norm_num] at h1
  rw [show ((-2:ℤ):ℝ) = -2 by norm_num] at h2
  linarith

end Son70

open Son70 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1904_11237.main) := by
  intro hmain
  obtain ⟨R, hR⟩ := hmain
  obtain ⟨xs, hprod, hgeo, hlen⟩ := hR (Son70.hw ^ (3 * R + 1), 1)
  have h1 : (xs.map Prod.fst).prod = Son70.hw ^ (3 * R + 1) := by
    calc (xs.map Prod.fst).prod = xs.prod.1 := (map_list_prod (MonoidHom.fst _ _) xs).symm
      _ = _ := by rw [hprod]
  have h2 := Son70.psi_list (xs.map Prod.fst) (by
    intro h hh
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hh
    exact (hgeo x hx).1)
  rw [h1, List.length_map] at h2
  have h3 := Son70.psi_pow (3 * R + 1)
  have : (xs.length : ℝ) ≤ R := by exact_mod_cast hlen
  push_cast at h3
  linarith

