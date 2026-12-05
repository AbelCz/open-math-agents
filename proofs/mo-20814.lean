import OMAStatements.S_mo_20814
import Mathlib

open Matrix MatrixGroups

namespace OMA.S_mo_20814

theorem d9 : ∀ m n k : ZMod 9, m^2 + n*k + 3 = 0 → ∀ p q r : ZMod 9, p^2 + q*r + 1 = 0 → 2*m*p + n*r + k*q = 0 → False := by
  decide +kernel

theorem core_aux (a b c d p q r s : ℤ) (hA : a*d-b*c=1) (hB : p*s-q*r=1)
    (h01 : (!![a,b;c,d] ^ 3 : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0)
    (h10 : (!![a,b;c,d] ^ 3 : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0)
    (h11 : (!![a,b;c,d] ^ 3 : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = (!![a,b;c,d] ^ 3 : Matrix (Fin 2) (Fin 2) ℤ) 1 1)
    (hnA : ¬ (b = 0 ∧ c = 0 ∧ a = d))
    (k01 : (!![p,q;r,s] ^ 2 : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0)
    (k10 : (!![p,q;r,s] ^ 2 : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0)
    (k11 : (!![p,q;r,s] ^ 2 : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = (!![p,q;r,s] ^ 2 : Matrix (Fin 2) (Fin 2) ℤ) 1 1)
    (hnB : ¬ (q = 0 ∧ r = 0 ∧ p = s))
    (m01 : (!![p,q;r,s] * !![a,b;c,d] * !![s,-q;-r,p] * !![a,b;c,d] : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0)
    (m10 : (!![p,q;r,s] * !![a,b;c,d] * !![s,-q;-r,p] * !![a,b;c,d] : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0)
    (m11 : (!![p,q;r,s] * !![a,b;c,d] * !![s,-q;-r,p] * !![a,b;c,d] : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = (!![p,q;r,s] * !![a,b;c,d] * !![s,-q;-r,p] * !![a,b;c,d] : Matrix (Fin 2) (Fin 2) ℤ) 1 1) :
    False := by
  simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two] at h01 h10 h11 k01 k10 k11 m01 m10 m11
  have hu : (a+d)^2 = 1 := by
    have e1 : ((a+d)^2-1)*b = 0 := by linear_combination h01 + b*hA
    have e2 : ((a+d)^2-1)*c = 0 := by linear_combination h10 + c*hA
    have e3 : ((a+d)^2-1)*(a-d) = 0 := by linear_combination h11 + (a-d)*hA
    by_contra hne
    have hne' : (a+d)^2-1 ≠ 0 := fun h => hne (by linarith)
    apply hnA
    refine ⟨?_, ?_, ?_⟩
    · exact (mul_eq_zero.mp e1).resolve_left hne'
    · exact (mul_eq_zero.mp e2).resolve_left hne'
    · have := (mul_eq_zero.mp e3).resolve_left hne'; linarith
  have hts : p + s = 0 := by
    have e1 : (p+s)*q = 0 := by linear_combination k01
    have e2 : (p+s)*r = 0 := by linear_combination k10
    have e3 : (p+s)*(p-s) = 0 := by linear_combination k11
    by_contra hne
    apply hnB
    refine ⟨?_, ?_, ?_⟩
    · exact (mul_eq_zero.mp e1).resolve_left hne
    · exact (mul_eq_zero.mp e2).resolve_left hne
    · have := (mul_eq_zero.mp e3).resolve_left hne; linarith
  obtain ⟨n00, hn00⟩ : ∃ x : ℤ, x = (p*a+q*c)*s - (p*b+q*d)*r := ⟨_, rfl⟩
  obtain ⟨n01, hn01⟩ : ∃ x : ℤ, x = -((p*a+q*c)*q) + (p*b+q*d)*p := ⟨_, rfl⟩
  obtain ⟨n10, hn10⟩ : ∃ x : ℤ, x = (r*a+s*c)*s - (r*b+s*d)*r := ⟨_, rfl⟩
  obtain ⟨n11, hn11⟩ : ∃ x : ℤ, x = -((r*a+s*c)*q) + (r*b+s*d)*p := ⟨_, rfl⟩
  have m00' : n00*a + n01*c = n10*b + n11*d := by rw [hn00, hn01, hn10, hn11]; linear_combination m11
  have m01' : n00*b + n01*d = 0 := by rw [hn00, hn01]; linear_combination m01
  have m10' : n10*a + n11*c = 0 := by rw [hn10, hn11]; linear_combination m10
  obtain ⟨ε, hε⟩ : ∃ x : ℤ, x = n00*a + n01*c := ⟨_, rfl⟩
  have m11' : n10*b + n11*d = ε := by rw [hε]; linarith
  have f00 : n00 = ε * d := by linear_combination (-n00)*hA + d*hε.symm + (-c)*m01'
  have f01 : n01 = -(ε * b) := by linear_combination (-n01)*hA + (-b)*hε.symm + a*m01'
  have f10 : n10 = -(ε * c) := by linear_combination (-n10)*hA + d*m10' + (-c)*m11'
  have f11 : n11 = ε * a := by linear_combination (-n11)*hA + (-b)*m10' + a*m11'
  have htr : n00 + n11 = (p*s-q*r)*(a+d) := by rw [hn00, hn11]; ring
  have hε1 : ε = 1 := by
    have : (a+d)*(ε - 1) = 0 := by
      rw [f00, f11] at htr
      linear_combination htr + (a+d)*hB
    rcases mul_eq_zero.mp this with h | h
    · rw [h] at hu; norm_num at hu
    · linarith
  have htr2 : n00*p + n01*r + n10*q + n11*s = (p*s-q*r)*(p*a+q*c+r*b+s*d) := by
    rw [hn00, hn01, hn10, hn11]; ring
  rw [f00, f01, f10, f11, hε1, hB] at htr2
  have hs : s = -p := by linarith
  subst hs
  have h2 : 2 * (p*(a-d) + b*r + c*q) = 0 := by linear_combination (-1) * htr2
  have hG : p*(a-d) + b*r + c*q = 0 := by
    rcases mul_eq_zero.mp h2 with h | h
    · norm_num at h
    · exact h
  have e1 : (a-d)^2 + (2*b)*(2*c) + 3 = 0 := by linear_combination hu - 4*hA
  have e2 : p^2 + q*r + 1 = 0 := by linear_combination (-1)*hB
  have e3 : 2*(a-d)*p + (2*b)*r + (2*c)*q = 0 := by linear_combination 2*hG
  have c1 := congrArg (Int.cast : ℤ → ZMod 9) e1
  have c2 := congrArg (Int.cast : ℤ → ZMod 9) e2
  have c3 := congrArg (Int.cast : ℤ → ZMod 9) e3
  push_cast at c1 c2 c3
  exact d9 _ _ _ c1 _ _ _ c2 c3

theorem cent (M : SL(2,ℤ)) (h : M ∈ Subgroup.center SL(2,ℤ)) :
    (M : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0 ∧ (M : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 ∧
      (M : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = (M : Matrix (Fin 2) (Fin 2) ℤ) 1 1 := by
  obtain ⟨r, -, hr⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp h
  rw [← hr, Matrix.scalar_apply]
  simp [Matrix.diagonal_apply]

theorem notcent (M : SL(2,ℤ)) (h : M ∉ Subgroup.center SL(2,ℤ)) :
    ¬ ((M : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0 ∧ (M : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 ∧
      (M : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = (M : Matrix (Fin 2) (Fin 2) ℤ) 1 1) := by
  rintro ⟨h1, h2, h3⟩
  apply h
  rw [Matrix.SpecialLinearGroup.mem_center_iff]
  have hd := M.det_coe
  rw [Matrix.det_fin_two, h1, h2, ← h3] at hd
  refine ⟨(M : Matrix (Fin 2) (Fin 2) ℤ) 0 0, by simpa [sq] using hd, ?_⟩
  rw [Matrix.scalar_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply, h1, h2, h3]

theorem core2 (A B : SL(2,ℤ)) (hA3 : A^3 ∈ Subgroup.center SL(2,ℤ)) (hnA : A ∉ Subgroup.center SL(2,ℤ))
    (hB2 : B^2 ∈ Subgroup.center SL(2,ℤ)) (hnB : B ∉ Subgroup.center SL(2,ℤ))
    (hM : B * A * B⁻¹ * A ∈ Subgroup.center SL(2,ℤ)) : False := by
  have hAm : (A : Matrix (Fin 2) (Fin 2) ℤ) = !![A 0 0, A 0 1; A 1 0, A 1 1] := Matrix.eta_fin_two _
  have hBm : (B : Matrix (Fin 2) (Fin 2) ℤ) = !![B 0 0, B 0 1; B 1 0, B 1 1] := Matrix.eta_fin_two _
  have dA := A.det_coe
  have dB := B.det_coe
  rw [Matrix.det_fin_two] at dA dB
  obtain ⟨x1, x2, x3⟩ := cent _ hA3
  obtain ⟨y1, y2, y3⟩ := cent _ hB2
  obtain ⟨z1, z2, z3⟩ := cent _ hM
  have nA := notcent _ hnA
  have nB := notcent _ hnB
  rw [Matrix.SpecialLinearGroup.coe_pow, hAm] at x1 x2 x3
  rw [Matrix.SpecialLinearGroup.coe_pow, hBm] at y1 y2 y3
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two] at z1 z2 z3
  rw [hAm, hBm] at z1 z2 z3
  rw [hAm] at nA
  rw [hBm] at nB
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one] at *
  exact core_aux _ _ _ _ _ _ _ _ dA dB x1 x2 x3 nA y1 y2 y3 nB z1 z2 z3

end OMA.S_mo_20814

open OMA.S_mo_20814 in
theorem OMA.solution : type_of% @OMA.S_mo_20814.main := by
  intro f hf
  have hσ2 : (Equiv.swap (0 : Fin 3) 1) * Equiv.swap 0 1 = 1 := by decide
  have hτ3 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2)^3 = 1 := by decide
  have hστ : (Equiv.swap (0 : Fin 3) 1) * (Equiv.swap 0 1 * Equiv.swap 1 2) * (Equiv.swap (0 : Fin 3) 1)⁻¹ * (Equiv.swap 0 1 * Equiv.swap 1 2) = 1 := by decide
  have hσ1 : (Equiv.swap (0 : Fin 3) 1) ≠ 1 := by decide
  have hτ1 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) ≠ 1 := by decide
  obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (f (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2))
  obtain ⟨B, hB⟩ := QuotientGroup.mk_surjective (f (Equiv.swap (0 : Fin 3) 1))
  apply core2 A B
  · rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, hA, ← map_pow, hτ3, map_one]
  · intro h
    have := (QuotientGroup.eq_one_iff A).mpr h
    rw [hA] at this
    exact hτ1 (hf (by rw [this, map_one]))
  · rw [← QuotientGroup.eq_one_iff, pow_two, QuotientGroup.mk_mul, hB, ← map_mul, hσ2, map_one]
  · intro h
    have := (QuotientGroup.eq_one_iff B).mpr h
    rw [hB] at this
    exact hσ1 (hf (by rw [this, map_one]))
  · rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
      QuotientGroup.mk_inv, hA, hB, ← map_inv, ← map_mul, ← map_mul, ← map_mul, hστ, map_one]
