import OMAStatements.S_arxiv_2507_16484

namespace Fab4L
open OMA.S_arxiv_2507_16484

theorem off4 : diagonalOffset 4 = 3 := by decide +kernel
theorem off3 : diagonalOffset 3 = 2 := by decide +kernel

theorem div_bd (c y r d : ℝ) (hd : 0 < d) (hc : d ≤ |c|) (h : |c * y| ≤ r) : |y| ≤ r / d := by
  rw [le_div_iff₀ hd]
  rw [abs_mul] at h
  nlinarith [abs_nonneg y, mul_le_mul_of_nonneg_right hc (abs_nonneg y)]

theorem prod_bd (p q a b : ℝ) (hp : |p| ≤ a) (hq : |q| ≤ b) : |p * q| ≤ a * b := by
  rw [abs_mul]
  exact mul_le_mul hp hq (abs_nonneg _) ((abs_nonneg _).trans hp)

theorem small (x0 x1 x2 x3 : ℝ) (h0 : |x0| ≤ 1 / 100) (h1 : |x1| ≤ 1 / 100) (h2 : |x2| ≤ 1 / 100)
    (h3 : |x3| ≤ 1 / 100) (n : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 = 1) : False := by
  have q0 := sq_le_sq' (abs_le.mp h0).1 (abs_le.mp h0).2
  have q1 := sq_le_sq' (abs_le.mp h1).1 (abs_le.mp h1).2
  have q2 := sq_le_sq' (abs_le.mp h2).1 (abs_le.mp h2).2
  have q3 := sq_le_sq' (abs_le.mp h3).1 (abs_le.mp h3).2
  norm_num at q0 q1 q2 q3
  linarith

set_option maxHeartbeats 1000000 in
theorem K (t x0 x1 x2 x3 l : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 16384)
    (e0 : 2 * (x1 + x2) = l * x0)
    (e1 : 2 * x0 + (1 + 3 * t) * x1 + t * x3 = l * x1)
    (e2 : 2 * x0 - x2 = l * x2)
    (e3 : t * x1 + (1 + 2 * t) * x3 = l * x3)
    (n : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 = 1)
    (h : (2 * x0 + t * (x1 + x3)) ^ 2 ≤ (1 / 10000) ^ 2 * (x0 ^ 2 + (x1 + x3) ^ 2 + x2 ^ 2)) :
    |x0| ≤ 1 / 100 ∧ |x1| ≤ 1 / 100 ∧ |x2| ≤ 1 / 100 := by
  have s0 : x0 ^ 2 ≤ 1 ^ 2 := by linarith [sq_nonneg x1, sq_nonneg x2, sq_nonneg x3]
  have s1 : x1 ^ 2 ≤ 1 ^ 2 := by linarith [sq_nonneg x0, sq_nonneg x2, sq_nonneg x3]
  have s2 : x2 ^ 2 ≤ 1 ^ 2 := by linarith [sq_nonneg x0, sq_nonneg x1, sq_nonneg x3]
  have s3 : x3 ^ 2 ≤ 1 ^ 2 := by linarith [sq_nonneg x0, sq_nonneg x2, sq_nonneg x1]
  have b0 : |x0| ≤ 1 := abs_le.mpr (abs_le_of_sq_le_sq' s0 (by norm_num))
  have b1 : |x1| ≤ 1 := abs_le.mpr (abs_le_of_sq_le_sq' s1 (by norm_num))
  have b2 : |x2| ≤ 1 := abs_le.mpr (abs_le_of_sq_le_sq' s2 (by norm_num))
  have b3 : |x3| ≤ 1 := abs_le.mpr (abs_le_of_sq_le_sq' s3 (by norm_num))
  have c0 := abs_le.mp b0
  have c1 := abs_le.mp b1
  have c2 := abs_le.mp b2
  have c3 := abs_le.mp b3
  -- step 2
  have hsix : x0 ^ 2 + (x1 + x3) ^ 2 + x2 ^ 2 ≤ 6 := by
    nlinarith [sq_nonneg (x1 - x3)]
  have hw : (2 * x0 + t * (x1 + x3)) ^ 2 ≤ (1 / 4000) ^ 2 := by
    linarith
  have hw' := abs_le_of_sq_le_sq' hw (by norm_num)
  have htp1 : t * (x1 + x3) ≤ 1 / 8192 := by
    nlinarith [mul_le_mul_of_nonneg_left (show x1 + x3 ≤ 2 by linarith) ht0.le]
  have htp2 : -(1 / 8192) ≤ t * (x1 + x3) := by
    nlinarith [mul_le_mul_of_nonneg_left (show -2 ≤ x1 + x3 by linarith) ht0.le]
  have a0 : |x0| ≤ 1 / 4000 := abs_le.mpr ⟨by linarith [hw'.1], by linarith [hw'.2]⟩
  -- step 3
  have hl : l = 4 * (x0 * x1) + 4 * (x0 * x2) + x1 ^ 2 - x2 ^ 2 + x3 ^ 2
      + t * (3 * x1 ^ 2 + 2 * (x1 * x3) + 2 * x3 ^ 2) := by
    linear_combination (-l) * n - x0 * e0 - x1 * e1 - x2 * e2 - x3 * e3
  have p01 := abs_le.mp (prod_bd x0 x1 1 1 b0 b1)
  have p02 := abs_le.mp (prod_bd x0 x2 1 1 b0 b2)
  have p13 := abs_le.mp (prod_bd x1 x3 1 1 b1 b3)
  have q1 : t * (3 * x1 ^ 2 + 2 * (x1 * x3) + 2 * x3 ^ 2) ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_left (show 3 * x1 ^ 2 + 2 * (x1 * x3) + 2 * x3 ^ 2 ≤ 7 by linarith) ht0.le]
  have q2 : -1 ≤ t * (3 * x1 ^ 2 + 2 * (x1 * x3) + 2 * x3 ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left (show -7 ≤ 3 * x1 ^ 2 + 2 * (x1 * x3) + 2 * x3 ^ 2 by
      linarith [sq_nonneg x1, sq_nonneg x3]) ht0.le]
  have bl : |l| ≤ 11 := abs_le.mpr ⟨by linarith [sq_nonneg x1, sq_nonneg x3], by linarith [sq_nonneg x2]⟩
  have hlx := abs_le.mp ((prod_bd l x0 11 (1 / 4000) bl a0))
  have tx1 := abs_le.mp (prod_bd t x1 (1 / 16384) 1 (by rw [abs_of_pos ht0]; exact ht) b1)
  have tx3 := abs_le.mp (prod_bd t x3 (1 / 16384) 1 (by rw [abs_of_pos ht0]; exact ht) b3)
  have d0 := abs_le.mp a0
  by_cases hc : 1 / 10 ≤ |l + 1|
  · have hx2 : |x2| ≤ (1 / 2000) / (1 / 10) := by
      apply div_bd (l + 1) x2 _ _ (by norm_num) hc
      have : (l + 1) * x2 = 2 * x0 := by linarith
      rw [this]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have d2 := abs_le.mp hx2
    refine ⟨a0.trans (by norm_num), abs_le.mpr ⟨by linarith, by linarith⟩, hx2.trans (by norm_num)⟩
  · exfalso
    push_neg at hc
    have hc' := abs_lt.mp hc
    have hx3 : |x3| ≤ (1 / 16384) / 1 := by
      apply div_bd (1 + 2 * t - l) x3 _ _ (by norm_num) (le_trans (by linarith) (le_abs_self _))
      have : (1 + 2 * t - l) * x3 = -(t * x1) := by linarith
      rw [this]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hx1 : |x1| ≤ (1 / 1000) / 1 := by
      apply div_bd (1 + 3 * t - l) x1 _ _ (by norm_num) (le_trans (by linarith) (le_abs_self _))
      have : (1 + 3 * t - l) * x1 = -(2 * x0) - t * x3 := by linarith
      rw [this]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have d1 := abs_le.mp hx1
    have d3 := abs_le.mp hx3
    have d2 : -(1 / 100) ≤ x2 ∧ x2 ≤ 1 / 100 := ⟨by linarith, by linarith⟩
    exact small x0 x1 x2 x3 (a0.trans (by norm_num)) (hx1.trans (by norm_num)) (abs_le.mpr d2)
      (hx3.trans (by norm_num)) n

theorem big3 (x0 x1 x2 x3 : ℝ) (n : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 = 1)
    (k : |x0| ≤ 1 / 100 ∧ |x1| ≤ 1 / 100 ∧ |x2| ≤ 1 / 100) :
    (99 / 100 ≤ x3 ∨ x3 ≤ -(99 / 100)) ∧ x3 ≤ 1 ∧ -1 ≤ x3 := by
  have d0 := abs_le.mp k.1
  have d1 := abs_le.mp k.2.1
  have d2 := abs_le.mp k.2.2
  refine ⟨?_, by nlinarith [sq_nonneg x0, sq_nonneg x1, sq_nonneg x2, sq_nonneg (x3 - 1)],
    by nlinarith [sq_nonneg x0, sq_nonneg x1, sq_nonneg x2, sq_nonneg (x3 + 1)]⟩
  by_contra hcon
  push_neg at hcon
  nlinarith [hcon.1, hcon.2]

theorem U (x0 x1 x2 x3 y0 y1 y2 y3 : ℝ) (n : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 = 1)
    (n' : y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2 = 1)
    (k : |x0| ≤ 1 / 100 ∧ |x1| ≤ 1 / 100 ∧ |x2| ≤ 1 / 100)
    (k' : |y0| ≤ 1 / 100 ∧ |y1| ≤ 1 / 100 ∧ |y2| ≤ 1 / 100)
    (o : x0 * y0 + x1 * y1 + x2 * y2 + x3 * y3 = 0) : False := by
  obtain ⟨hx, hx1, hx2⟩ := big3 x0 x1 x2 x3 n k
  obtain ⟨hy, hy1, hy2⟩ := big3 y0 y1 y2 y3 n' k'
  have p0 := abs_le.mp (prod_bd x0 y0 _ _ k.1 k'.1)
  have p1 := abs_le.mp (prod_bd x1 y1 _ _ k.2.1 k'.2.1)
  have p2 := abs_le.mp (prod_bd x2 y2 _ _ k.2.2 k'.2.2)
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show (0:ℝ) ≤ -(99/100) - y3 by linarith)]
  · nlinarith [mul_nonneg (show (0:ℝ) ≤ -(99/100) - x3 by linarith) (sub_nonneg.mpr hy)]
  · nlinarith [mul_nonneg (show (0:ℝ) ≤ -(99/100) - x3 by linarith) (show (0:ℝ) ≤ -(99/100) - y3 by linarith)]

theorem K2 (x0 x1 x2 x3 : ℝ) (n : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 = 1)
    (k : |x0| ≤ 1 / 100 ∧ |x1| ≤ 1 / 100 ∧ |x2| ≤ 1 / 100) : |x2| ≤ |x1 + x3| := by
  obtain ⟨hx, hx1, hx2⟩ := big3 x0 x1 x2 x3 n k
  have d1 := abs_le.mp k.2.1
  refine k.2.2.trans ?_
  rcases hx with hx | hx
  · exact le_trans (by linarith) (le_abs_self _)
  · exact le_trans (by linarith) (neg_le_abs _)

theorem F (p q : ℝ) (hpq : |q| ≤ |p|) (h : p ^ 2 + (q - 1) ^ 2 ≤ (1 / 10000) ^ 2) : False := by
  have hp : p ^ 2 ≤ (1 / 10000) ^ 2 := by nlinarith [sq_nonneg (q - 1)]
  have hp' := abs_le.mpr (abs_le_of_sq_le_sq' hp (by norm_num))
  have hq := abs_le.mp (hpq.trans hp')
  nlinarith [hq.1, hq.2]

theorem core (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 16384) (s : Fin 4 → Vec) (l : Fin 4 → ℝ)
    (he : ∀ i, eig t (s i) (l i))
    (ho : ∀ i j, dot (s i) (s j) = if i = j then 1 else 0)
    (I : Finset (Fin 4)) (hw : within t (1 / 10000) s I) : False := by
  obtain ⟨hI1, v, hvW, hv⟩ := hw
  have hn : ∀ i, s i 0 ^ 2 + s i 1 ^ 2 + s i 2 ^ 2 + s i 3 ^ 2 = 1 := by
    intro i
    have := ho i i
    simp only [dot, Fin.sum_univ_four, if_true] at this
    linarith
  have hK : ∀ i ∈ I, |s i 0| ≤ 1 / 100 ∧ |s i 1| ≤ 1 / 100 ∧ |s i 2| ≤ 1 / 100 := by
    intro i hi
    have hmem : lift (s i) ∈ Submodule.span ℝ (lift '' (s '' (I : Set (Fin 4)))) :=
      Submodule.subset_span ⟨s i, ⟨i, hi, rfl⟩, rfl⟩
    have h1 := hI1 _ hmem
    simp [dot, tail, lift, Fin.sum_univ_four, off4, off3] at h1
    have e := he i
    simp only [eig, off4, off3] at e
    obtain ⟨e0, e1, e2, e3⟩ := e
    norm_num at e0 e1 e2 e3
    exact K t _ _ _ _ (l i) ht0 ht (by linarith) (by linarith) (by linarith) (by linarith) (hn i)
      (by norm_num at h1 ⊢; linarith)
  obtain ⟨u, hu1, hu2⟩ : ∃ u : Vec, (∀ j ∈ I, lift (s j) = u) ∧ |u 2| ≤ |u 1| := by
    rcases I.eq_empty_or_nonempty with hemp | ⟨i0, hi0⟩
    · exact ⟨0, by simp [hemp], by simp⟩
    · refine ⟨lift (s i0), ?_, ?_⟩
      · intro j hj
        by_contra hne
        have hij : j ≠ i0 := fun h => hne (by rw [h])
        have o := ho j i0
        rw [if_neg hij] at o
        simp only [dot, Fin.sum_univ_four] at o
        exact U _ _ _ _ _ _ _ _ (hn j) (hn i0) (hK j hj) (hK i0 hi0) o
      · have := K2 _ _ _ _ (hn i0) (hK i0 hi0)
        simpa [lift] using this
  have hspan : ∀ v ∈ Submodule.span ℝ (lift '' (s '' (I : Set (Fin 4)))), ∃ r : ℝ, v = r • u := by
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      exact ⟨1, by rw [hu1 j hj, one_smul]⟩
    · exact ⟨0, by simp⟩
    · rintro x y _ _ ⟨r, rfl⟩ ⟨r', rfl⟩
      exact ⟨r + r', by rw [add_smul]⟩
    · rintro a x _ ⟨r, rfl⟩
      exact ⟨a * r, by rw [mul_smul]⟩
  obtain ⟨r, rfl⟩ := hspan v hvW
  simp [dot, current, Fin.sum_univ_four] at hv
  apply F (r * u 1) (r * u 2)
  · rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left hu2 (abs_nonneg _)
  · nlinarith [sq_nonneg (r * u 0), sq_nonneg (r * u 3)]

def T (t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 2, 2, 0; 2, 1 + 3 * t, 0, t; 2, 0, -1, 0; 0, t, 0, 1 + 2 * t]

theorem T_herm (t : ℝ) : (T t).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [T]

theorem eigT (t : ℝ) (x : Fin 4 → ℝ) (lam : ℝ) (e : (T t).mulVec x = lam • x) : eig t x lam := by
  have e0 := congrFun e 0
  have e1 := congrFun e 1
  have e2 := congrFun e 2
  have e3 := congrFun e 3
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, T] at e0 e1 e2 e3
  simp only [eig, off4, off3]
  norm_num
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem dot_inner (x y : EuclideanSpace ℝ (Fin 4)) :
    dot (fun k => x k) (fun k => y k) = inner ℝ x y := by
  simp [PiLp.inner_apply, Fin.sum_univ_four, dot]
  ring

theorem exists_basis (t : ℝ) : ∃ (s : Fin 4 → Vec) (l : Fin 4 → ℝ),
    (∀ i, eig t (s i) (l i)) ∧ (∀ i j, dot (s i) (s j) = if i = j then 1 else 0) := by
  have hA := T_herm t
  refine ⟨fun i k => hA.eigenvectorBasis i k, hA.eigenvalues, ?_, ?_⟩
  · intro i
    exact eigT t _ _ (hA.mulVec_eigenvectorBasis i)
  · intro i j
    rw [dot_inner]
    exact orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal i j

end Fab4L

open Fab4L OMA.S_arxiv_2507_16484 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2507_16484.main) := by
  rintro ⟨m₀, hm⟩
  have h := hm (max 14 m₀) le_rfl
  have ht0 : (0:ℝ) < (1 / 2) ^ (max 14 m₀) := by positivity
  have ht1 : ((1:ℝ) / 2) ^ (max 14 m₀) ≤ 1 / 16384 := by
    have : ((1:ℝ) / 2) ^ (max 14 m₀) ≤ (1 / 2) ^ 14 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left _ _)
    exact this.trans (by norm_num)
  obtain ⟨s, l, he, ho⟩ := exists_basis ((1 / 2) ^ (max 14 m₀))
  obtain ⟨I, hI⟩ := h s l he ho
  exact core _ ht0 ht1 s l he ho I hI
