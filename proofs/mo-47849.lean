import OMAStatements.S_mo_47849
import Mathlib

open OMA.S_mo_47849

theorem OMA.pos (u v : ℝ) (h : u ^ 2 + u * v + v ^ 2 ≤ 0) : u = 0 ∧ v = 0 := by
  have h1 : v ^ 2 ≤ 0 := by nlinarith [sq_nonneg (2 * u + v)]
  have h2 : u ^ 2 ≤ 0 := by nlinarith [sq_nonneg (u + 2 * v)]
  exact ⟨(pow_eq_zero_iff two_ne_zero).1 (le_antisymm h2 (sq_nonneg u)),
    (pow_eq_zero_iff two_ne_zero).1 (le_antisymm h1 (sq_nonneg v))⟩

theorem OMA.h1 (f : ℝ × ℝ → ℝ)
    (hf : ∀ q, f q = -((q.1 - 1) ^ 2 + (q.1 - 1) * (q.2 - 1) + (q.2 - 1) ^ 2)) :
    ∀ q, q ≠ ((1 : ℝ), (1 : ℝ)) → f q < f (1, 1) := by
  intro q hq
  have e : f (1, 1) = 0 := by rw [hf]; norm_num
  rw [e, hf]
  by_contra hc
  obtain ⟨hu, hv⟩ := OMA.pos (q.1 - 1) (q.2 - 1) (by linarith)
  exact hq (Prod.ext (sub_eq_zero.1 hu) (sub_eq_zero.1 hv))

theorem OMA.h2 (f : ℝ × ℝ → ℝ)
    (hf : ∀ q, f q = -((q.1 - 1) ^ 2 + (q.1 - 1) * (q.2 - 1) + (q.2 - 1) ^ 2)) :
    Differentiable ℝ f := by
  have : f = fun q : ℝ × ℝ => -((q.1 - 1) ^ 2 + (q.1 - 1) * (q.2 - 1) + (q.2 - 1) ^ 2) := funext hf
  rw [this]
  fun_prop

theorem OMA.h3 (f : ℝ × ℝ → ℝ)
    (hf : ∀ q, f q = -((q.1 - 1) ^ 2 + (q.1 - 1) * (q.2 - 1) + (q.2 - 1) ^ 2)) :
    ∀ q, q ≠ ((1 : ℝ), (1 : ℝ)) → fderiv ℝ f q ≠ 0 := by
  intro q hq h0
  have hd : HasFDerivAt f (0 : ℝ × ℝ →L[ℝ] ℝ) q := by
    rw [← h0]; exact (OMA.h2 f hf q).hasFDerivAt
  have hγ : HasDerivAt (fun t : ℝ => ((1 : ℝ) + t * (q.1 - 1), (1 : ℝ) + t * (q.2 - 1)))
      ((1 : ℝ) * (q.1 - 1), (1 : ℝ) * (q.2 - 1)) 1 :=
    (((hasDerivAt_id (1 : ℝ)).mul_const (q.1 - 1)).const_add 1).prodMk
      (((hasDerivAt_id (1 : ℝ)).mul_const (q.2 - 1)).const_add 1)
  have hq1 : ((1 : ℝ) + 1 * (q.1 - 1), (1 : ℝ) + 1 * (q.2 - 1)) = q := by
    apply Prod.ext <;> simp
  have hd' : HasFDerivAt f (0 : ℝ × ℝ →L[ℝ] ℝ)
      ((fun t : ℝ => ((1 : ℝ) + t * (q.1 - 1), (1 : ℝ) + t * (q.2 - 1))) 1) := by
    show HasFDerivAt f 0 ((1 : ℝ) + 1 * (q.1 - 1), (1 : ℝ) + 1 * (q.2 - 1))
    rw [hq1]; exact hd
  have hcomp := hd'.comp_hasDerivAt (1 : ℝ) hγ
  have hexp : (f ∘ fun t : ℝ => ((1 : ℝ) + t * (q.1 - 1), (1 : ℝ) + t * (q.2 - 1)))
      = fun t => -(t ^ 2 * ((q.1 - 1) ^ 2 + (q.1 - 1) * (q.2 - 1) + (q.2 - 1) ^ 2)) := by
    funext t
    simp only [Function.comp, hf]
    ring
  rw [hexp] at hcomp
  have h2 : HasDerivAt (fun t : ℝ => -(t ^ 2 * ((q.1 - 1) ^ 2 + (q.1 - 1) * (q.2 - 1) + (q.2 - 1) ^ 2)))
      (-(2 * ((q.1 - 1) ^ 2 + (q.1 - 1) * (q.2 - 1) + (q.2 - 1) ^ 2))) 1 := by
    have h2a : HasDerivAt (fun t : ℝ => t ^ 2 * ((q.1 - 1) ^ 2 + (q.1 - 1) * (q.2 - 1) + (q.2 - 1) ^ 2))
        (2 * ((q.1 - 1) ^ 2 + (q.1 - 1) * (q.2 - 1) + (q.2 - 1) ^ 2)) 1 := by
      simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const
        ((q.1 - 1) ^ 2 + (q.1 - 1) * (q.2 - 1) + (q.2 - 1) ^ 2)
    exact h2a.neg
  have h3 := hcomp.unique h2
  simp only [zero_apply] at h3
  obtain ⟨hu, hv⟩ := OMA.pos (q.1 - 1) (q.2 - 1) (by linarith)
  exact hq (Prod.ext (sub_eq_zero.1 hu) (sub_eq_zero.1 hv))

theorem OMA.h4 (f : ℝ × ℝ → ℝ)
    (hf : ∀ q, f q = -((q.1 - 1) ^ 2 + (q.1 - 1) * (q.2 - 1) + (q.2 - 1) ^ 2)) :
    ∀ c : ℝ, StrictConvex ℝ {q : ℝ × ℝ | c ≤ f q} := by
  intro c x hx y hy hxy a b ha hb hab
  have hcont : Continuous f := (OMA.h2 f hf).continuous
  have hopen : IsOpen {q : ℝ × ℝ | c < f q} := isOpen_lt continuous_const hcont
  apply interior_maximal (fun q (hq : c < f q) => le_of_lt hq) hopen
  show c < f (a • x + b • y)
  have hx' : c ≤ f x := hx
  have hy' : c ≤ f y := hy
  have hQ : 0 < (x.1 - y.1) ^ 2 + (x.1 - y.1) * (x.2 - y.2) + (x.2 - y.2) ^ 2 := by
    by_contra hc
    obtain ⟨hu, hv⟩ := OMA.pos (x.1 - y.1) (x.2 - y.2) (by linarith)
    exact hxy (Prod.ext (sub_eq_zero.1 hu) (sub_eq_zero.1 hv))
  have hb' : b = 1 - a := by linarith
  have key : f (a • x + b • y) = a * f x + b * f y
      + a * b * ((x.1 - y.1) ^ 2 + (x.1 - y.1) * (x.2 - y.2) + (x.2 - y.2) ^ 2) := by
    rw [hf, hf, hf]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    subst hb'
    ring
  rw [key]
  have e1 : a * c ≤ a * f x := mul_le_mul_of_nonneg_left hx' ha.le
  have e2 : b * c ≤ b * f y := mul_le_mul_of_nonneg_left hy' hb.le
  have e3 : 0 < a * b * ((x.1 - y.1) ^ 2 + (x.1 - y.1) * (x.2 - y.2) + (x.2 - y.2) ^ 2) :=
    mul_pos (mul_pos ha hb) hQ
  have e4 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
  linarith

def OMA.F (p : ℤ × ℤ) : ℤ := -((p.1 - 1) ^ 2 + (p.1 - 1) * (p.2 - 1) + (p.2 - 1) ^ 2)

def OMA.cyc (r : ℕ) : (ℤ × ℤ) × (ℤ × ℤ) :=
  match r with
  | 0 => ((0, 1), (1, 1))
  | 1 => ((1, 1), (1, 0))
  | 2 => ((1, 0), (2, 0))
  | 3 => ((2, 0), (2, 1))
  | 4 => ((2, 1), (1, 1))
  | 5 => ((1, 1), (1, 2))
  | 6 => ((1, 2), (0, 2))
  | _ => ((0, 2), (0, 1))

theorem OMA.stepOf (f : ℝ × ℝ → ℝ) (hfF : ∀ p, f (toR p) = (OMA.F p : ℝ))
    (s t : (ℤ × ℤ) × (ℤ × ℤ))
    (h : t.1 = s.2 ∧ t.2 - s.2 ∈ dirs ∧ t.2 ≠ s.1 ∧ inBox 3 t.2 ∧
      ∀ d ∈ dirs, s.2 + d ≠ s.1 → s.2 + d ≠ t.2 → inBox 3 (s.2 + d) →
        OMA.F (s.2 + d) < OMA.F t.2 ∨
          (OMA.F (s.2 + d) = OMA.F t.2 ∧ cwRank s.1 s.2 (s.2 + d) < cwRank s.1 s.2 t.2)) :
    IsStep 3 f s t := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := h
  refine ⟨a1, a2, a3, a4, fun d hd g1 g2 g3 => ?_⟩
  rcases a5 d hd g1 g2 g3 with hlt | ⟨heq, hr⟩
  · left
    rw [hfF, hfF]
    exact_mod_cast hlt
  · right
    refine ⟨?_, hr⟩
    rw [hfF, hfF, heq]

theorem OMA.steps (f : ℝ × ℝ → ℝ) (hfF : ∀ p, f (toR p) = (OMA.F p : ℝ)) :
    ∀ r, r < 8 → IsStep 3 f (OMA.cyc r) (OMA.cyc ((r + 1) % 8)) := by
  intro r hr
  apply OMA.stepOf f hfF
  interval_cases r <;> simp only [inBox, dirs] <;> decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_47849.main) := by
  intro H
  obtain ⟨f, hf⟩ : ∃ f : ℝ × ℝ → ℝ,
      ∀ q, f q = -((q.1 - 1) ^ 2 + (q.1 - 1) * (q.2 - 1) + (q.2 - 1) ^ 2) := ⟨_, fun q => rfl⟩
  have hfF : ∀ p, f (toR p) = (OMA.F p : ℝ) := by
    intro p
    rw [hf]
    simp only [toR, OMA.F]
    push_cast
    ring
  have hstep : ∀ k, IsStep 3 f (OMA.cyc (k % 8)) (OMA.cyc ((k + 1) % 8)) := by
    intro k
    have h := OMA.steps f hfF (k % 8) (Nat.mod_lt _ (by norm_num))
    have e : (k % 8 + 1) % 8 = (k + 1) % 8 := by omega
    rwa [e] at h
  obtain ⟨i, j, hset, -⟩ := H 3 f (1, 1) (by norm_num) (OMA.h1 f hf) (OMA.h2 f hf) (OMA.h3 f hf)
    (OMA.h4 f hf) (fun k => OMA.cyc (k % 8)) (by decide) hstep 0 8 (by norm_num) rfl
  have m1 : ((2 : ℤ), (0 : ℤ)) ∈ {x | ∃ k, 0 ≤ k ∧ x = (OMA.cyc (k % 8)).2} := ⟨2, by norm_num, rfl⟩
  have m2 : ((0 : ℤ), (2 : ℤ)) ∈ {x | ∃ k, 0 ≤ k ∧ x = (OMA.cyc (k % 8)).2} := ⟨6, by norm_num, rfl⟩
  rw [hset] at m1 m2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at m1 m2
  omega
