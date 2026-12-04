import OMAStatements.S_arxiv_2009_07614
import Mathlib

open scoped BigOperators

namespace OMA.S_arxiv_2009_07614

private lemma key {G V : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup V] [Module ℚ V]
    (f h : G → V) (c : G) (h1 : ∀ x, f (c - x) = h x) (h2 : ∀ x, h (c - x) = f x) :
    ∑ x : G, ExteriorAlgebra.ι ℚ (f x) * ExteriorAlgebra.ι ℚ (h x) = 0 := by
  set s := ∑ x : G, ExteriorAlgebra.ι ℚ (f x) * ExteriorAlgebra.ι ℚ (h x) with hs
  have e1 : s = ∑ x : G, ExteriorAlgebra.ι ℚ (h x) * ExteriorAlgebra.ι ℚ (f x) := by
    rw [hs, ← Equiv.sum_comp (Equiv.subLeft c)]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Equiv.subLeft_apply, h1, h2]
  have e2 : s + s = 0 := by
    nth_rewrite 2 [e1]
    rw [hs, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun x _ => ExteriorAlgebra.ι_add_mul_swap _ _
  have e3 : (2 : ℚ) • s = 0 := by rw [two_smul]; exact e2
  rcases smul_eq_zero.mp e3 with h | h
  · norm_num at h
  · exact h

end OMA.S_arxiv_2009_07614

open OMA.S_arxiv_2009_07614 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2009_07614.main := by
  intro G V _ _ _ _ g hg y z
  have hp : ∀ c : G, ∑ x : G, (g (c + x) + g (c - x)) = ∑ x : G, g x + ∑ x : G, g x := by
    intro c
    rw [Finset.sum_add_distrib]
    congr 1
    · exact Equiv.sum_comp (Equiv.addLeft c) g
    · exact Equiv.sum_comp (Equiv.subLeft c) g
  have k1 := key (fun x => g (z + x)) (fun x => g (y + x)) (-y - z)
    (fun x => by
      show g (z + (-y - z - x)) = g (y + x)
      rw [← hg (y + x)]; congr 1; abel)
    (fun x => by
      show g (y + (-y - z - x)) = g (z + x)
      rw [← hg (z + x)]; congr 1; abel)
  have k2 := key (fun x => g (z + x)) (fun x => g (y - x)) (y - z)
    (fun x => by
      show g (z + (y - z - x)) = g (y - x)
      congr 1; abel)
    (fun x => by
      show g (y - (y - z - x)) = g (z + x)
      congr 1; abel)
  have k3 := key (fun x => g (z - x)) (fun x => g (y + x)) (z - y)
    (fun x => by
      show g (z - (z - y - x)) = g (y + x)
      congr 1; abel)
    (fun x => by
      show g (y + (z - y - x)) = g (z - x)
      congr 1; abel)
  have k4 := key (fun x => g (z - x)) (fun x => g (y - x)) (y + z)
    (fun x => by
      show g (z - (y + z - x)) = g (y - x)
      rw [← hg (y - x)]; congr 1; abel)
    (fun x => by
      show g (y - (y + z - x)) = g (z - x)
      rw [← hg (z - x)]; congr 1; abel)
  beta_reduce at k1 k2 k3 k4
  have hA : ∑ x : G, wedge (pair g z x) (pair g y x) = 0 := by
    simp only [wedge, pair, map_add, add_mul, mul_add, Finset.sum_add_distrib, k1, k2, k3, k4,
      add_zero]
  have hB : ∑ x : G, (wedge (pair g y x) (pair g z y) + wedge (pair g z y) (pair g z x)) = 0 := by
    simp only [wedge]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← map_sum, ← map_sum]
    simp only [pair]
    rw [hp y, hp z]
    exact ExteriorAlgebra.ι_add_mul_swap _ _
  have : ∀ x : G, phi g x y z = wedge (pair g z x) (pair g y x) +
      (wedge (pair g y x) (pair g z y) + wedge (pair g z y) (pair g z x)) := by
    intro x; simp only [phi]; abel
  simp only [this]
  rw [Finset.sum_add_distrib, hA, hB, add_zero]
