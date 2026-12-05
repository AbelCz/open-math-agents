import OMAStatements.S_mo_368182
import Mathlib

open Finset OMA.S_mo_368182 in
theorem OMA.solution : type_of% @OMA.S_mo_368182.main := by
  intro R _ m n d x y
  classical
  -- weight of an optional color at a position
  let w : Fin m × Fin n → Option (Fin d) → R := fun p o =>
    ∏ k, (if o = some k then x p.1 k * y p.2 k else 1)
  have hw : ∀ p, (1 + ∑ k, x p.1 k * y p.2 k) = ∑ o : Option (Fin d), w p o := by
    intro p
    rw [Fintype.sum_option]
    congr 1
    · simp [w]
    · apply Finset.sum_congr rfl
      intro k _
      simp [w, Finset.prod_ite_eq]
  have h1 : (∏ i, ∏ j, (1 + ∑ k, x i k * y j k)) =
      ∑ c : Fin m × Fin n → Option (Fin d), ∏ p, w p (c p) := by
    rw [← Fintype.prod_prod_type (f := fun p : Fin m × Fin n => (1 + ∑ k, x p.1 k * y p.2 k))]
    simp_rw [hw]
    rw [Finset.prod_univ_sum]
    simp
  have hB : ∀ c : Fin m × Fin n → Option (Fin d), ∏ p, w p (c p) =
      (∏ ik : Fin m × Fin d, x ik.1 ik.2 ^ (degrees c).1 ik) *
        (∏ jk : Fin n × Fin d, y jk.1 jk.2 ^ (degrees c).2 jk) := by
    intro c
    have e1 : ∀ p : Fin m × Fin n, w p (c p) =
        (∏ k, (if c p = some k then x p.1 k else 1)) *
        (∏ k, (if c p = some k then y p.2 k else 1)) := by
      intro p
      simp only [w, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro k _
      split_ifs <;> simp
    simp_rw [e1]
    rw [Finset.prod_mul_distrib]
    congr 1
    · rw [Fintype.prod_prod_type, Fintype.prod_prod_type]
      apply Finset.prod_congr rfl
      intro i _
      rw [Finset.prod_comm]
      apply Finset.prod_congr rfl
      intro k _
      simp [degrees, Finset.prod_ite, Finset.prod_const]
    · rw [Fintype.prod_prod_type_right, Fintype.prod_prod_type]
      apply Finset.prod_congr rfl
      intro j _
      rw [Finset.prod_comm]
      apply Finset.prod_congr rfl
      intro k _
      simp [degrees, Finset.prod_ite, Finset.prod_const]
  rw [h1]
  simp_rw [hB]
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ.image (degrees (m := m) (n := n) (d := d)))
    (g := degrees (m := m) (n := n) (d := d)) (fun c _ => Finset.mem_image_of_mem _ (Finset.mem_univ c))]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_congr rfl (g := fun _ => (∏ ik : Fin m × Fin d, x ik.1 ik.2 ^ e.1 ik) *
        (∏ jk : Fin n × Fin d, y jk.1 jk.2 ^ e.2 jk))]
  · simp [Finset.sum_const, nsmul_eq_mul]; ring
  · intro c hc
    rw [(Finset.mem_filter.1 hc).2]
