import OMAStatements.S_mo_201108
import Mathlib

-- Problem: Holomorphic curves invariant by lattices
-- Upstream: formal-conjectures statements/mo-201108.lean:0 (declaration OMA.S_mo_201108.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Disproof: n = 1, f z = z^2, lattice spanned by 1 and i, M = 1.

open scoped ComplexOrder

namespace MO201108Disproof

theorem span_gauss (v : Fin (2 * 1) → (Fin 1 → ℂ))
    (hv : ∀ i, ∃ a b : ℤ, v i 0 = (a : ℂ) + (b : ℂ) * Complex.I)
    (l : Fin 1 → ℂ) (hl : l ∈ Submodule.span ℤ (Set.range v)) :
    ∃ a b : ℤ, l 0 = (a : ℂ) + (b : ℂ) * Complex.I := by
  induction hl using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact hv i
  | zero => exact ⟨0, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, b, h1⟩ := hx
    obtain ⟨c, d, h2⟩ := hy
    refine ⟨a + c, b + d, ?_⟩
    rw [Pi.add_apply, h1, h2]
    push_cast
    ring
  | smul r x _ hx =>
    obtain ⟨a, b, h1⟩ := hx
    refine ⟨r * a, r * b, ?_⟩
    rw [Pi.smul_apply, h1]
    push_cast
    simp only [zsmul_eq_mul]
    ring

theorem range_sq : Set.range (fun (z : ℂ) (_ : Fin 1) => z ^ 2) = Set.univ := by
  rw [Set.range_eq_univ]
  intro w
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (w 0) (n := 2) (by norm_num)
  refine ⟨z, ?_⟩
  funext i
  rw [Subsingleton.elim i 0]
  exact hz

end MO201108Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_201108.main) := by
  intro h
  have hv : ∀ i : Fin (2 * 1), ∃ a b : ℤ,
      (![fun _ => (1 : ℂ), fun _ => Complex.I] : Fin 2 → (Fin 1 → ℂ)) i 0
        = (a : ℂ) + (b : ℂ) * Complex.I := by
    intro i
    have hi : i = (0 : Fin 2) ∨ i = (1 : Fin 2) := by
      revert i
      decide
    rcases hi with rfl | rfl
    · exact ⟨1, 0, by simp⟩
    · exact ⟨0, 1, by simp⟩
  have key := h 1 le_rfl (fun z _ => z ^ 2) (by fun_prop)
    (![fun _ => (1 : ℂ), fun _ => Complex.I] : Fin 2 → (Fin 1 → ℂ)) ?_ ?_ ?_
  · obtain ⟨a, b, hab⟩ := key
    have h0 := congrFun (hab 0) 0
    have h1 := congrFun (hab 1) 0
    have h2 := congrFun (hab 2) 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0 h1 h2
    have : (4 : ℂ) = 2 := by linear_combination h2 - 2 * h1 + h0
    norm_num at this
  · show LinearIndependent ℝ (![fun _ => (1 : ℂ), fun _ => Complex.I] : Fin 2 → (Fin 1 → ℂ))
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h0 := congrFun hst 0
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply] at h0
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp at hre him
    exact ⟨hre, him⟩
  · refine ⟨1, Matrix.PosDef.one, ?_⟩
    intro l hl l' hl'
    obtain ⟨a, b, h1⟩ := MO201108Disproof.span_gauss _ hv l hl
    obtain ⟨c, d, h2⟩ := MO201108Disproof.span_gauss _ hv l' hl'
    refine ⟨a * d - b * c, ?_⟩
    simp only [Matrix.one_mulVec, dotProduct, Fin.sum_univ_one, Pi.star_apply, Fin.isValue]
    rw [h1, h2]
    simp
    ring
  · intro l _
    rw [MO201108Disproof.range_sq]
    exact Set.image_univ_of_surjective (fun x => ⟨x - l, sub_add_cancel x l⟩)
