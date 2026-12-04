import OMAStatements.S_mo_249586
import Mathlib

namespace Fab3

open OMA.S_mo_249586

/-- Images of the generators in the free abelian group. -/
def gen (g : ℕ) (i : Generator g) : Multiplicative (Generator g → ℤ) :=
  Multiplicative.ofAdd (Pi.single i 1)

lemma rel_one (g : ℕ) : ∀ r ∈ ({surfaceRelator g} : Set (FreeGroup (Generator g))),
    FreeGroup.lift (gen g) r = 1 := by
  intro r hr
  rw [Set.mem_singleton_iff] at hr
  subst hr
  unfold surfaceRelator
  rw [map_list_prod]
  apply List.prod_eq_one
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  rw [List.mem_ofFn] at hy
  obtain ⟨i, rfl⟩ := hy
  simp only [map_mul, map_inv]
  rw [mul_right_comm, mul_inv_cancel_right, mul_inv_cancel]

noncomputable def φ (g : ℕ) : SurfaceGroup g →* Multiplicative (Generator g → ℤ) :=
  PresentedGroup.toGroup (rel_one g)

noncomputable def ψ (g : ℕ) (x : SurfaceGroup g) : Generator g → ℤ :=
  Multiplicative.toAdd (φ g x)

lemma ψ_mul (g : ℕ) (x y : SurfaceGroup g) : ψ g (x * y) = ψ g x + ψ g y := by
  simp [ψ]

lemma ψ_one (g : ℕ) : ψ g 1 = 0 := by simp [ψ]

lemma ψ_inv (g : ℕ) (x : SurfaceGroup g) : ψ g x⁻¹ = -ψ g x := by simp [ψ]

lemma ψ_pow (g : ℕ) (x : SurfaceGroup g) (n : ℕ) : ψ g (x ^ n) = n • ψ g x := by
  simp [ψ]

lemma ψ_of (g : ℕ) (i : Generator g) : ψ g (PresentedGroup.of i) = Pi.single i 1 := by
  unfold ψ φ
  rw [PresentedGroup.toGroup.of]
  rfl

end Fab3

open OMA.S_mo_249586 in
theorem OMA.solution : type_of% @OMA.S_mo_249586.main := by
  intro g hg
  have i0 : Fin g := ⟨0, by omega⟩
  constructor
  · -- infinitely many primitive elements
    let x : ℕ → SurfaceGroup g := fun k =>
      PresentedGroup.of ((0 : Fin 2), i0) * PresentedGroup.of ((1 : Fin 2), i0) ^ k
    have hx : ∀ k, Fab3.ψ g (x k) =
        Pi.single ((0 : Fin 2), i0) 1 + k • Pi.single ((1 : Fin 2), i0) 1 := by
      intro k
      simp only [x, Fab3.ψ_mul, Fab3.ψ_pow, Fab3.ψ_of]
    have hne : ((1 : Fin 2), i0) ≠ ((0 : Fin 2), i0) := by
      intro h
      have h1 : (1 : Fin 2) = 0 := congrArg Prod.fst h
      exact absurd h1 (by decide)
    apply Set.infinite_of_injective_forall_mem (f := x)
    · intro k l hkl
      have h1 := congrArg (fun y => Fab3.ψ g y ((1 : Fin 2), i0)) hkl
      simp only [hx, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne hne] at h1
      simpa using h1
    · intro k y n hn hy
      have h1 := congrArg (fun z => Fab3.ψ g z ((0 : Fin 2), i0)) hy
      simp only [hx, Fab3.ψ_pow, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne hne.symm] at h1
      simp only [smul_zero, add_zero, nsmul_eq_mul] at h1
      have h2 : (n : ℤ) ∣ 1 := ⟨_, h1.symm⟩
      have h3 := Int.eq_one_of_dvd_one (by positivity) h2
      have : n = 1 := by exact_mod_cast h3
      omega
  · constructor
    · refine ⟨fun k => PresentedGroup.of (finProdFinEquiv.symm k), ?_⟩
      have : Set.range (fun k : Fin (2 * g) =>
          (PresentedGroup.of (finProdFinEquiv.symm k) : SurfaceGroup g)) =
          Set.range (PresentedGroup.of : Generator g → SurfaceGroup g) := by
        ext y
        constructor
        · rintro ⟨k, rfl⟩; exact ⟨_, rfl⟩
        · rintro ⟨i, rfl⟩; exact ⟨finProdFinEquiv i, by simp⟩
      rw [this]
      exact PresentedGroup.closure_range_of _
    · rintro n ⟨f, hf⟩
      have hspan : ∀ y : SurfaceGroup g,
          Fab3.ψ g y ∈ Submodule.span ℤ (Set.range fun k => Fab3.ψ g (f k)) := by
        intro y
        have hy : y ∈ Subgroup.closure (Set.range f) := by rw [hf]; trivial
        induction hy using Subgroup.closure_induction with
        | mem z hz =>
          obtain ⟨k, rfl⟩ := hz
          exact Submodule.subset_span ⟨k, rfl⟩
        | one => rw [Fab3.ψ_one]; exact Submodule.zero_mem _
        | mul a b _ _ ha hb => rw [Fab3.ψ_mul]; exact Submodule.add_mem _ ha hb
        | inv a _ ha => rw [Fab3.ψ_inv]; exact Submodule.neg_mem _ ha
      have htop : Submodule.span ℤ (Set.range fun k => Fab3.ψ g (f k)) = ⊤ := by
        rw [eq_top_iff, ← (Pi.basisFun ℤ (Generator g)).span_eq, Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        rw [Pi.basisFun_apply, ← Fab3.ψ_of]
        exact hspan _
      have h1 := finrank_range_le_card (R := ℤ) (fun k => Fab3.ψ g (f k))
      unfold Set.finrank at h1
      rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card] at h1
      simpa using h1
