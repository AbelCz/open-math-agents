import OMAStatements.S_mo_201108
import Mathlib

open scoped ComplexOrder
open OMA.S_mo_201108 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_201108.main) := by
  intro h
  let f : ℂ → (Fin 1 → ℂ) := fun z _ => z ^ 2
  let v : Fin (2 * 1) → (Fin 1 → ℂ) := ![fun _ => 1, fun _ => Complex.I]
  have hsurj : ∀ y : Fin 1 → ℂ, y ∈ Set.range f := by
    intro y
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (y 0) (by norm_num : 0 < 2)
    exact ⟨w, funext fun i => by fin_cases i; simpa [f] using hw⟩
  have hlin : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fin.sum_univ_two] at hg
    have h0 := congrFun hg 0
    simp [v] at h0
    have hr := congrArg Complex.re h0
    have hi := congrArg Complex.im h0
    simp at hr hi
    fin_cases i <;> simp [hr, hi]
  have hspan : ∀ ℓ ∈ Submodule.span ℤ (Set.range v), ∃ a b : ℤ, ℓ = fun _ => ((a : ℂ) + b * Complex.I) := by
    intro ℓ hℓ
    induction hℓ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      fin_cases j
      · exact ⟨1, 0, by funext i; simp [v]⟩
      · exact ⟨0, 1, by funext i; simp [v]⟩
    | zero => exact ⟨0, 0, by funext i; simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, b, rfl⟩ := hx
      obtain ⟨c, d, rfl⟩ := hy
      exact ⟨a + c, b + d, by funext i; simp; ring⟩
    | smul c x _ hx =>
      obtain ⟨a, b, rfl⟩ := hx
      exact ⟨c * a, c * b, by funext i; simp; ring⟩
  have hint : ∀ ℓ ∈ Submodule.span ℤ (Set.range v), ∀ ℓ' ∈ Submodule.span ℤ (Set.range v),
      ∃ m : ℤ, (dotProduct (star ℓ) ((1 : Matrix (Fin 1) (Fin 1) ℂ).mulVec ℓ')).im = m := by
    intro ℓ hℓ ℓ' hℓ'
    obtain ⟨a, b, rfl⟩ := hspan ℓ hℓ
    obtain ⟨c, d, rfl⟩ := hspan ℓ' hℓ'
    refine ⟨a * d - b * c, ?_⟩
    simp [dotProduct, Matrix.one_mulVec]
    ring
  have hinv : ∀ ℓ ∈ Submodule.span ℤ (Set.range v),
      (fun x => x + ℓ) '' Set.range f = Set.range f := by
    intro ℓ _
    ext y
    constructor
    · rintro ⟨x, _, rfl⟩
      exact hsurj _
    · intro hy
      exact ⟨y - ℓ, hsurj _, by simp⟩
  obtain ⟨a, b, hab⟩ := h 1 le_rfl f
    (differentiable_pi.mpr fun _ => differentiable_id.pow 2) v hlin
    ⟨1, Matrix.PosDef.one, hint⟩ hinv
  have e0 := congrFun (hab 0) 0
  have e1 := congrFun (hab 1) 0
  have e2 := congrFun (hab 2) 0
  simp [f] at e0 e1 e2
  have : (2 : ℂ) = 4 := by linear_combination (-1 : ℂ) * e0 + 0 * e1 + 0 * e2 + 2 * e1 - e2 + e2 - e2
  norm_num at this
