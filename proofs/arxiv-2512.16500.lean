import OMAStatements.S_arxiv_2512_16500
import Mathlib

open OMA.S_arxiv_2512_16500 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2512_16500.main := by
  intro X X' Y _ _ _ _ _ _ _ x₀ x₀' y₀ k hk s
  have hcomp : ∀ (n : ℕ) (p' : Fin n → X') (v : BasedMap x₀ y₀ →₀ ℤ),
      (Finsupp.mapDomain (precompose k) v).mapDomain (fun (f : BasedMap x₀' y₀) i => f.val (p' i)) =
      v.mapDomain (fun (f : BasedMap x₀ y₀) i => f.val (k.val (p' i))) := by
    intro n p' v
    rw [← Finsupp.mapDomain_comp]
    rfl
  ext v
  simp only [filtration, Set.mem_setOf_eq, Set.mem_preimage]
  constructor
  · intro h n hn p'
    rw [hcomp]
    exact h n hn (fun i => k.val (p' i))
  · intro h n hn p
    choose q hq using hk
    have := h n hn (fun i => q (p i))
    rw [hcomp] at this
    simpa only [hq] using this
