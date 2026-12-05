import OMAStatements.S_mo_457964

-- Problem: What is the Fourier transform in modular representation theory?
-- Upstream: formal-conjectures statements/mo-457964.lean:0 (declaration OMA.S_mo_457964.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.


open OMA.S_mo_457964 MonoidAlgebra

lemma son44_fc {k G : Type} [Field k] [Group G] (f e : MonoidAlgebra k G) :
    fourierCoordinate f e = f * e := by
  unfold fourierCoordinate
  rw [← Finsupp.sum_mul]
  congr 1
  exact sum_coeff_single f

theorem OMA.solution : type_of% @OMA.S_mo_457964.main := by
  intro k G ι _ _ _ _ p _ _ _ e hc hid _ horth hsum
  classical
  let F : MonoidAlgebra k G ≃ (∀ i, block (e i)) :=
    { toFun := fun f i => ⟨f * e i, by rw [mul_assoc, hid]⟩
      invFun := fun v => ∑ i, (v i).val
      left_inv := fun f => by
        simp only
        rw [← Finset.mul_sum, hsum, mul_one]
      right_inv := fun v => by
        funext i
        apply Subtype.ext
        simp only
        rw [Finset.sum_mul, Finset.sum_eq_single i]
        · exact (v i).2
        · intro j _ hji
          have := (v j).2
          rw [← this, mul_assoc, horth j i hji, mul_zero]
        · intro h; exact absurd (Finset.mem_univ i) h }
  refine ⟨F, ?_, ?_, ?_⟩
  · intro f i
    rw [son44_fc]; rfl
  · intro v; rfl
  · intro f g i
    show f * g * e i = (f * e i) * (g * e i)
    calc f * g * e i = f * (g * e i) := by rw [mul_assoc]
      _ = f * (g * e i * e i) := by rw [mul_assoc g, hid]
      _ = f * (e i * (g * e i)) := by rw [hc i (g * e i)]
      _ = (f * e i) * (g * e i) := by rw [← mul_assoc]
