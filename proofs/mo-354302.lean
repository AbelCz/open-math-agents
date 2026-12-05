import OMAStatements.S_mo_354302
import Mathlib

open OMA.S_mo_354302

theorem OMA.solution : type_of% @OMA.S_mo_354302.main := by
  refine ⟨⟨MvPolynomial.X 0, ?_, ?_⟩, ?_⟩
  · intro K _
    rw [MvPolynomial.map_X]
    exact (Ideal.span_singleton_prime (MvPolynomial.X_prime.ne_zero)).mpr MvPolynomial.X_prime
  · intro p hp
    have : Fact p.Prime := ⟨hp⟩
    have hpts : points p (MvPolynomial.X 0) = {x | x 0 = 0} := by
      ext x; simp [points]
    refine ⟨?_, ?_, ?_⟩
    · rw [hpts]
      have : Nat.card {x : Fin 2 → ZMod p | x 0 = 0} = Nat.card (ZMod p) := by
        apply Nat.card_congr
        exact
          { toFun := fun x => x.1 1
            invFun := fun a => ⟨![0, a], rfl⟩
            left_inv := by
              rintro ⟨x, hx⟩
              apply Subtype.ext
              funext i
              have hx' : x 0 = 0 := hx
              fin_cases i <;> simp [hx']
            right_inv := fun a => rfl }
      rw [this, Nat.card_zmod]
    · have : project p (MvPolynomial.X 0) 0 = {0} := by
        ext a
        simp only [project, hpts, Set.mem_image, Set.mem_setOf_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact hx
        · rintro rfl; exact ⟨![0, 0], rfl, rfl⟩
      rw [this]; simp
    · have : project p (MvPolynomial.X 0) 1 = Set.univ := by
        ext a
        simp only [project, hpts, Set.mem_image, Set.mem_setOf_eq, Set.mem_univ, iff_true]
        exact ⟨![0, a], rfl, rfl⟩
      rw [this, Nat.card_univ, Nat.card_zmod]
  · intro n K _ S
    classical
    have hinj : Function.Injective
        (fun x : S => (fun i : Fin n => (⟨x.1 i, ⟨x.1, x.2, rfl⟩⟩ : (fun x : Fin n → K => x i) '' S))) := by
      intro x y h
      apply Subtype.ext
      funext i
      exact congrArg (fun f => (f i).1) h
    calc Nat.card S ≤ Nat.card (∀ i : Fin n, ((fun x : Fin n → K => x i) '' S)) :=
          Nat.card_le_card_of_injective _ hinj
      _ = ∏ i : Fin n, Nat.card ((fun x : Fin n → K => x i) '' S) := Nat.card_pi
