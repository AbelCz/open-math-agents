import OMAStatements.S_arxiv_2406_10201

open OMA.S_arxiv_2406_10201

namespace Son69b

variable {A : Type*} [Ring A] [CharP A 2]

lemma add_self_eq_zero' (a : A) : a + a = 0 := by
  have h2 : (2 : A) = 0 := by
    have := CharP.cast_eq_zero A 2
    simpa using this
  calc a + a = 2 * a := (two_mul a).symm
    _ = 0 := by rw [h2, zero_mul]

lemma central (d : A →+ A) (hcomm : ∀ a b : A, a * b = b * a + d a * d b) {a : A}
    (ha : d a = 0) (b : A) : a * b = b * a := by
  rw [hcomm, ha]; simp

lemma sq_add_of_ker (d : A →+ A) (hcomm : ∀ a b : A, a * b = b * a + d a * d b) {a : A}
    (ha : d a = 0) (b : A) : (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  have h := central d hcomm ha b
  have e : (a + b) ^ 2 = a ^ 2 + (a * b + b * a) + b ^ 2 := by noncomm_ring
  have : a * b + b * a = 0 := by rw [h]; exact add_self_eq_zero' _
  rw [this] at e
  simpa using e

lemma dd_sq (d : A →+ A) (hcomm : ∀ a b : A, a * b = b * a + d a * d b) (x : A) :
    d x * d x = 0 := by
  have := hcomm x x
  simpa using this

lemma ker_mul (d : A →+ A) (hprod : ∀ a b : A, d (a * b) = d a * b + a * d b) {a b : A}
    (ha : d a = 0) (hb : d b = 0) : d (a * b) = 0 := by
  rw [hprod, ha, hb]; simp

lemma sum_sq (d : A →+ A) (hcomm : ∀ a b : A, a * b = b * a + d a * d b) {ι : Type*}
    (s : Finset ι) (x : ι → A) (hx : ∀ i ∈ s, d (x i) = 0) :
    (∑ i ∈ s, x i) ^ 2 = ∑ i ∈ s, x i ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      sq_add_of_ker d hcomm (hx a (Finset.mem_insert_self _ _)),
      ih (fun i hi => hx i (Finset.mem_insert_of_mem hi))]

lemma ker_sum (d : A →+ A) {ι : Type*} (s : Finset ι) (x : ι → A)
    (hx : ∀ i ∈ s, d (x i) = 0) : d (∑ i ∈ s, x i) = 0 := by
  rw [map_sum]; exact Finset.sum_eq_zero hx

lemma entry_ker (d : A →+ A) {m n : ℕ} (g : Matrix (Indices m n) (Indices m n) A)
    (hg : blockForm d g) (i j : Fin m) : d (g (Sum.inl i) (Sum.inl j)) = 0 := by
  obtain ⟨F, C, B, D, E, hF, rfl⟩ := hg
  simpa using hF i j

lemma mul_entry (d : A →+ A) (hprod : ∀ a b : A, d (a * b) = d a * b + a * d b) {m n : ℕ}
    (g h : Matrix (Indices m n) (Indices m n) A) (hg : blockForm d g) (hh : blockForm d h)
    (i j : Fin m) :
    ∃ X, (g * h) (Sum.inl i) (Sum.inl j) =
      ∑ k : Fin m, g (Sum.inl i) (Sum.inl k) * h (Sum.inl k) (Sum.inl j) + d X := by
  obtain ⟨F, C, B, D, E, hF, rfl⟩ := hg
  obtain ⟨F', C', B', D', E', hF', rfl⟩ := hh
  refine ⟨(C * B') i j, ?_⟩
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Matrix.mul_apply, map_sum, hprod,
    Finset.sum_add_distrib]
  abel

end Son69b

open OMA.S_arxiv_2406_10201 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2406_10201.main := by
  intro A _ _ d h1 hprod hdd hcomm m n G hG
  have hkerSq : ∀ x : A, d x = 0 → d (x ^ 2) = 0 := by
    intro x hx; rw [sq]; exact Son69b.ker_mul d hprod hx hx
  have hbf : ∀ g : G, blockForm d g.val.val := fun g => (hG g.val).1 g.2
  let R := fixedRing d h1 hprod
  let phi : G →* Matrix (Fin m) (Fin m) R :=
    { toFun := fun g => Matrix.of fun i j =>
        ⟨(g.val.val (Sum.inl i) (Sum.inl j)) ^ 2,
          hkerSq _ (Son69b.entry_ker d _ (hbf g) i j)⟩
      map_one' := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Matrix.one_apply]
      map_mul' := by
        intro g h
        ext i j
        have key : ((g * h : G).val.val (Sum.inl i) (Sum.inl j) : A) ^ 2 =
            ∑ k : Fin m, (g.val.val (Sum.inl i) (Sum.inl k)) ^ 2 *
              (h.val.val (Sum.inl k) (Sum.inl j)) ^ 2 := by
          obtain ⟨X, hX⟩ := Son69b.mul_entry d hprod g.val.val h.val.val (hbf g) (hbf h) i j
          have hmul : ((g * h : G).val.val) = g.val.val * h.val.val := by simp
          have hk : ∀ k ∈ (Finset.univ : Finset (Fin m)),
              d (g.val.val (Sum.inl i) (Sum.inl k) * h.val.val (Sum.inl k) (Sum.inl j)) = 0 :=
            fun k _ => Son69b.ker_mul d hprod (Son69b.entry_ker d _ (hbf g) i k)
              (Son69b.entry_ker d _ (hbf h) k j)
          have h0 : d X * d X = 0 := Son69b.dd_sq d hcomm X
          have e1 : ((g * h : G).val.val (Sum.inl i) (Sum.inl j) : A) =
              ∑ k : Fin m, g.val.val (Sum.inl i) (Sum.inl k) * h.val.val (Sum.inl k) (Sum.inl j)
                + d X := by
            have := hX
            rw [← hmul] at this
            exact this
          rw [e1, Son69b.sq_add_of_ker d hcomm (Son69b.ker_sum d _ _ hk),
            Son69b.sum_sq d hcomm _ _ hk, sq (d X), h0, add_zero]
          apply Finset.sum_congr rfl
          intro k _
          have hc := Son69b.central d hcomm (Son69b.entry_ker d _ (hbf g) i k)
            (h.val.val (Sum.inl k) (Sum.inl j))
          calc (g.val.val (Sum.inl i) (Sum.inl k) * h.val.val (Sum.inl k) (Sum.inl j)) ^ 2
              = g.val.val (Sum.inl i) (Sum.inl k) *
                (h.val.val (Sum.inl k) (Sum.inl j) * g.val.val (Sum.inl i) (Sum.inl k)) *
                h.val.val (Sum.inl k) (Sum.inl j) := by rw [sq]; noncomm_ring
            _ = g.val.val (Sum.inl i) (Sum.inl k) *
                (g.val.val (Sum.inl i) (Sum.inl k) * h.val.val (Sum.inl k) (Sum.inl j)) *
                h.val.val (Sum.inl k) (Sum.inl j) := by rw [hc]
            _ = _ := by noncomm_ring
        simp only [Matrix.of_apply, Matrix.mul_apply]
        push_cast
        exact key }
  refine ⟨MonoidHom.toHomUnits phi, ?_⟩
  intro g i j
  rfl
