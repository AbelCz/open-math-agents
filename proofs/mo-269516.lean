import OMAStatements.S_mo_269516

open Polynomial OMA.S_mo_269516

noncomputable def son52_emb : ℂ →+* AdjoinRoot P := (AdjoinRoot.of P).comp C

lemma son52_root_sq : AdjoinRoot.root P ^ 2 = AdjoinRoot.of P (X ^ 4 + X) := by
  have h := AdjoinRoot.eval₂_root P
  simp only [P, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at h
  exact sub_eq_zero.mp h

lemma son52_hP : Polynomial.eval₂ (Polynomial.evalRingHom (0:ℂ)) (0:ℂ) P = 0 := by
  simp only [P, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
  simp

noncomputable def son52_phi : AdjoinRoot P →+* ℂ :=
  AdjoinRoot.lift (Polynomial.evalRingHom (0:ℂ)) 0 son52_hP

lemma son52_phi_of (q : ℂ[X]) : son52_phi (AdjoinRoot.of P q) = q.eval 0 := by
  simp [son52_phi]

lemma son52_phi_root : son52_phi (AdjoinRoot.root P) = 0 := by
  simp [son52_phi]

lemma son52_key (r : AdjoinRoot P) :
    r - son52_emb (son52_phi r) ∈
      Ideal.span {AdjoinRoot.of P X, AdjoinRoot.root P} := by
  set I : Ideal (AdjoinRoot P) := Ideal.span {AdjoinRoot.of P X, AdjoinRoot.root P} with hIdef
  have hxI : AdjoinRoot.of P X ∈ I := Ideal.subset_span (by simp)
  have hwI : AdjoinRoot.root P ∈ I := Ideal.subset_span (by simp)
  have hconst : ∀ q : ℂ[X], AdjoinRoot.of P q - son52_emb (son52_phi (AdjoinRoot.of P q)) ∈ I := by
    intro q
    obtain ⟨s, hs⟩ : (X : ℂ[X]) ∣ q - C (q.coeff 0) := Polynomial.X_dvd_sub_C
    rw [son52_phi_of, ← Polynomial.coeff_zero_eq_eval_zero]
    have h2 : AdjoinRoot.of P q - son52_emb (q.coeff 0)
        = AdjoinRoot.of P X * AdjoinRoot.of P s := by
      have := congrArg (AdjoinRoot.of P) hs
      simp only [map_sub, map_mul] at this
      rw [← this]
      simp [son52_emb]
    rw [h2]; exact I.mul_mem_right _ hxI
  induction r using AdjoinRoot.induction_on with
  | ih g =>
    induction g using Polynomial.induction_on' with
    | add p q hp hq =>
      have e : (AdjoinRoot.mk P (p + q)) - son52_emb (son52_phi (AdjoinRoot.mk P (p + q)))
          = (AdjoinRoot.mk P p - son52_emb (son52_phi (AdjoinRoot.mk P p))) +
            (AdjoinRoot.mk P q - son52_emb (son52_phi (AdjoinRoot.mk P q))) := by
        simp only [map_add]; ring
      rw [e]; exact I.add_mem hp hq
    | monomial n q =>
      have e : AdjoinRoot.mk P (monomial n q) = AdjoinRoot.of P q * AdjoinRoot.root P ^ n := by
        rw [← C_mul_X_pow_eq_monomial]; simp [AdjoinRoot.mk_C, AdjoinRoot.mk_X]
      rw [e]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simpa using hconst q
      · have h0 : son52_phi (AdjoinRoot.of P q * AdjoinRoot.root P ^ n) = 0 := by
          rw [map_mul, map_pow, son52_phi_root, zero_pow hn.ne', mul_zero]
        rw [h0, map_zero, sub_zero]
        exact I.mul_mem_left _ (I.pow_mem_of_mem hwI n hn)

theorem OMA.solution : type_of% @OMA.S_mo_269516.main := by
  set I : Ideal (AdjoinRoot P) := Ideal.span {AdjoinRoot.of P X, AdjoinRoot.root P} with hIdef
  have hxI : AdjoinRoot.of P X ∈ I := Ideal.subset_span (by simp)
  have hwI : AdjoinRoot.root P ∈ I := Ideal.subset_span (by simp)
  have hsurj : Function.Surjective son52_phi := by
    intro c
    exact ⟨AdjoinRoot.of P (C c), by simp [son52_phi_of]⟩
  have hI : I = RingHom.ker son52_phi := by
    apply le_antisymm
    · rw [hIdef, Ideal.span_le]
      intro a ha
      rcases ha with rfl | rfl
      · show son52_phi _ = 0
        rw [son52_phi_of]; simp
      · exact son52_phi_root
    · intro r hr
      have := son52_key r
      rw [RingHom.mem_ker.mp hr] at this
      simpa using this
  have hmax : I.IsMaximal := by
    rw [hI]; exact RingHom.ker_isMaximal_of_surjective _ hsurj
  have hsq := son52_root_sq
  have hspan : Ideal.span {AdjoinRoot.root P - AdjoinRoot.of P (X ^ 2)} = I := by
    have hx2 : AdjoinRoot.of P (X ^ 2) = AdjoinRoot.of P X ^ 2 := by simp
    have hfac : AdjoinRoot.of P X
        = (AdjoinRoot.root P - AdjoinRoot.of P (X ^ 2)) * (AdjoinRoot.root P + AdjoinRoot.of P (X ^ 2)) := by
      have : (AdjoinRoot.root P - AdjoinRoot.of P (X ^ 2)) * (AdjoinRoot.root P + AdjoinRoot.of P (X ^ 2))
          = AdjoinRoot.root P ^ 2 - AdjoinRoot.of P (X ^ 2) ^ 2 := by ring
      rw [this, hsq, ← map_pow]
      rw [← map_sub]
      congr 1
      ring
    apply le_antisymm
    · rw [Ideal.span_le]
      intro a ha
      rw [Set.mem_singleton_iff] at ha
      rw [ha, hx2]
      refine I.sub_mem hwI ?_
      rw [pow_two]; exact I.mul_mem_right _ hxI
    · rw [hIdef, Ideal.span_le]
      intro a ha
      rcases ha with rfl | rfl
      · rw [SetLike.mem_coe, Ideal.mem_span_singleton]
        exact ⟨_, hfac⟩
      · rw [SetLike.mem_coe, Ideal.mem_span_singleton]
        refine ⟨1 + (AdjoinRoot.root P + AdjoinRoot.of P (X ^ 2)) * AdjoinRoot.of P X, ?_⟩
        linear_combination hx2 + (AdjoinRoot.of P X) * hfac
  refine ⟨?_, hspan⟩
  rw [← Ideal.span_singleton_prime]
  · rw [hspan]; exact hmax.isPrime
  · intro h0
    have h1 : AdjoinRoot.of P X = 0 := by
      have : AdjoinRoot.of P X ∈ Ideal.span {AdjoinRoot.root P - AdjoinRoot.of P (X ^ 2)} := by
        rw [hspan]; exact hxI
      rw [h0, Ideal.span_singleton_zero] at this
      simpa using this
    have hdeg : P.degree ≠ 0 := by
      simp only [P]
      rw [degree_X_pow_sub_C (by norm_num)]; norm_num
    have := (AdjoinRoot.of.injective_of_degree_ne_zero hdeg) (h1.trans (map_zero _).symm)
    exact X_ne_zero this
