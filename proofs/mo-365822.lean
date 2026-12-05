import OMAStatements.S_mo_365822
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_365822.main := by
  intro k A B K L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p m q
  classical
  -- a separating element
  obtain ⟨x, hx⟩ : ∃ x : B, ∀ ij : {ij : Fin m × Fin m // ij.1 ≠ ij.2},
      ((q ij.1.1).1 : B →ₐ[k] k) x - (q ij.1.2).1 x ≠ 0 := by
    refine Module.Dual.exists_forall_ne_zero_of_forall_exists
      (fun ij : {ij : Fin m × Fin m // ij.1 ≠ ij.2} =>
        (((q ij.1.1).1 : B →ₐ[k] k).toLinearMap - ((q ij.1.2).1 : B →ₐ[k] k).toLinearMap)) ?_
    intro ij
    have hne : (q ij.1.1) ≠ (q ij.1.2) := fun h => ij.2 (q.injective h)
    have hne' : ((q ij.1.1).1 : B →ₐ[k] k) ≠ (q ij.1.2).1 := fun h => hne (Subtype.ext h)
    obtain ⟨b, hb⟩ := DFunLike.ne_iff.mp hne'
    exact ⟨b, by simpa [sub_eq_zero] using hb⟩
  have hint : IsIntegral A x := Algebra.IsIntegral.isIntegral x
  have hmin : minpoly K (algebraMap B L x) = (minpoly A x).map (algebraMap A K) :=
    minpoly.isIntegrallyClosed_eq_field_fractions K L hint
  have hdeg : (minpoly A x).natDegree ≤ Module.finrank K L := by
    have h1 := minpoly.natDegree_le (A := K) (algebraMap B L x)
    rw [hmin, (minpoly.monic hint).natDegree_map] at h1
    exact h1
  set P := minpoly A x with hP
  have hPm : P.Monic := minpoly.monic hint
  set Pk : Polynomial k := P.map (p : A →+* k) with hPk
  have hPkm : Pk.Monic := hPm.map _
  have hPkdeg : Pk.natDegree = P.natDegree := hPm.natDegree_map _
  have hroot : ∀ i, Pk.IsRoot ((q i).1 x) := by
    intro i
    have h0 : Polynomial.eval₂ (algebraMap A B) x P = 0 := by
      have := minpoly.aeval A x
      rwa [Polynomial.aeval_def] at this
    have h1 := Polynomial.hom_eval₂ P (algebraMap A B) ((q i).1 : B →ₐ[k] k).toRingHom x
    rw [h0, map_zero] at h1
    have e : (((q i).1 : B →ₐ[k] k).toRingHom).comp (algebraMap A B) = (p : A →+* k) := by
      ext a
      exact (q i).2 a
    rw [e] at h1
    show Polynomial.eval _ Pk = 0
    rw [hPk, Polynomial.eval_map]
    exact h1.symm
  have hinj : Function.Injective (fun i => (q i).1 x) := by
    intro i j hij
    by_contra hne
    exact hx ⟨(i, j), hne⟩ (by simp only; rw [sub_eq_zero]; exact hij)
  have hsub : (Finset.univ.image (fun i => (q i).1 x)) ⊆ Pk.roots.toFinset := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPkm.ne_zero]
    exact hroot i
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at h1
  calc m ≤ Pk.roots.toFinset.card := h1
    _ ≤ Pk.roots.card := Multiset.toFinset_card_le _
    _ ≤ Pk.natDegree := Polynomial.card_roots' _
    _ ≤ Module.finrank K L := by rw [hPkdeg]; exact hdeg
