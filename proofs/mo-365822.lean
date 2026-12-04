import OMAStatements.S_mo_365822
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_365822.main := by
  intro k A B K L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p m q
  classical
  -- separating element
  let s : Finset (Subspace k B) := Finset.image
    (fun ij : {x : Fin m × Fin m // x.1 ≠ x.2} =>
      LinearMap.ker ((q ij.1.1).1.toLinearMap - (q ij.1.2).1.toLinearMap)) Finset.univ
  have hs : (⊤ : Subspace k B) ∉ s := by
    intro h
    obtain ⟨ij, -, hij⟩ := Finset.mem_image.1 h
    apply ij.2
    apply q.injective
    apply Subtype.ext
    apply AlgHom.ext
    intro b
    have hb : b ∈ LinearMap.ker ((q ij.1.1).1.toLinearMap - (q ij.1.2).1.toLinearMap) := by
      rw [hij]; trivial
    simpa [sub_eq_zero] using hb
  have hne := Subspace.biUnion_ne_univ_of_top_notMem hs
  obtain ⟨b, hb⟩ : ∃ b : B, b ∉ ⋃ p ∈ s, (p : Set B) := by
    by_contra hcon
    push Not at hcon
    exact hne (Set.eq_univ_of_forall hcon)
  have hinj : Function.Injective (fun i : Fin m => (q i).1 b) := by
    intro i j hij
    by_contra hne'
    apply hb
    simp only [Set.mem_iUnion]
    refine ⟨_, Finset.mem_image.2 ⟨⟨(i, j), hne'⟩, Finset.mem_univ _, rfl⟩, ?_⟩
    simpa [sub_eq_zero] using hij
  have hint : IsIntegral A b := Algebra.IsIntegral.isIntegral b
  have hdeg : (minpoly A b).natDegree ≤ Module.finrank K L := by
    have h1 := minpoly.isIntegrallyClosed_eq_field_fractions K L hint
    have h2 : (minpoly K (algebraMap B L b)).natDegree ≤ Module.finrank K L :=
      minpoly.natDegree_le _
    rw [h1, (minpoly.monic hint).natDegree_map] at h2
    exact h2
  set P : k[X] := (minpoly A b).map (p : A →+* k) with hP
  have hPm : P.Monic := (minpoly.monic hint).map _
  have hPd : P.natDegree = (minpoly A b).natDegree := (minpoly.monic hint).natDegree_map _
  have hroot : ∀ i, (q i).1 b ∈ P.roots := by
    intro i
    rw [mem_roots hPm.ne_zero, IsRoot, hP, eval_map]
    have h0 : (q i).1 (aeval b (minpoly A b)) = 0 := by rw [minpoly.aeval]; simp
    have h1 : ((q i).1 : B →+* k).comp (algebraMap A B) = (p : A →+* k) :=
      RingHom.ext fun a => (q i).2 a
    have h2 := hom_eval₂ (minpoly A b) (algebraMap A B) ((q i).1 : B →+* k) b
    rw [h1] at h2
    exact h2.symm.trans (by rw [← aeval_def]; exact h0)
  have hcard : (Finset.image (fun i : Fin m => (q i).1 b) Finset.univ).card ≤ P.natDegree := by
    apply card_le_degree_of_subset_roots
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (show x ∈ Finset.image (fun i : Fin m => (q i).1 b) Finset.univ from hx)
    exact hroot i
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hcard
  omega
