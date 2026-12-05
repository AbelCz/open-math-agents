import OMAStatements.S_mo_458240
import Mathlib

open OMA.S_mo_458240 in
theorem son458_contr (n : ℕ) (X : Type*) [TopologicalSpace X] [ContractibleSpace X] :
    ContractibleSpace (Quotient (permutationSetoid X n)) := by
  rw [contractible_iff_id_nullhomotopic]
  obtain ⟨y0, ⟨F⟩⟩ := (contractible_iff_id_nullhomotopic X).1 inferInstance
  let π : (Fin n → X) → Quotient (permutationSetoid X n) := Quotient.mk _
  have hπ : IsOpenQuotientMap π := by
    refine ⟨Quotient.mk_surjective, continuous_quotient_mk', ?_⟩
    intro U hU
    show IsOpen (π ⁻¹' (π '' U))
    have : π ⁻¹' (π '' U) = ⋃ σ : Equiv.Perm (Fin n), (fun x : Fin n → X => fun i => x (σ i)) ⁻¹' U := by
      ext x
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
      constructor
      · rintro ⟨y, hy, hxy⟩
        obtain ⟨σ, hσ⟩ := Quotient.exact hxy
        exact ⟨σ, by convert hy using 1; funext i; exact (hσ i).symm⟩
      · rintro ⟨σ, hσ⟩
        exact ⟨_, hσ, Quotient.sound ⟨σ, fun i => rfl⟩⟩
    rw [show π ⁻¹' (π '' U) = _ from this]
    exact isOpen_iUnion fun σ => hU.preimage (by fun_prop)
  let G : unitInterval × (Fin n → X) → (Fin n → X) := fun p i => F (p.1, p.2 i)
  have hG : Continuous G :=
    continuous_pi fun i => F.continuous.comp (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))
  let K : unitInterval × Quotient (permutationSetoid X n) → Quotient (permutationSetoid X n) :=
    fun p => Quotient.liftOn p.2 (fun x => π (G (p.1, x))) (by
      rintro x y ⟨σ, hσ⟩
      exact Quotient.sound ⟨σ, fun i => by simp only [G]; rw [hσ i]⟩)
  have hK : Continuous K := by
    refine (IsOpenQuotientMap.id.prodMap hπ).isQuotientMap.continuous_iff.2 ?_
    exact continuous_quotient_mk'.comp hG
  refine ⟨π (fun _ => y0), ⟨⟨⟨K, hK⟩, ?_, ?_⟩⟩⟩
  · intro s
    induction s using Quotient.inductionOn with
    | h x =>
      show π (fun i => F (0, x i)) = π x
      congr 1
      funext i
      exact F.apply_zero (x i)
  · intro s
    induction s using Quotient.inductionOn with
    | h x =>
      show π (fun i => F (1, x i)) = π (fun _ => y0)
      congr 1
      funext i
      exact F.apply_one (x i)

open OMA.S_mo_458240 in
theorem OMA.solution : type_of% @OMA.S_mo_458240.main := by
  intro n _
  refine ⟨fun X _ _ => son458_contr n X, fun x => ?_⟩
  haveI : ContractibleSpace (Quotient (permutationSetoid (ℝ × ℝ) n)) := son458_contr n (ℝ × ℝ)
  infer_instance
