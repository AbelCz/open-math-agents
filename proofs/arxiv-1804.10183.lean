import OMAStatements.S_arxiv_1804_10183

namespace OMA.Fab

open OMA.S_arxiv_1804_10183 MeasureTheory ProbabilityTheory Set

lemma law {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x : ℕ → Ω → ℤ) (hm : ∀ i, Measurable (x i)) (hi : iIndepFun x μ)
    (hid : ∀ i, IdentDistrib (x i) (x 0) μ μ) {m : ℕ} (σ : Fin m → ℕ)
    (hσ : Function.Injective σ) (S : Set (Fin m → ℤ)) :
    μ {ω | (fun i => x (σ i) ω) ∈ S} = Measure.pi (fun _ : Fin m => μ.map (x 0)) S := by
  have hind : iIndepFun (fun i : Fin m => x (σ i)) μ := hi.precomp hσ
  have hmap := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hm (σ i)).aemeasurable)).mp hind
  have hpi : (fun i : Fin m => μ.map (x (σ i))) = fun _ : Fin m => μ.map (x 0) :=
    funext fun i => (hid (σ i)).map_eq
  rw [hpi] at hmap
  rw [← hmap, Measure.map_apply (measurable_pi_lambda _ fun i => hm (σ i))
    (Set.to_countable S).measurableSet]
  rfl

end OMA.Fab

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_10183.main := by
  intro Ω _ μ _ x hm hi hid j n hjn
  intro record survives firstLadderAfter lastLadder
  have h3 : μ record = μ survives :=
    (OMA.Fab.law μ x hm hi hid (fun i : Fin j => i.rev.val)
      (fun a b h => Fin.rev_injective (Fin.ext h))
      {a : Fin j → ℤ | ∀ k : Fin j, 0 ≤ OMA.S_arxiv_1804_10183.prefixSum a k}).trans
    (OMA.Fab.law μ x hm hi hid (fun i : Fin j => i.val) Fin.val_injective
      {a : Fin j → ℤ | ∀ k : Fin j, 0 ≤ OMA.S_arxiv_1804_10183.prefixSum a k}).symm
  have h2 : μ {ω : Ω | ∀ k : Fin (n - j),
      OMA.S_arxiv_1804_10183.prefixSum (fun i : Fin (n - j) => x (j + i.val) ω) k < 0} =
      μ firstLadderAfter :=
    (OMA.Fab.law μ x hm hi hid (fun i : Fin (n - j) => j + i.val)
      (fun a b h => Fin.ext (Nat.add_left_cancel h))
      {a : Fin (n - j) → ℤ | ∀ k : Fin (n - j), OMA.S_arxiv_1804_10183.prefixSum a k < 0}).trans
    (OMA.Fab.law μ x hm hi hid (fun i : Fin (n - j) => i.val) Fin.val_injective
      {a : Fin (n - j) → ℤ | ∀ k : Fin (n - j), OMA.S_arxiv_1804_10183.prefixSum a k < 0}).symm
  have hdisj : Disjoint (Finset.range j) (Finset.Ico j n) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    rw [Finset.mem_range] at ha
    rw [Finset.mem_Ico] at hb
    omega
  have hind := hi.indepFun_finset (Finset.range j) (Finset.Ico j n) hdisj hm
  have h1 : μ lastLadder = μ record * μ {ω : Ω | ∀ k : Fin (n - j),
      OMA.S_arxiv_1804_10183.prefixSum (fun i : Fin (n - j) => x (j + i.val) ω) k < 0} :=
    hind.measure_inter_preimage_eq_mul
      {b : (Finset.range j) → ℤ | ∀ k : Fin j, 0 ≤ OMA.S_arxiv_1804_10183.prefixSum
        (fun i : Fin j => b ⟨i.rev.val, Finset.mem_range.mpr i.rev.isLt⟩) k}
      {b : (Finset.Ico j n) → ℤ | ∀ k : Fin (n - j), OMA.S_arxiv_1804_10183.prefixSum
        (fun i : Fin (n - j) => b ⟨j + i.val, Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by omega⟩⟩) k < 0}
      (Set.to_countable _).measurableSet (Set.to_countable _).measurableSet
  exact ⟨by rw [h1, h2], by rw [h3]⟩
