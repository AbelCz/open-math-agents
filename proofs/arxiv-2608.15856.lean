import OMAStatements.S_arxiv_2608_15856
import Mathlib

-- Credit: @AbelCz

open DirectSum in
theorem OMA.solution : type_of% @OMA.S_arxiv_2608_15856.main := by
  intro k A _ _ _ 𝒜 _ _ h0
  classical
  let S : Set A := {a | ∃ n, 0 < n ∧ a ∈ 𝒜 n}
  have hfg : (Submodule.span A S).FG := IsNoetherian.noetherian _
  obtain ⟨F, hFS, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).1 hfg
  have hF : ∀ f ∈ F, ∃ d, 0 < d ∧ f ∈ 𝒜 d := fun f hf => hFS hf
  choose! d hd using hF
  have key : ∀ n, 0 < n → ∀ a ∈ 𝒜 n, ∃ c : A → A,
      a = ∑ f ∈ F, (if d f ≤ n then (decompose 𝒜 (c f) (n - d f) : A) * f else 0) := by
    intro n hn a ha
    have haS : a ∈ Submodule.span A S := Submodule.subset_span ⟨n, hn, ha⟩
    rw [hspan] at haS
    obtain ⟨c, _, hc⟩ := Submodule.mem_span_finset.1 haS
    refine ⟨c, ?_⟩
    have h1 : (decompose 𝒜 a n : A) = a := decompose_of_mem_same 𝒜 ha
    have h2 : (decompose 𝒜 a n : A) = ∑ f ∈ F, (decompose 𝒜 (c f * f) n : A) := by
      rw [← hc]
      have := map_sum (GradedRing.proj 𝒜 n) (fun f => c f • f) F
      simpa [GradedRing.proj_apply] using this
    rw [← h1, h2]
    refine Finset.sum_congr rfl fun f hf => ?_
    split_ifs with hle
    · exact coe_decompose_mul_of_right_mem_of_le 𝒜 (hd f hf).2 hle
    · exact coe_decompose_mul_of_right_mem_of_not_le 𝒜 (hd f hf).2 hle
  set B : Subalgebra k A := Algebra.adjoin k (F : Set A) with hBdef
  have hB : ∀ n, ∀ a ∈ 𝒜 n, a ∈ B := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro a ha
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have : a ∈ (𝒜 0 : Set A) := ha
        rw [h0] at this
        obtain ⟨r, rfl⟩ := this
        exact B.algebraMap_mem r
      · obtain ⟨c, hc⟩ := key n hn a ha
        rw [hc]
        refine Subalgebra.sum_mem _ fun f hf => ?_
        split_ifs with hle
        · refine B.mul_mem ?_ (Algebra.subset_adjoin hf)
          exact ih (n - d f) (by have := (hd f hf).1; omega) _ (SetLike.coe_mem _)
        · exact B.zero_mem
  have htop : B = ⊤ := by
    rw [eq_top_iff]
    intro a _
    rw [← DirectSum.sum_support_decompose 𝒜 a]
    exact Subalgebra.sum_mem _ fun i _ => hB i _ (SetLike.coe_mem _)
  have hfd : ∀ n, (𝒜 n).FG := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have : 𝒜 0 = Submodule.span k {(1 : A)} := by
          ext a
          rw [Submodule.mem_span_singleton]
          have h1 : a ∈ 𝒜 0 ↔ a ∈ Set.range (algebraMap k A) := by rw [← h0]; rfl
          rw [h1]
          simp [Algebra.algebraMap_eq_smul_one]
        rw [this]
        exact Submodule.fg_span_singleton 1
      · let piece : A → Submodule k A := fun f =>
          if d f ≤ n then (𝒜 (n - d f)).map (LinearMap.mulRight k f) else ⊥
        have hpiece : ∀ f ∈ F, (piece f).FG := by
          intro f hf
          by_cases hle : d f ≤ n
          · simp only [piece, hle, if_true]
            exact (ih (n - d f) (by have := (hd f hf).1; omega)).map _
          · simp only [piece, hle, if_false]
            exact Submodule.fg_bot
        have heq : 𝒜 n = ⨆ f ∈ F, piece f := by
          apply le_antisymm
          · intro a ha
            obtain ⟨c, hc⟩ := key n hn a ha
            rw [hc]
            refine Submodule.sum_mem _ fun f hf => ?_
            have hmem : (if d f ≤ n then (decompose 𝒜 (c f) (n - d f) : A) * f else 0) ∈ piece f := by
              by_cases hle : d f ≤ n
              · simp only [piece, hle, if_true]
                exact ⟨(decompose 𝒜 (c f) (n - d f) : A), SetLike.coe_mem _, by simp⟩
              · simp only [piece, hle, if_false]
                exact Submodule.zero_mem _
            exact (le_iSup₂ (f := fun f (_ : f ∈ F) => piece f) f hf) hmem
          · refine iSup₂_le fun f hf => ?_
            by_cases hle : d f ≤ n
            · simp only [piece, hle, if_true]
              rintro _ ⟨y, hy, rfl⟩
              have := SetLike.GradedMul.mul_mem hy (hd f hf).2
              rw [Nat.sub_add_cancel hle] at this
              simpa using this
            · simp only [piece, hle, if_false]
              exact bot_le
        rw [heq]
        exact Submodule.fg_biSup F piece hpiece
  exact ⟨⟨⟨F, htop⟩⟩, fun n => (Submodule.fg_iff_finiteDimensional _).1 (hfd n)⟩
