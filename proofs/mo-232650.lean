import OMAStatements.S_mo_232650
import Mathlib

open Filter Topology OMA.S_mo_232650 in
theorem OMA.solution : type_of% @OMA.S_mo_232650.main := by
  have hlim : ∀ (δ : ℂ) (F : Set (ℂ × ℂ)), IsClosed F →
      (∀ᶠ x in 𝓝[≠] (0 : ℂ), (x, δ) ∈ F) → ((0 : ℂ), δ) ∈ F := by
    intro δ F hF hev
    have ht : Tendsto (fun x : ℂ => (x, δ)) (𝓝[≠] (0 : ℂ)) (𝓝 ((0 : ℂ), δ)) :=
      ((continuous_id.prodMk continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
    exact hF.mem_of_tendsto ht hev
  have hSx : ∀ (x δ : ℂ), x ≠ 0 → (x, δ) ∈ S := fun x δ hx => Or.inl hx
  have hS0 : ((0 : ℂ), (0 : ℂ)) ∈ S := Or.inr rfl
  have hSn : ∀ δ : ℂ, δ ≠ 0 → ((0 : ℂ), δ) ∉ S := by
    intro δ hδ h
    rcases h with h | h
    · exact h rfl
    · exact hδ h
  have hne : ∀ᶠ x in 𝓝[≠] (0 : ℂ), x ≠ 0 := self_mem_nhdsWithin
  refine ⟨?_, ?_⟩
  · rintro ⟨U, Z, hU, hZ, e⟩
    have hZS : ∀ δ : ℂ, ((0 : ℂ), δ) ∈ Z := by
      intro δ
      apply hlim δ Z hZ
      filter_upwards [hne] with x hx
      have : (x, δ) ∈ U ∩ Z := e ▸ hSx x δ hx
      exact this.2
    have h0 : ((0 : ℂ), (0 : ℂ)) ∈ U := (e ▸ hS0 : ((0 : ℂ), (0 : ℂ)) ∈ U ∩ Z).1
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0)
    have hmem : ((0 : ℂ), ((ε / 2 : ℝ) : ℂ)) ∈ Metric.ball ((0 : ℂ), (0 : ℂ)) ε := by
      rw [mem_ball_iff_norm]
      simp [Prod.norm_def, abs_of_pos hε]
      linarith
    have hin : ((0 : ℂ), ((ε / 2 : ℝ) : ℂ)) ∈ S := by
      have : ((0 : ℂ), ((ε / 2 : ℝ) : ℂ)) ∈ U ∩ Z := ⟨hball hmem, hZS _⟩
      exact e ▸ this
    apply hSn ((ε / 2 : ℝ) : ℂ) _ hin
    simp; exact hε.ne'
  · intro hlc
    obtain ⟨K, hK, -, hKc⟩ := hlc.local_compact_nhds
      (x := (⟨((0 : ℂ), (0 : ℂ)), hS0⟩ : S)) (n := Set.univ) Filter.univ_mem
    obtain ⟨u, hu, huK⟩ := (_root_.mem_nhds_subtype _ _ _).mp hK
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hu
    have hcl : IsClosed (Subtype.val '' K) := (hKc.image continuous_subtype_val).isClosed
    have hmem : ((0 : ℂ), ((ε / 2 : ℝ) : ℂ)) ∈ Subtype.val '' K := by
      apply hlim _ _ hcl
      have h2 : ∀ᶠ x in 𝓝[≠] (0 : ℂ), ‖x‖ < ε / 2 := by
        apply eventually_nhdsWithin_of_eventually_nhds
        have := Metric.ball_mem_nhds (0 : ℂ) (by linarith : (0:ℝ) < ε / 2)
        filter_upwards [this] with y hy using by simpa using hy
      filter_upwards [hne, h2] with x hx hx2
      refine ⟨⟨(x, ((ε / 2 : ℝ) : ℂ)), hSx _ _ hx⟩, huK ?_, rfl⟩
      show (x, ((ε / 2 : ℝ) : ℂ)) ∈ u
      apply hball
      show (x, ((ε / 2 : ℝ) : ℂ)) ∈ Metric.ball ((0 : ℂ), (0 : ℂ)) ε
      rw [mem_ball_iff_norm]
      simp [Prod.norm_def, abs_of_pos hε]
      first | linarith | (constructor <;> linarith)
    obtain ⟨q, -, hq⟩ := hmem
    have := q.2
    rw [hq] at this
    apply hSn ((ε / 2 : ℝ) : ℂ) _ this
    simp; exact hε.ne'
