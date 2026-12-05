import OMAStatements.S_mo_349626
import Mathlib

open Filter Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_349626.main) := by
  intro h
  have hnest : ∀ n : ℕ, OMA.S_mo_349626.circleDisk ((n:ℝ)+1) ((n:ℝ)+1) ⊆
      OMA.S_mo_349626.circleDisk (((n+1 : ℕ):ℝ)+1) (((n+1 : ℕ):ℝ)+1) := by
    intro n p hp
    simp only [OMA.S_mo_349626.circleDisk, Set.mem_setOf_eq] at hp ⊢
    push_cast
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have hx : 0 ≤ p.1 := by
      by_contra hneg
      push Not at hneg
      nlinarith [sq_nonneg p.2, sq_nonneg p.1]
    nlinarith
  have hW := h (fun n => (n:ℝ)+1) (fun n => (n:ℝ)+1) (fun n => by positivity) hnest
  set U : Set (ℝ × ℝ) := ⋃ n : ℕ, OMA.S_mo_349626.circleDisk ((n:ℝ)+1) ((n:ℝ)+1) with hU
  have h0 : ((0:ℝ), (0:ℝ)) ∈ U := by
    refine Set.mem_iUnion.2 ⟨0, ?_⟩
    simp [OMA.S_mo_349626.circleDisk]
  obtain ⟨K, hK, hKn⟩ := WeaklyLocallyCompactSpace.exists_compact_mem_nhds (⟨((0:ℝ), (0:ℝ)), h0⟩ : {p : ℝ × ℝ // p ∈ U})
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hKn
  have hcl : IsClosed (Subtype.val '' K) := (hK.image continuous_subtype_val).isClosed
  have hmem : ∀ k : ℕ, 1 / ((k:ℝ) + 1) < ε → ((1 / ((k:ℝ) + 1), ε / 2) : ℝ × ℝ) ∈ Subtype.val '' K := by
    intro k hk
    have hkpos : (0:ℝ) < 1 / ((k:ℝ) + 1) := by positivity
    obtain ⟨n, hn⟩ := exists_nat_ge (((1 / ((k:ℝ) + 1)) ^ 2 + (ε / 2) ^ 2) / (2 * (1 / ((k:ℝ) + 1))))
    have hq : ((1 / ((k:ℝ) + 1), ε / 2) : ℝ × ℝ) ∈ U := by
      refine Set.mem_iUnion.2 ⟨n, ?_⟩
      simp only [OMA.S_mo_349626.circleDisk, Set.mem_setOf_eq]
      rw [div_le_iff₀ (by positivity)] at hn
      nlinarith
    refine ⟨⟨_, hq⟩, hball ?_, rfl⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Prod.dist_eq]
    simp only [Real.dist_eq]
    refine max_lt ?_ ?_
    · rw [sub_zero, abs_of_pos hkpos]; exact hk
    · simp [abs_of_pos (by linarith : 0 < ε / 2)]; linarith
  have hlim : Tendsto (fun k : ℕ => ((1 / ((k:ℝ) + 1), ε / 2) : ℝ × ℝ)) atTop (𝓝 ((0:ℝ), ε / 2)) := by
    refine Tendsto.prodMk_nhds ?_ tendsto_const_nhds
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hev : ∀ᶠ k : ℕ in atTop, ((1 / ((k:ℝ) + 1), ε / 2) : ℝ × ℝ) ∈ Subtype.val '' K := by
    have : ∀ᶠ k : ℕ in atTop, 1 / ((k:ℝ) + 1) < ε :=
      (tendsto_one_div_add_atTop_nhds_zero_nat).eventually (gt_mem_nhds hε)
    filter_upwards [this] with k hk using hmem k hk
  have hin := hcl.mem_of_tendsto hlim hev
  obtain ⟨q, -, hq⟩ := hin
  have hqU := q.2
  rw [hq] at hqU
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hqU
  simp only [OMA.S_mo_349626.circleDisk, Set.mem_setOf_eq] at hn
  nlinarith [sq_nonneg ε]
