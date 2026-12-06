import OMAStatements.S_mo_50156
import Mathlib

open OMA.S_mo_50156

theorem son18_compact (W : Submodule ℝ Vec) : IsCompact (testBall W) := by
  have hc : IsClosed (testBall W) := by
    have h1 : IsClosed (W : Set Vec) := Submodule.closed_of_finiteDimensional W
    have h2 : IsClosed {y : Vec | ∑ j, |y j| ≤ 1} :=
      isClosed_le (by fun_prop) continuous_const
    exact h1.inter h2
  refine Metric.isCompact_of_isClosed_isBounded hc ?_
  refine (Metric.isBounded_closedBall (x := (0 : Vec)) (r := 1)).subset ?_
  intro y hy
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  rw [Real.norm_eq_abs]
  have h3 := hy.2
  have : |y j| ≤ ∑ k, |y k| :=
    Finset.single_le_sum (f := fun k => |y k|) (fun k _ => abs_nonneg _) (Finset.mem_univ j)
  linarith

theorem son18_e (W : Submodule ℝ Vec) (V : Submodule ℝ Vec)
    (h : ∀ x ∈ V, ‖x‖ = sSup (pairing x '' testBall W)) (i : Fin 3)
    (hx : (fun j => if j = i then (2:ℝ) else -1) ∈ V) :
    (Pi.single i (1:ℝ) : Vec) ∈ W := by
  set x : Vec := fun j => if j = i then (2:ℝ) else -1 with hxdef
  have hn : ‖x‖ = 2 := by
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro j
      rw [Real.norm_eq_abs, hxdef]
      dsimp only
      split_ifs <;> norm_num
    · have := norm_le_pi_norm x i
      rw [hxdef] at this
      simpa using this
  have hs := h x hx
  rw [hn] at hs
  have hcont : Continuous (pairing x) := by unfold pairing; fun_prop
  obtain ⟨y, hy, hmax⟩ := (son18_compact W).exists_isMaxOn ⟨0, W.zero_mem, by simp⟩
    hcont.continuousOn
  have hg : IsGreatest (pairing x '' testBall W) (pairing x y) :=
    ⟨Set.mem_image_of_mem _ hy, by rintro _ ⟨z, hz, rfl⟩; exact hmax hz⟩
  have hp : pairing x y = 2 := by rw [← hg.csSup_eq, ← hs]
  obtain ⟨hyW, hy1⟩ := hy
  rw [Fin.sum_univ_three] at hy1
  have key : y = Pi.single i 1 := by
    unfold pairing at hp
    rw [Fin.sum_univ_three] at hp
    have a0 := abs_nonneg (y 0)
    have a1 := abs_nonneg (y 1)
    have a2 := abs_nonneg (y 2)
    have b0 := le_abs_self (y 0)
    have b1 := le_abs_self (y 1)
    have b2 := le_abs_self (y 2)
    have c0 := neg_abs_le (y 0)
    have c1 := neg_abs_le (y 1)
    have c2 := neg_abs_le (y 2)
    fin_cases i <;> simp [hxdef] at hp <;> ext j <;> fin_cases j <;> simp <;> linarith
  rw [← key]; exact hyW

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_50156.main) := by
  intro h
  let φ : Vec →ₗ[ℝ] ℝ := ∑ j, LinearMap.proj j
  have hφ : ∀ x, φ x = ∑ j, x j := by intro x; simp [φ]
  have hsurj : Function.Surjective φ := fun c => ⟨Pi.single 0 c, by simp [hφ, Fin.sum_univ_three]⟩
  have hrange : Module.finrank ℝ (LinearMap.range φ) = 1 := by
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top]; simp
  have hV : Module.finrank ℝ (LinearMap.ker φ) = 2 := by
    have := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrange, Module.finrank_fin_fun] at this
    omega
  obtain ⟨W, hW, hx⟩ := h (LinearMap.ker φ) hV
  have mem : ∀ i : Fin 3, (Pi.single i (1:ℝ) : Vec) ∈ W := by
    intro i
    apply son18_e W (LinearMap.ker φ) hx i
    rw [LinearMap.mem_ker, hφ, Fin.sum_univ_three]
    fin_cases i <;> simp <;> norm_num
  have htop : W = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have : v = ∑ j, v j • (Pi.single j (1:ℝ) : Vec) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    rw [this]
    exact W.sum_mem fun j _ => W.smul_mem _ (mem j)
  rw [htop, finrank_top, Module.finrank_fin_fun] at hW
  omega
