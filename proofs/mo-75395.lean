import OMAStatements.S_mo_75395

theorem OMA.solution : type_of% @OMA.S_mo_75395.main := by
  intro n E _ _ L b
  dsimp only
  classical
  let φ : L → (Fin n → ZMod 2) := fun x i => ((b.repr x i : ℤ) : ZMod 2)
  have φadd : ∀ x y, φ (x + y) = φ x + φ y := by
    intro x y; ext i; simp [φ]
  have φsub : ∀ x y, φ (x - y) = φ x - φ y := by
    intro x y; ext i; simp [φ]
  have φdbl : ∀ z : L, φ (2 • z) = 0 := by
    intro z; ext i
    simp [φ]
    left; decide
  have hdiv : ∀ x : L, φ x = 0 → ∃ z : L, x = 2 • z := by
    intro x hx
    have hev : ∀ i, (2 : ℤ) ∣ b.repr x i := by
      intro i
      have := congrFun hx i
      simpa [φ, ZMod.intCast_zmod_eq_zero_iff_dvd] using this
    refine ⟨b.repr.symm (Finsupp.equivFunOnFinite.symm (fun i => b.repr x i / 2)), ?_⟩
    apply b.repr.injective
    ext i
    simp
    exact (Int.mul_ediv_cancel' (hev i)).symm
  let P : L → Prop := fun x => x ≠ 0 ∧ ∀ y : L, y ≠ 0 → ‖(x : E)‖ ≤ ‖(y : E)‖
  have hfib : ∀ x y : L, P x → P y → φ x = φ y → x = y ∨ x = -y := by
    intro x y hx hy hφ
    have hxy : ‖(x : E)‖ = ‖(y : E)‖ := le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)
    obtain ⟨u, hu⟩ := hdiv (x - y) (by rw [φsub, hφ, sub_self])
    obtain ⟨w, hw⟩ := hdiv (x + y) (by
      rw [φadd, hφ]; ext i; simp [CharTwo.add_self_eq_zero])
    by_contra hne
    push_neg at hne
    have hu0 : u ≠ 0 := by
      rintro rfl
      apply hne.1
      rw [smul_zero] at hu
      exact sub_eq_zero.mp hu
    have hw0 : w ≠ 0 := by
      rintro rfl
      apply hne.2
      rw [smul_zero] at hw
      exact eq_neg_of_add_eq_zero_left hw
    have e1 : ((x : E) - y) = (u : E) + u := by
      have := congrArg (fun z : L => (z : E)) hu
      simpa [two_smul] using this
    have e2 : ((x : E) + y) = (w : E) + w := by
      have := congrArg (fun z : L => (z : E)) hw
      simpa [two_smul] using this
    have hpar := parallelogram_law_with_norm ℝ (x : E) (y : E)
    rw [e1, e2, ← two_smul ℝ, ← two_smul ℝ, norm_smul, norm_smul] at hpar
    have hxpos : 0 < ‖(x : E)‖ := by
      rw [norm_pos_iff]
      intro h
      apply hx.1
      exact Subtype.ext h
    have h1 := hx.2 u hu0
    have h2 := hx.2 w hw0
    simp only [Real.norm_two] at hpar
    rw [← hxy] at hpar
    nlinarith
  have hne0 : ∀ x : L, P x → φ x ≠ 0 := by
    intro x hx h0
    obtain ⟨z, hz⟩ := hdiv x h0
    have hz0 : z ≠ 0 := by
      rintro rfl
      apply hx.1
      simpa using hz
    have e : (x : E) = (z : E) + z := by
      have := congrArg (fun z : L => (z : E)) hz
      simpa [two_smul] using this
    have hle := hx.2 z hz0
    have hzpos : 0 < ‖(z : E)‖ := by
      rw [norm_pos_iff]
      intro h
      apply hz0
      exact Subtype.ext h
    rw [e, ← two_smul ℝ, norm_smul, Real.norm_two] at hle
    linarith
  have key : ∀ T : Finset L, (∀ x ∈ T, P x) → T.card ≤ 2 * (2 ^ n - 1) := by
    intro T hT
    have himg : T.image φ ⊆ (Finset.univ : Finset (Fin n → ZMod 2)).erase 0 := by
      intro q hq
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      exact hne0 x (hT x hx)
    have hfibcard : ∀ q ∈ T.image φ, (T.filter (fun x => φ x = q)).card ≤ 2 := by
      intro q hq
      obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp hq
      calc (T.filter (fun x => φ x = φ x0)).card ≤ ({x0, -x0} : Finset L).card := by
            apply Finset.card_le_card
            intro x hx
            rw [Finset.mem_filter] at hx
            rcases hfib x x0 (hT x hx.1) (hT x0 hx0) hx.2 with h | h
            · simp [h]
            · simp [h]
        _ ≤ 2 := Finset.card_le_two
    calc T.card ≤ 2 * (T.image φ).card := Finset.card_le_mul_card_image T 2 hfibcard
      _ ≤ 2 * ((Finset.univ : Finset (Fin n → ZMod 2)).erase 0).card := by
          gcongr
      _ = 2 * (2 ^ n - 1) := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
          simp [Fintype.card_fun, ZMod.card]
  show Finite {x : L // P x} ∧ Nat.card {x : L // P x} ≤ 2 * (2 ^ n - 1)
  have hfin : Finite {x : L // P x} := by
    by_contra h
    rw [not_finite_iff_infinite] at h
    obtain ⟨T, hT⟩ := Infinite.exists_subset_card_eq {x : L // P x} (2 * (2 ^ n - 1) + 1)
    have := key (T.map (Function.Embedding.subtype _)) (by
      intro x hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
      exact y.2)
    rw [Finset.card_map, hT] at this
    omega
  refine ⟨hfin, ?_⟩
  haveI := Fintype.ofFinite {x : L // P x}
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  have := key ((Finset.univ : Finset {x : L // P x}).map (Function.Embedding.subtype _)) (by
      intro x hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
      exact y.2)
  rwa [Finset.card_map] at this
