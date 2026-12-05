import OMAStatements.S_mo_248049
import Mathlib

open OMA.S_mo_248049

theorem OMA.solution : type_of% @OMA.S_mo_248049.main := by
  intro m a b _ha _hb h₀
  have baux : ∀ x y w : Bool, (binary w ≤ binary x ∧ binary w ≤ binary y ∧
      binary x + binary y - 1 ≤ binary w) ↔ w = (x && y) := by
    intro x y w
    cases x <;> cases y <;> cases w <;> simp [binary] <;> norm_num
  have hfeas : ∀ z w, feasible (m := m) z w ↔ ∀ i j, w i j = (z i && z j) := by
    intro z w
    exact forall_congr' fun i => forall_congr' fun j => baux _ _ _
  have hlin : ∀ (c : Fin m → Fin m → ℝ) z w, feasible (m := m) z w → linear c w = quadratic c z := by
    intro c z w hf
    have := (hfeas z w).1 hf
    unfold linear quadratic
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [this i j, mul_assoc]
    congr 2
    cases z i <;> cases z j <;> simp [binary]
  have hfz : ∀ z : Fin m → Bool, feasible (m := m) z (fun i j => z i && z j) :=
    fun z => (hfeas _ _).2 fun i j => rfl
  classical
  set S : Finset (Fin m → Bool) :=
    Finset.univ.filter (fun z => 0 < quadratic a z ∧ 0 < quadratic b z) with hS
  have hSne : S.Nonempty := by
    obtain ⟨z, hz⟩ := h₀
    exact ⟨z, by simp [hS, hz]⟩
  obtain ⟨zOpt, hzS, hzmax⟩ := Finset.exists_max_image S (fun z => quadratic a z / quadratic b z) hSne
  have hzpos : 0 < quadratic a zOpt ∧ 0 < quadratic b zOpt := by simpa [hS] using hzS
  have hex : ∀ Q : ℝ → ℝ → Prop,
      (∃ z w, feasible (m := m) z w ∧ 0 < linear a w ∧ 0 < linear b w ∧ Q (linear a w) (linear b w)) ↔
      ∃ z ∈ S, Q (quadratic a z) (quadratic b z) := by
    intro Q
    constructor
    · rintro ⟨z, w, hf, ha, hb, hQ⟩
      rw [hlin a z w hf] at ha hQ
      rw [hlin b z w hf] at hb hQ
      exact ⟨z, by simp [hS, ha, hb], hQ⟩
    · rintro ⟨z, hzS, hQ⟩
      have hzp : 0 < quadratic a z ∧ 0 < quadratic b z := by simpa [hS] using hzS
      refine ⟨z, fun i j => z i && z j, hfz z, ?_, ?_, ?_⟩
      · rw [hlin a z _ (hfz z)]; exact hzp.1
      · rw [hlin b z _ (hfz z)]; exact hzp.2
      · rw [hlin a z _ (hfz z), hlin b z _ (hfz z)]; exact hQ
  have hall : ∀ Q : ℝ → ℝ → Prop,
      (∀ z w, feasible (m := m) z w → 0 < linear a w → 0 < linear b w → Q (linear a w) (linear b w)) ↔
      ∀ z ∈ S, Q (quadratic a z) (quadratic b z) := by
    intro Q
    constructor
    · intro h z hzS
      have hzp : 0 < quadratic a z ∧ 0 < quadratic b z := by simpa [hS] using hzS
      have := h z (fun i j => z i && z j) (hfz z)
        (by rw [hlin a z _ (hfz z)]; exact hzp.1) (by rw [hlin b z _ (hfz z)]; exact hzp.2)
      rwa [hlin a z _ (hfz z), hlin b z _ (hfz z)] at this
    · intro h z w hf ha hb
      rw [hlin a z w hf] at ha ⊢
      rw [hlin b z w hf] at hb ⊢
      exact h z (by simp [hS, ha, hb])
  refine ⟨hfeas, zOpt, hzpos, ?_⟩
  intro optimum t
  have hb0 := hzpos.2
  refine ⟨?_, ?_⟩
  · rw [hex (fun x y => 0 < x - t * y)]
    constructor
    · intro ht
      refine ⟨zOpt, hzS, ?_⟩
      have : t * quadratic b zOpt < quadratic a zOpt := by
        have := (lt_div_iff₀ hb0).1 ht
        exact this
      linarith
    · rintro ⟨z, hz, hlt⟩
      have hzp : 0 < quadratic a z ∧ 0 < quadratic b z := by simpa [hS] using hz
      have h1 : t < quadratic a z / quadratic b z := by
        rw [lt_div_iff₀ hzp.2]; linarith
      exact lt_of_lt_of_le h1 (hzmax z hz)
  · rw [hex (fun x y => x - t * y = 0), hall (fun x y => x - t * y ≤ 0)]
    constructor
    · intro ht
      subst ht
      refine ⟨⟨zOpt, hzS, ?_⟩, fun z hz => ?_⟩
      · show quadratic a zOpt - (quadratic a zOpt / quadratic b zOpt) * quadratic b zOpt = 0
        field_simp; ring
      · have hzp : 0 < quadratic a z ∧ 0 < quadratic b z := by simpa [hS] using hz
        have := hzmax z hz
        rw [div_le_div_iff₀ hzp.2 hb0] at this
        show quadratic a z - (quadratic a zOpt / quadratic b zOpt) * quadratic b z ≤ 0
        have e : (quadratic a zOpt / quadratic b zOpt) * quadratic b z =
            quadratic a zOpt * quadratic b z / quadratic b zOpt := by ring
        rw [e, sub_nonpos, le_div_iff₀ hb0]
        linarith
    · rintro ⟨⟨z, hz, heq⟩, hle⟩
      have hzp : 0 < quadratic a z ∧ 0 < quadratic b z := by simpa [hS] using hz
      have heq' : quadratic a z - t * quadratic b z = 0 := heq
      have h1 : t = quadratic a z / quadratic b z := by
        rw [eq_div_iff hzp.2.ne']; linarith
      have h2 := hzmax z hz
      have h3 : quadratic a zOpt - t * quadratic b zOpt ≤ 0 := hle zOpt hzS
      have h4 : quadratic a zOpt / quadratic b zOpt ≤ t := by
        rw [div_le_iff₀ hb0]; linarith
      exact le_antisymm (h1 ▸ h2) h4
