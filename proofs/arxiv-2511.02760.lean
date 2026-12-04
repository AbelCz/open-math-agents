import OMAStatements.S_arxiv_2511_02760
import Mathlib

-- Credit: @AbelCz

open OMA.S_arxiv_2511_02760

section aux
variable {V E : Type*}

lemma within_mono {n : Option ℕ} {i j : ℕ} (h : Within n j) (hij : i ≤ j) : Within n i :=
  fun m hm => hij.trans (h m hm)

lemma within_shift {n : Option ℕ} {k : ℕ} (hk : Within n k) (i : ℕ) :
    Within (n.map (fun m => m - k)) i ↔ Within n (k + i) := by
  cases n with
  | none => simp [Within]
  | some m =>
    have : k ≤ m := hk m rfl
    simp only [Within, Option.map_some, Option.some.injEq, forall_eq']
    omega

lemma path_mono (r s : E → V) (H : Set V) (h1 : ∀ a, r a ∈ H → s a ∈ H) {n : Option ℕ}
    {v : ℕ → V} {e : ℕ → Option E}
    (hp : ∀ i, Within n (i + 1) → ∃ a, e i = some a ∧ r a = v i ∧ s a = v (i + 1))
    {i j : ℕ} (hij : i ≤ j) (hj : Within n j) (hi : v i ∈ H) : v j ∈ H := by
  induction j, hij using Nat.le_induction with
  | base => exact hi
  | succ j hij ih =>
    have ih' := ih (within_mono hj (Nat.le_succ _))
    obtain ⟨a, _, hra, hsa⟩ := hp j hj
    rw [← hsa]
    exact h1 a (by rw [hra]; exact ih')

end aux

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_02760.main := by
  intro V E r s H h1 h2
  constructor
  · intro hU
    constructor
    · intro n v e hp hinj hend
      have hno : ∀ m, n = some m → ∀ a, r a ≠ v m := by
        intro m hm a ha
        have hmH := hp.1 m (fun m' hm' => by rw [hm] at hm'; cases hm'; exact le_rfl)
        exact hend m hm a ha (h1 a (ha ▸ hmH))
      obtain ⟨m', w, f, hw, hi, hj, hk⟩ := hU n v e ⟨fun _ _ => trivial, hp.2⟩ hinj
        (fun m hm a ha _ => hno m hm a ha)
      obtain ⟨i0, hi0, hwi0⟩ := hi
      have hw0 : w 0 ∈ H := by rw [hwi0]; exact hp.1 i0 hi0
      refine ⟨m', w, f, ⟨fun i hi => ?_, hw.2⟩, ⟨i0, hi0, hwi0⟩, hj, hk⟩
      exact path_mono r s H h1 hw.2 (Nat.zero_le i) hi hw0
    · intro n v e hp hinj hend
      have hno : ∀ m, n = some m → ∀ a, r a ≠ v m := by
        intro m hm a ha
        have hmC := hp.1 m (fun m' hm' => by rw [hm] at hm'; cases hm'; exact le_rfl)
        apply hmC
        apply h2 (v m) ⟨a, ha⟩
        intro b hb
        have := hend m hm b hb
        by_contra hcon
        exact this hcon
      obtain ⟨m', w, f, hw, ⟨i0, hi0, hwi0⟩, ⟨j0, hj0, hwj0⟩, hk⟩ :=
        hU n v e ⟨fun _ _ => trivial, hp.2⟩ hinj (fun m hm a ha _ => hno m hm a ha)
      refine ⟨m', w, f, ⟨fun i hi hH => ?_, hw.2⟩, ⟨i0, hi0, hwi0⟩, ⟨j0, hj0, hwj0⟩, hk⟩
      have hm'' : Within (some m') m' := fun m hm => by cases hm; exact le_rfl
      have := path_mono r s H h1 hw.2 (hi m' rfl) hm'' hH
      rw [hwj0] at this
      exact hp.1 j0 hj0 this
  · rintro ⟨hH, hC⟩ n v e hp hinj hend
    have hno : ∀ m, n = some m → ∀ a, r a ≠ v m :=
      fun m hm a ha => hend m hm a ha (Set.mem_univ _)
    by_cases hex : ∃ i, Within n i ∧ v i ∈ H
    · classical
      obtain ⟨hk, hkH⟩ := Nat.find_spec hex
      set k := Nat.find hex with hkdef
      have hmin : ∀ l, l < k → ¬ v l ∈ H := fun l hl hvl =>
        Nat.find_min hex hl ⟨within_mono hk hl.le, hvl⟩
      have hp2 : ∀ i, Within n (i + 1) → ∃ a, e i = some a ∧ r a = v i ∧ s a = v (i + 1) := hp.2
      obtain ⟨m', w, f, hw, ⟨i, hi, hwi⟩, ⟨j, hj, hwj⟩, ⟨q, hq, hfq⟩⟩ :=
        hH (n.map (fun m => m - k)) (fun i => v (k + i)) (fun i => e (k + i))
          ⟨fun i hi => path_mono r s H h1 hp2 (Nat.le_add_right k i)
              ((within_shift hk i).1 hi) hkH,
           fun i hi => hp2 (k + i) ((within_shift hk (i + 1)).1 hi)⟩
          (by
            intro x hx y hy hxy
            have := hinj ((within_shift hk x).1 hx) ((within_shift hk y).1 hy) hxy
            omega)
          (by
            intro m' hm' a ha
            exfalso
            cases n with
            | none => simp at hm'
            | some m =>
              have hkm : k ≤ m := hk m rfl
              simp only [Option.map_some, Option.some.injEq] at hm'
              subst hm'
              have : k + (m - k) = m := by omega
              simp only [this] at ha
              exact hno m rfl a ha)
      refine ⟨m', w, f, ⟨fun _ _ => trivial, hw.2⟩,
        ⟨k + i, (within_shift hk i).1 hi, hwi⟩, ⟨k + j, (within_shift hk j).1 hj, hwj⟩, q, hq, ?_⟩
      intro l hl
      by_cases hkl : k ≤ l
      · obtain ⟨l', rfl⟩ := Nat.exists_eq_add_of_le hkl
        exact hfq l' ((within_shift hk (l' + 1)).2 (by simpa [add_assoc] using hl))
      · push_neg at hkl
        obtain ⟨b, hb, hrb, _⟩ := hp2 l hl
        have hqm : Within (some m') (q + 1) := fun m hm => by cases hm; exact hq
        obtain ⟨a, ha, hra, _⟩ := hw.2 q hqm
        have hwq : w q ∈ H := hw.1 q (fun m hm => by cases hm; exact hq.le)
        intro hfe
        rw [ha, hb] at hfe
        cases hfe
        apply hmin l hkl
        rw [← hrb, hra]
        exact hwq
    · push_neg at hex
      obtain ⟨m', w, f, hw, hi, hj, hk⟩ :=
        hC n v e ⟨fun i hi hv => hex i hi hv, hp.2⟩ hinj
          (fun m hm a ha _ => hno m hm a ha)
      exact ⟨m', w, f, ⟨fun _ _ => trivial, hw.2⟩, hi, hj, hk⟩
