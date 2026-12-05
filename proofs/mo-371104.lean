import OMAStatements.S_mo_371104
import Mathlib

open Filter Topology

private lemma relaxGreatest {Y : Type*} [TopologicalSpace Y] (f : Y → EReal) :
    IsGreatest {h : Y → EReal | LowerSemicontinuous h ∧ h ≤ f}
      (fun x => sSup {a : EReal | x ∉ closure {y | f y ≤ a}}) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x y hy
    obtain ⟨a, ha, hya⟩ := lt_sSup_iff.mp hy
    have hxa : x ∉ closure {y | f y ≤ a} := ha
    have hopen : IsOpen (closure {y | f y ≤ a})ᶜ := isClosed_closure.isOpen_compl
    filter_upwards [hopen.mem_nhds hxa] with x' hx'
    exact lt_of_lt_of_le hya (le_sSup hx')
  · intro x
    apply sSup_le
    intro a ha
    by_contra hlt
    push_neg at hlt
    exact ha (subset_closure (le_of_lt hlt))
  · rintro h ⟨hlsc, hle⟩ x
    by_contra hgt
    push_neg at hgt
    obtain ⟨y, hgy, hyh⟩ := exists_between hgt
    have hev := hlsc x y hyh
    have hnot : x ∉ closure {z | f z ≤ y} := by
      intro hx
      rw [mem_closure_iff_nhds] at hx
      obtain ⟨z, hz1, hz2⟩ := (hx _ hev)
      exact absurd (lt_of_lt_of_le hz1 (hle z)) (not_lt.mpr hz2)
    exact absurd (le_sSup hnot) (not_le.mpr hgy)

theorem OMA.solution : type_of% @OMA.S_mo_371104.main := by
  intro X _ _ _ F _ f g
  exact relaxGreatest f
