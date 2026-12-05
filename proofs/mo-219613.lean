import OMAStatements.S_mo_219613
import Mathlib

open OMA.S_mo_219613 in
theorem OMA.solution : type_of% @OMA.S_mo_219613.main := by
  intro G _ _ hcard H hH
  haveI : H.Normal := Subgroup.normal_of_index_eq_two hH
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal H inferInstance with h | h
  · subst h
    rw [Subgroup.index_bot] at hH
    exact hcard hH
  · subst h
    rw [Subgroup.index_top] at hH
    omega
