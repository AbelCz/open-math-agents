import OMAReductions.R_oeis_a006960_R1_H2_R1
-- Credit: @AbelCz

/-! The odd iterations from 81 through 119 of the reverse-and-add trajectory of 196. -/

open OMA.S_oeis_a006960

private instance (x : ℕ) : Decidable (IsPalindrome x) := by
  unfold IsPalindrome
  infer_instance

private def step81 : ℕ := 131467596250025596244378551114170566423

set_option maxRecDepth 8192 in
private lemma step81_spec : revAdd^[81] 196 = step81 := by
  decide +kernel

private def oddOrbit : ℕ → ℕ → List ℕ
  | 0, _ => []
  | len + 1, x => x :: oddOrbit len (revAdd (revAdd x))

private lemma oddOrbit_mem (len i x : ℕ) (hi : i < len) :
    revAdd^[2 * i] x ∈ oddOrbit len x := by
  induction i generalizing len x with
  | zero =>
    cases len with
    | zero => omega
    | succ len => simp [oddOrbit]
  | succ i ih =>
    cases len with
    | zero => omega
    | succ len =>
      change revAdd^[2 * (i + 1)] x ∈ x :: oddOrbit len (revAdd (revAdd x))
      apply List.mem_cons_of_mem
      rw [show 2 * (i + 1) = 2 * i + 2 by omega, Function.iterate_add_apply]
      exact ih len (revAdd (revAdd x)) (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private lemma checkedOrbit :
    (oddOrbit 20 step81).all (fun x => decide (¬ IsPalindrome x)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a006960_R1_H2_R1.H1 := by
  intro k hlo hhi hodd
  have hi : (k - 81) / 2 < 20 := by omega
  have hk : k = 2 * ((k - 81) / 2) + 81 := by omega
  rw [hk, Function.iterate_add_apply, step81_spec]
  exact of_decide_eq_true
    ((List.all_eq_true.mp checkedOrbit) _ (oddOrbit_mem 20 ((k - 81) / 2) step81 hi))
