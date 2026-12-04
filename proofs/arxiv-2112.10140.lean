import OMAStatements.S_arxiv_2112_10140

-- Problem: On the Hodge--Tate crystals over O_K
-- Upstream: formal-conjectures statements/arxiv-2112.10140.lean:0 (declaration OMA.S_arxiv_2112_10140.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.Aux2112
open OMA.S_arxiv_2112_10140

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

def f (A : Module.End k V) (α : k) (b : ℕ → V) (v : V) : ℕ → V
  | 0 => v
  | n + 1 => step A α n (f A α b v n) + b n

lemma step_per (p : ℕ) [CharP k p] (A : Module.End k V) (α : k) (q i : ℕ) :
    step A α (p * q + i) = step A α i := by
  unfold step
  push_cast
  rw [CharP.cast_eq_zero k p]
  simp

lemma trans_iter (A : Module.End k V) (α : k) (g : ℕ → V)
    (hg : ∀ i, g (i + 1) = step A α i (g i)) (i : ℕ) :
    g i = transition A α i (g 0) := by
  induction i with
  | zero => simp [transition]
  | succ i ih => rw [hg, ih]; simp [transition]

lemma block (p : ℕ) [CharP k p] (hp : 0 < p) (A : Module.End k V) (α : k) (b : ℕ → V) (v : V)
    (N : ℕ) (hN : ∀ n ≥ N, b n = 0) (j : ℕ) :
    f A α b v (p * (N + j)) = (transition A α p ^ j) (f A α b v (p * N)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := trans_iter A α (fun i => f A α b v (p * (N + j) + i)) (by
      intro i
      show f A α b v (p * (N + j) + i + 1) = _
      have hb : b (p * (N + j) + i) = 0 := by
        apply hN
        have : N ≤ p * N := Nat.le_mul_of_pos_left N hp
        have : p * N ≤ p * (N + j) := Nat.mul_le_mul_left p (by omega)
        omega
      rw [f, hb, step_per, add_zero]) p
    simp only [add_zero] at h
    have e : p * (N + (j + 1)) = p * (N + j) + p := Nat.mul_succ p (N + j)
    rw [e, h, ih, pow_succ']
    rfl

lemma zero_after (A : Module.End k V) (α : k) (b : ℕ → V) (v : V)
    (N : ℕ) (hN : ∀ n ≥ N, b n = 0) (n0 : ℕ) (h0 : N ≤ n0) (hz : f A α b v n0 = 0) (d : ℕ) :
    f A α b v (n0 + d) = 0 := by
  induction d with
  | zero => simpa using hz
  | succ d ih =>
    rw [← add_assoc, f, ih, hN _ (by omega)]
    simp

end OMA.Aux2112

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_10140.main := by
  intro k V _ _ _ p _ hp A α hT b hb v
  obtain ⟨N, hN⟩ := hb
  obtain ⟨m, hm⟩ := hT
  refine ⟨OMA.Aux2112.f A α b v, ⟨?_, rfl, fun n => rfl⟩, ?_⟩
  · refine ⟨p * (N + m), fun n hn => ?_⟩
    have hz : OMA.Aux2112.f A α b v (p * (N + m)) = 0 := by
      rw [OMA.Aux2112.block p hp A α b v N hN m, hm]
      simp
    have h1 : N ≤ p * N := Nat.le_mul_of_pos_left N hp
    have h2 : p * N ≤ p * (N + m) := Nat.mul_le_mul_left p (by omega)
    have := OMA.Aux2112.zero_after A α b v N hN (p * (N + m)) (by omega) hz (n - p * (N + m))
    rwa [Nat.add_sub_cancel' hn] at this
  · rintro a ⟨_, ha0, har⟩
    funext n
    induction n with
    | zero => exact ha0
    | succ n ih => rw [har, ih]; rfl
