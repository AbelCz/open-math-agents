import OMAStatements.S_arxiv_2410_16217
import Mathlib

namespace OMA.S_arxiv_2410_16217

private lemma foldr_eig {n : ℕ} (x : Module.End ℂ (Space n)) (eig : Fin n → ℂ)
    (w : Space n) (c : ℂ) (hw : x w = c • w) (L : List (Fin n)) :
    (L.foldr (fun i M => (x - eig i • LinearMap.id).comp M) LinearMap.id) w =
      (L.map (fun i => c - eig i)).prod • w := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.foldr_cons, LinearMap.comp_apply, List.map_cons, List.prod_cons]
    rw [ih, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hw,
      ← sub_smul, smul_smul, mul_comm]

end OMA.S_arxiv_2410_16217

open OMA.S_arxiv_2410_16217 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2410_16217.main := by
  intro n x eig v hinj hx S T
  have hA : ∀ s j, flagEndomorphism x eig s (v j) =
      ((((List.finRange n).filter (fun i => i < s)).map (fun i => eig j - eig i)).prod) • v j :=
    fun s j => foldr_eig x eig (v j) (eig j) (hx j) _
  have hC : ∀ s, (((List.finRange n).filter (fun i => i < s)).map
      (fun i => eig s - eig i)).prod ≠ 0 := by
    intro s
    apply List.prod_ne_zero
    intro h0
    rw [List.mem_map] at h0
    obtain ⟨i, hi, hi0⟩ := h0
    rw [List.mem_filter] at hi
    have his : i < s := by simpa using hi.2
    have : eig s = eig i := sub_eq_zero.mp hi0
    exact (ne_of_lt his) (hinj this).symm
  have hB : ∀ s, ∀ z ∈ eigenflag v s, ∃ a : ℂ, flagEndomorphism x eig s z = a • v s := by
    intro s z hz
    unfold eigenflag at hz
    induction hz using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨j, hj, rfl⟩ := hw
      have hjs : j ≤ s := hj
      rcases lt_or_eq_of_le hjs with hlt | heq
      · refine ⟨0, ?_⟩
        rw [hA, zero_smul]
        have : (((List.finRange n).filter (fun i => i < s)).map (fun i => eig j - eig i)).prod = 0 := by
          apply List.prod_eq_zero
          rw [List.mem_map]
          refine ⟨j, ?_, sub_self _⟩
          rw [List.mem_filter]
          exact ⟨List.mem_finRange j, by simpa using hlt⟩
        rw [this, zero_smul]
      · subst heq
        exact ⟨_, hA j j⟩
    | zero => exact ⟨0, by simp⟩
    | add w1 w2 _ _ h1 h2 =>
      obtain ⟨a1, h1⟩ := h1
      obtain ⟨a2, h2⟩ := h2
      exact ⟨a1 + a2, by rw [map_add, h1, h2, add_smul]⟩
    | smul c w _ h =>
      obtain ⟨a, h⟩ := h
      exact ⟨c * a, by rw [map_smul, h, smul_smul]⟩
  constructor
  · intro h s hs t ht
    have hmem : v s ∈ eigenflag v s := Submodule.subset_span ⟨s, le_refl s, rfl⟩
    have := h s hs t ht (v s) hmem
    rw [hA] at this
    simp only [Pi.smul_apply, smul_eq_mul] at this
    exact (mul_eq_zero.mp this).resolve_left (hC s)
  · intro h s hs t ht z hz
    obtain ⟨a, ha⟩ := hB s z hz
    rw [ha]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [h s hs t ht, mul_zero]
