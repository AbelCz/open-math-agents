import OMAStatements.S_mo_92470
import Mathlib

open OMA.S_mo_92470 Finset

lemma son18_split {m n : ℕ} (A : Fin m → Fin n → ℕ) (x : Fin n → Bool) (i : Fin m) :
    selectedSum A x i =
      selectedSum (fun i j => A i (halfSplit n (Sum.inl j))) (fun j => x (halfSplit n (Sum.inl j))) i +
      selectedSum (fun i j => A i (halfSplit n (Sum.inr j))) (fun j => x (halfSplit n (Sum.inr j))) i := by
  unfold selectedSum
  rw [← Equiv.sum_comp (halfSplit n) (fun j => if x j then (A i j : ℤ) else 0), Fintype.sum_sum_type]

lemma son18_card {m n : ℕ} (A : Fin m → Fin n → ℕ) : (sums A).card ≤ 2 ^ n := by
  classical
  unfold sums
  calc _ ≤ (Finset.univ : Finset (Fin n → Bool)).card := Finset.card_image_le
    _ = 2 ^ n := by simp

theorem OMA.solution : type_of% @OMA.S_mo_92470.main := by
  classical
  intro m n B A b _ _ L R target
  refine ⟨son18_card L |>.trans_eq (by simp), son18_card R |>.trans_eq (by simp), ?_⟩
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨selectedSum L (fun j => x (halfSplit n (Sum.inl j))), ?_, ?_⟩
    · unfold sums; simp only [Finset.mem_image, Finset.mem_univ, true_and]; exact ⟨_, rfl⟩
    · unfold sums; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun j => x (halfSplit n (Sum.inr j)), ?_⟩
      funext i
      have := son18_split A x i
      have h2 := congrFun hx i
      simp only [Pi.sub_apply]
      show selectedSum R _ i = target i - selectedSum L _ i
      rw [this] at h2
      simp only [target] at h2 ⊢
      linarith
  · rintro ⟨y, hy, hy2⟩
    unfold sums at hy hy2
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hy hy2
    obtain ⟨xl, rfl⟩ := hy
    obtain ⟨xr, hxr⟩ := hy2
    refine ⟨fun j => Sum.elim xl xr ((halfSplit n).symm j), ?_⟩
    funext i
    rw [son18_split A]
    simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
    have := congrFun hxr i
    simp only [Pi.sub_apply] at this
    show _ = target i
    linarith
