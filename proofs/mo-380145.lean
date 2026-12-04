import OMAStatements.S_mo_380145
import Mathlib

open OMA.S_mo_380145 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_380145.main) := by
  rintro ⟨L, -, hN, hInv, hM⟩
  obtain ⟨σ, hσ, M, hacc⟩ := hM Letter.one
  set U : ℕ → ℕ → List Letter := fun i j =>
    Letter.one :: (List.replicate i Letter.aInv ++ (List.replicate j Letter.bInv ++ [Letter.one]))
    with hU
  set V : ℕ → ℕ → List Letter := fun i j =>
    Letter.one :: (List.replicate i Letter.bInv ++ (List.replicate j Letter.aInv ++ [Letter.one]))
    with hV
  have hrep : ∀ (x y : Letter) (n : ℕ) (u v : List Letter),
      convolution (List.replicate n x ++ u) (List.replicate n y ++ v)
        = List.replicate n (some x, some y) ++ convolution u v := by
    intro x y n u v
    induction n with
    | zero => simp
    | succ k ih =>
      simp only [List.replicate_succ, List.cons_append]
      unfold convolution at ih ⊢
      simp only [List.zipWithAll]
      rw [ih]
  have hconv : ∀ i j, convolution (U i j) (V i j) =
      ((some Letter.one, some Letter.one) :: List.replicate i (some Letter.aInv, some Letter.bInv))
        ++ (List.replicate j (some Letter.bInv, some Letter.aInv)
          ++ [(some Letter.one, some Letter.one)]) := by
    intro i j
    have h1 : convolution (U i j) (V i j) = (some Letter.one, some Letter.one) ::
        convolution (List.replicate i Letter.aInv ++ (List.replicate j Letter.bInv ++ [Letter.one]))
          (List.replicate i Letter.bInv ++ (List.replicate j Letter.aInv ++ [Letter.one])) := by
      simp only [hU, hV, convolution, List.zipWithAll]
    rw [h1, hrep, hrep]
    simp [convolution, List.zipWithAll]
  have hvalU : ∀ i j, wordValue (U i j) = (-(i : ℤ), -(j : ℤ)) := by
    intro i j
    simp [hU, wordValue, Letter.value, List.sum_replicate]
  have hvalV : ∀ i j, wordValue (V i j) = (-(j : ℤ), -(i : ℤ)) := by
    intro i j
    simp [hV, wordValue, Letter.value, List.sum_replicate]
  have hUL : ∀ m : ℕ, U (m + 1) (m + 1) ∈ L := by
    intro m
    have h := hN (-((m : ℤ) + 1)) (-((m : ℤ) + 1))
    have hneg : ¬ (0 : ℤ) ≤ -((m : ℤ) + 1) := by omega
    have hab : (-((m : ℤ) + 1)).natAbs = m + 1 := by omega
    simp only [normalForm, power, if_neg hneg, hab] at h
    simpa [hU] using h
  have hVL : ∀ m : ℕ, V (m + 1) (m + 1) ∈ L := by
    intro m
    have h := hInv _ (hN ((m : ℤ) + 1) ((m : ℤ) + 1))
    have hpos : (0 : ℤ) ≤ (m : ℤ) + 1 := by omega
    have hab : ((m : ℤ) + 1).natAbs = m + 1 := by omega
    simpa [inverseWord, normalForm, power, hpos, hab, hV, Letter.inv] using h
  set s : ℕ → σ := fun m => M.evalFrom M.start
    ((some Letter.one, some Letter.one) :: List.replicate (m + 1) (some Letter.aInv, some Letter.bInv))
    with hs
  obtain ⟨m, m', hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite s
  have hmacc : convolution (U (m + 1) (m + 1)) (V (m + 1) (m + 1)) ∈ M.accepts := by
    rw [hacc]
    refine ⟨hUL m, hVL m, ?_⟩
    rw [hvalU, hvalV]
    simp [Letter.value]
  have hmix : convolution (U (m' + 1) (m + 1)) (V (m' + 1) (m + 1)) ∈ M.accepts := by
    rw [DFA.mem_accepts, DFA.eval, hconv, DFA.evalFrom_of_append] at hmacc ⊢
    have e : M.evalFrom M.start ((some Letter.one, some Letter.one) ::
        List.replicate (m' + 1) (some Letter.aInv, some Letter.bInv)) = s m' := rfl
    have e' : M.evalFrom M.start ((some Letter.one, some Letter.one) ::
        List.replicate (m + 1) (some Letter.aInv, some Letter.bInv)) = s m := rfl
    rw [e, ← heq]
    rw [e'] at hmacc
    exact hmacc
  rw [hacc] at hmix
  obtain ⟨-, -, hv⟩ := hmix
  rw [hvalU, hvalV] at hv
  simp [Letter.value, Prod.ext_iff] at hv
  omega
