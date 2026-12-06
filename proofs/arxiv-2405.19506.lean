import OMAStatements.S_arxiv_2405_19506
import Mathlib

namespace Son68

open MulAction

lemma sylow_trans {Γ W : Type*} [Group Γ] [Finite Γ] [MulAction Γ W] [Finite W] [Nonempty W]
    (p : ℕ) [hp : Fact p.Prime] (n : ℕ) (hW : Nat.card W = p ^ n)
    (hT : IsPretransitive Γ W) (P : Sylow p Γ) : IsPretransitive (P : Subgroup Γ) W := by
  obtain ⟨w⟩ := ‹Nonempty W›
  set S := stabilizer Γ w with hS
  have h1 : S.index = p ^ n := by rw [hS, index_stabilizer_of_transitive, hW]
  have h2 : Nat.card S * p ^ n = Nat.card Γ := by rw [← h1]; exact Subgroup.card_mul_index S
  have hS0 : Nat.card S ≠ 0 := Nat.card_pos.ne'
  have hv : (Nat.card Γ).factorization p = (Nat.card S).factorization p + n := by
    rw [← h2, Nat.factorization_mul hS0 (pow_ne_zero _ hp.out.ne_zero)]
    simp [hp.out.factorization_self]
  have hP := Sylow.card_eq_multiplicity P
  set Q := stabilizer (P : Subgroup Γ) w with hQ
  have hQP : Q.index = (orbit (P : Subgroup Γ) w).ncard := index_stabilizer _ _
  have h3 : Nat.card Q * Q.index = Nat.card P := Subgroup.card_mul_index Q
  obtain ⟨k, hk⟩ : ∃ k, Nat.card Q = p ^ k := by
    have : IsPGroup p Q := (P.isPGroup').to_subgroup Q
    exact IsPGroup.iff_card.mp this
  have hle : Q.map (P : Subgroup Γ).subtype ≤ S := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  have hdvd : Nat.card (Q.map (P : Subgroup Γ).subtype) ∣ Nat.card S := Subgroup.card_dvd_of_le hle
  rw [Subgroup.card_map_of_injective (Subtype.val_injective), hk] at hdvd
  have hkv : k ≤ (Nat.card S).factorization p := by
    rwa [← hp.out.pow_dvd_iff_le_factorization hS0]
  rw [hk, hP, hv, hQP] at h3
  have h4 : (orbit (P : Subgroup Γ) w).ncard = p ^ ((Nat.card S).factorization p + n - k) := by
    have : p ^ k * (orbit (P : Subgroup Γ) w).ncard = p ^ k * p ^ ((Nat.card S).factorization p + n - k) := by
      rw [h3, ← pow_add]; congr 1; omega
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos _) this
  have h5 : p ^ n ≤ (orbit (P : Subgroup Γ) w).ncard := by
    rw [h4]; exact Nat.pow_le_pow_right hp.out.pos (by omega)
  rw [isPretransitive_iff_orbit_eq_univ w]
  apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
  · rw [Set.ncard_univ, hW]; exact h5

end Son68

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_19506.main := by
  intro p _ W _ _ G
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨H, hH, hT⟩
    obtain ⟨w⟩ := ‹Nonempty W›
    refine ⟨?_, ⟨fun x y => ?_⟩⟩
    · obtain ⟨n, hn⟩ := hH.card_orbit w
      rw [MulAction.orbit_eq_univ] at hn
      exact ⟨n, by simpa using hn⟩
    · obtain ⟨h, hh⟩ := hT.exists_smul_eq x y
      exact ⟨h.1, hh⟩
  · rintro ⟨⟨n, hn⟩, hT⟩
    obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
    exact ⟨(P : Subgroup G), P.isPGroup', Son68.sylow_trans p n hn hT P⟩
  · rintro ⟨n, hn⟩ hT P
    exact Son68.sylow_trans p n hn hT P
