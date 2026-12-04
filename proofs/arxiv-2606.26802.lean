import OMAStatements.S_arxiv_2606_26802
import Mathlib

-- Credit: @AbelCz

open OMA.S_arxiv_2606_26802 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2606_26802.main := by
  intro r d u hs hnd
  classical
  have hfo : ∀ a, ∃ i, u i = a ∧ ∀ j, u j = a → i ≤ j := fun a => by
    obtain ⟨i, hi⟩ := hs a
    obtain ⟨x, hx, hmin⟩ := (Finset.univ.filter fun j => u j = a).exists_min_image id
      ⟨i, by simp [hi]⟩
    exact ⟨x, by simpa using hx, fun j hj => hmin j (by simpa using hj)⟩
  choose fo hfo1 hfo2 using hfo
  have hinj : Function.Injective fo := fun a b h => by rw [← hfo1 a, ← hfo1 b, h]
  set F : Finset (Fin (r + d)) := Finset.univ.image fo with hF
  have hcard : F.card = r := by
    rw [hF, Finset.card_image_of_injective _ hinj]; simp
  let e := F.orderEmbOfFin hcard
  have he : ∀ k, e k ∈ F := fun k => Finset.orderEmbOfFin_mem F hcard k
  have hex : ∀ k, ∃ a, fo a = e k := fun k => by
    obtain ⟨a, _, h⟩ := Finset.mem_image.1 (he k); exact ⟨a, h⟩
  choose τ hτ using hex
  have τinj : Function.Injective τ := fun k l h => e.injective (by rw [← hτ k, ← hτ l, h])
  let τe : Equiv.Perm (Fin r) := Equiv.ofBijective τ (Finite.injective_iff_bijective.1 τinj)
  have hτe : ∀ k, τe k = τ k := fun k => rfl
  refine ⟨τe.symm, ⟨⟨e, e.strictMono, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro k
    show τe.symm (u (e k)) = k
    rw [← hτ k, hfo1, τe.symm_apply_eq]; rfl
  · intro k i hi
    have : u i = τ k := by
      have : τe.symm (u i) = k := hi
      rw [τe.symm_apply_eq] at this
      exact this
    rw [← hτ k]; exact hfo2 _ _ this
  · intro i j hij
    exact (τe.symm.injective.ne_iff).2 (hnd i j hij)
  · rintro σ' ⟨⟨f, hf, hf1, hf2⟩, _⟩
    have hff : ∀ k, f k = fo (σ'.symm k) := by
      intro k
      have h1 : u (f k) = σ'.symm k := by
        have : σ' (u (f k)) = k := hf1 k
        rw [Equiv.eq_symm_apply]; exact this
      apply le_antisymm
      · apply hf2 k
        show σ' (u (fo (σ'.symm k))) = k
        rw [hfo1]; simp
      · exact hfo2 _ _ h1
    have hfs : ∀ k, f k ∈ F := fun k => by
      rw [hff k, hF]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hfe : f = ⇑e := Finset.orderEmbOfFin_unique hcard hfs hf
    have : σ'.symm = τe := Equiv.ext fun k => hinj (by
      rw [← hff k, hfe, ← hτ k]; rfl)
    calc σ' = σ'.symm.symm := (Equiv.symm_symm _).symm
      _ = τe.symm := by rw [this]
