import OMAStatements.S_mo_460203
import Mathlib

open OMA.S_mo_460203 in
theorem OMA.solution : type_of% @OMA.S_mo_460203.main := by
  constructor
  · rintro η ⟨ha, hb, hc⟩
    let gl : (Fin 0 → Fin 0) → Fin 1 ⊕ Fin 1 := fun _ => Sum.inl 0
    let gr : (Fin 0 → Fin 0) → Fin 1 ⊕ Fin 1 := fun _ => Sum.inr 0
    have e1 := ha 0 1 1 1 (Fin.elim0 : Fin 0 → Fin 1) gl
    have e2 := ha 0 1 1 1 (Fin.elim0 : Fin 0 → Fin 1) gr
    have hfun : (fun h : Fin 1 → Fin 0 => gl (h ∘ (Fin.elim0 : Fin 0 → Fin 1))) =
        (fun h => gr (h ∘ (Fin.elim0 : Fin 0 → Fin 1))) := by
      funext h
      exact (h 0).elim0
    rw [hfun] at e1
    have hsame : (η 0 1 1 gl).isLeft = (η 0 1 1 gr).isLeft := by
      have := congrArg Sum.isLeft (e1.symm.trans e2)
      simpa [Sum.isLeft_map] using this
    -- left
    have hl : (η 0 1 1 gl).isLeft = true := by
      let g : (Fin 0 → Fin 0) → Fin 1 ⊕ Fin 0 := fun _ => Sum.inl 0
      have := hc 0 1 0 1 (Fin.elim0 : Fin 0 → Fin 1) g
      have hg : (fun h => Sum.map id (Fin.elim0 : Fin 0 → Fin 1) (g h)) = gl := by
        funext h; rfl
      rw [hg] at this
      have h0 : (η 0 1 0 g).isLeft = true := by
        rcases h : η 0 1 0 g with k | k
        · rfl
        · exact (k id).elim0
      have := congrArg Sum.isLeft this
      simpa [Sum.isLeft_map, h0] using this
    have hr : (η 0 1 1 gr).isLeft = false := by
      let g : (Fin 0 → Fin 0) → Fin 0 ⊕ Fin 1 := fun _ => Sum.inr 0
      have := hb 0 0 1 1 (Fin.elim0 : Fin 0 → Fin 1) g
      have hg : (fun h => Sum.map (Fin.elim0 : Fin 0 → Fin 1) id (g h)) = gr := by
        funext h; rfl
      rw [hg] at this
      have h0 : (η 0 0 1 g).isLeft = false := by
        rcases h : η 0 0 1 g with k | k
        · exact (k id).elim0
        · rfl
      have := congrArg Sum.isLeft this
      simpa [Sum.isLeft_map, h0] using this
    rw [hl, hr] at hsame
    exact Bool.noConfusion hsame
  · rintro η ⟨ha, hb, hc⟩
    have step1 : ∀ G : (Fin 1 → Fin 0) → Fin 1 ⊕ Fin 1, (η 1 0 1 G).isLeft = false := by
      intro G
      let g0 : (Fin 0 → Fin 0) → Fin 0 ⊕ Fin 1 := fun _ => Sum.inr 0
      have e := ha 0 1 0 1 (Fin.elim0 : Fin 0 → Fin 1) g0
      have h0 : (η 0 0 1 g0).isLeft = false := by
        rcases h : η 0 0 1 g0 with k | k
        · exact (k id).elim0
        · rfl
      have hG : G = (fun h => Sum.map (Fin.elim0 : Fin 0 → Fin 1) id
          (g0 (h ∘ (Fin.elim0 : Fin 0 → Fin 1)))) := by
        funext h
        exact (h 0).elim0
      rw [hG]
      have := congrArg Sum.isLeft e
      simpa [Sum.isLeft_map, h0] using this
    have step2 : ∀ g : (Fin 1 → Fin 1) → Fin 1 ⊕ Fin 1, (η 1 1 1 g).isLeft = false := by
      intro g
      have e := hb 1 0 1 1 (Fin.elim0 : Fin 0 → Fin 1) g
      have := congrArg Sum.isLeft e
      rw [step1] at this
      simpa [Sum.isLeft_map] using this.symm
    let g0 : (Fin 1 → Fin 1) → Fin 1 ⊕ Fin 0 := fun _ => Sum.inl 0
    have e := hc 1 1 0 1 (Fin.elim0 : Fin 0 → Fin 1) g0
    have h0 : (η 1 1 0 g0).isLeft = true := by
      rcases h : η 1 1 0 g0 with k | k
      · rfl
      · exact (k id).elim0
    have := congrArg Sum.isLeft e
    rw [step2] at this
    simp [Sum.isLeft_map, h0] at this
