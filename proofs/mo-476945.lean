import OMAStatements.S_mo_476945

open Filter Topology

lemma son54_aux (X Y : Type) [MetricSpace X] [MetricSpace Y] (e : X ≃ Y)
    (h : ∀ (f : X → ℝ) (x : X), IsLocalMin f x ↔ IsLocalMin (f ∘ e.symm) (e x)) :
    Continuous e.symm := by
  classical
  rw [continuous_def]
  intro U hU
  rw [isOpen_iff_mem_nhds]
  intro y hy
  have hx : e.symm y ∈ U := hy
  have h1 : IsLocalMin (fun z : X => if z ∈ U then (1:ℝ) else 0) (e.symm y) := by
    have : ∀ᶠ z in 𝓝 (e.symm y), z ∈ U := hU.mem_nhds hx
    filter_upwards [this] with z hz
    simp [hz, hx]
  have h2 := (h _ _).mp h1
  have h3 : ∀ᶠ z in 𝓝 (e (e.symm y)), (fun z : X => if z ∈ U then (1:ℝ) else 0) (e.symm (e (e.symm y)))
      ≤ ((fun z : X => if z ∈ U then (1:ℝ) else 0) ∘ e.symm) z := h2
  simp only [Equiv.apply_symm_apply, Function.comp] at h3
  filter_upwards [h3] with z hz
  by_contra hzU
  have : (if e.symm z ∈ U then (1:ℝ) else 0) = 0 := if_neg hzU
  rw [if_pos hx, this] at hz
  norm_num at hz

theorem OMA.solution : type_of% @OMA.S_mo_476945.main := by
  intro X Y _ _ e
  constructor
  · intro h
    refine ⟨?_, son54_aux X Y e h⟩
    have h' : ∀ (f : Y → ℝ) (y : Y), IsLocalMin f y ↔ IsLocalMin (f ∘ e.symm.symm) (e.symm y) := by
      intro f y
      have := h (f ∘ e) (e.symm y)
      simpa [Function.comp_def] using this.symm
    exact son54_aux Y X e.symm h'
  · rintro ⟨hc, hc'⟩ f x
    constructor
    · intro hm
      have hm2 : ∀ᶠ z in 𝓝 (e.symm (e x)), f (e.symm (e x)) ≤ f z := by
        rw [Equiv.symm_apply_apply]; exact hm
      have := (hc'.tendsto (e x)).eventually hm2
      exact this.mono fun y hy => by simpa using hy
    · intro hm
      have hm' : ∀ᶠ y in 𝓝 (e x), (f ∘ e.symm) (e x) ≤ (f ∘ e.symm) y := hm
      have := (hc.tendsto x).eventually hm'
      exact this.mono fun y hy => by simpa using hy
