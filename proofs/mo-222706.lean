import OMAStatements.S_mo_222706
import Mathlib

open OMA.S_mo_222706

universe u

lemma son18_summ_iff (R : Type u) [Ring R] :
    (∃ (p : R →ₗ[R] R × R) (s : R × R →ₗ[R] R), p.comp s = LinearMap.id) ↔
      ∃ a b c d : R, c * a = 1 ∧ c * b = 0 ∧ d * a = 0 ∧ d * b = 1 := by
  constructor
  · rintro ⟨p, s, h⟩
    have hp : ∀ r : R, p r = (r * (p 1).1, r * (p 1).2) := by
      intro r
      have : p r = r • p 1 := by
        rw [← map_smul]; simp
      rw [this]; rfl
    have hs : ∀ x y : R, s (x, y) = x * s (1, 0) + y * s (0, 1) := by
      intro x y
      have : ((x, y) : R × R) = x • ((1, 0) : R × R) + y • ((0, 1) : R × R) := by
        ext <;> simp
      rw [this, map_add, map_smul, map_smul]; rfl
    have h1 : p (s (1, 0)) = (1, 0) := by
      have := congrArg (fun f => f (1, 0)) h; simpa using this
    have h2 : p (s (0, 1)) = (0, 1) := by
      have := congrArg (fun f => f (0, 1)) h; simpa using this
    rw [hp] at h1 h2
    refine ⟨(p 1).1, (p 1).2, s (1, 0), s (0, 1), ?_, ?_, ?_, ?_⟩
    · exact congrArg Prod.fst h1
    · exact congrArg Prod.snd h1
    · exact congrArg Prod.fst h2
    · exact congrArg Prod.snd h2
  · rintro ⟨a, b, c, d, h1, h2, h3, h4⟩
    refine ⟨LinearMap.prod (LinearMap.toSpanSingleton R R a) (LinearMap.toSpanSingleton R R b),
      LinearMap.coprod (LinearMap.toSpanSingleton R R c) (LinearMap.toSpanSingleton R R d), ?_⟩
    refine LinearMap.ext fun xy => ?_
    obtain ⟨x, y⟩ := xy
    refine Prod.ext ?_ ?_
    · simp only [LinearMap.comp_apply, LinearMap.prod_apply, LinearMap.coprod_apply,
        LinearMap.toSpanSingleton_apply, LinearMap.id_apply, smul_eq_mul, Function.prod_apply]
      calc (x * c + y * d) * a = x * (c * a) + y * (d * a) := by noncomm_ring
        _ = x := by rw [h1, h3]; simp
    · simp only [LinearMap.comp_apply, LinearMap.prod_apply, LinearMap.coprod_apply,
        LinearMap.toSpanSingleton_apply, LinearMap.id_apply, smul_eq_mul, Function.prod_apply]
      calc (x * c + y * d) * b = x * (c * b) + y * (d * b) := by noncomm_ring
        _ = y := by rw [h2, h4]; simp

lemma son18_pair {R : Type u} [Ring R] (hs : ∃ (p : R →ₗ[R] R × R) (s : R × R →ₗ[R] R),
    p.comp s = LinearMap.id) (M : Type u) [AddCommGroup M] [Module R M] (a m : M) :
    ∃ t : M, Submodule.span R {t} = Submodule.span R {a} ⊔ Submodule.span R {m} := by
  obtain ⟨p, s, h⟩ := hs
  have hp : ∀ y, ∃ r, p r = y := fun y => ⟨s y, by simpa using congrArg (fun f => f y) h⟩
  let F : R × R →ₗ[R] M := LinearMap.coprod (LinearMap.toSpanSingleton R M a)
    (LinearMap.toSpanSingleton R M m)
  refine ⟨F (p 1), le_antisymm ?_ ?_⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    have : F (p 1) = (p 1).1 • a + (p 1).2 • m := by simp [F]
    rw [this]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a)))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self m)))
  · refine sup_le ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
      obtain ⟨r, hr⟩ := hp (1, 0)
      refine ⟨r, ?_⟩
      have : r • F (p 1) = F (p r) := by rw [← map_smul, ← map_smul]; simp
      rw [this, hr]; simp [F]
    · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
      obtain ⟨r, hr⟩ := hp (0, 1)
      refine ⟨r, ?_⟩
      have : r • F (p 1) = F (p r) := by rw [← map_smul, ← map_smul]; simp
      rw [this, hr]; simp [F]

lemma son18_key (R : Type u) [Ring R] : AllFiniteCyclic R ↔
    ∃ (p : R →ₗ[R] R × R) (s : R × R →ₗ[R] R), p.comp s = LinearMap.id := by
  constructor
  · intro H
    obtain ⟨m, hm⟩ := H (R × R)
    have hsurj : Function.Surjective (LinearMap.toSpanSingleton R (R × R) m) := by
      intro y
      have : y ∈ Submodule.span R {m} := by rw [hm]; trivial
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp this
      exact ⟨r, hr⟩
    obtain ⟨h, hh⟩ := Module.projective_lifting_property
      (LinearMap.toSpanSingleton R (R × R) m) LinearMap.id hsurj
    exact ⟨_, h, hh⟩
  · intro hs M _ _ hM
    classical
    obtain ⟨S, hS⟩ := Module.finite_def.mp hM |> Submodule.fg_def.mp |> fun _ => (Module.finite_def.mp hM)
    have claim : ∀ s : Finset M, ∃ t : M, Submodule.span R {t} = Submodule.span R (s : Set M) := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | insert a s _ ih =>
        obtain ⟨m, hm⟩ := ih
        obtain ⟨t, ht⟩ := son18_pair hs M a m
        refine ⟨t, ?_⟩
        rw [ht, hm, Finset.coe_insert, Submodule.span_insert]
    obtain ⟨t, ht⟩ := claim S
    exact ⟨t, by rw [ht]; exact hS⟩

theorem OMA.solution : type_of% @OMA.S_mo_222706.main := by
  intro R _
  refine ⟨son18_key R, ?_⟩
  rw [son18_key R, son18_key Rᵐᵒᵖ, son18_summ_iff R, son18_summ_iff Rᵐᵒᵖ]
  constructor
  · rintro ⟨a, b, c, d, h1, h2, h3, h4⟩
    refine ⟨MulOpposite.op c, MulOpposite.op d, MulOpposite.op a, MulOpposite.op b, ?_, ?_, ?_, ?_⟩
    · rw [← MulOpposite.op_mul, h1]; rfl
    · rw [← MulOpposite.op_mul, h3]; rfl
    · rw [← MulOpposite.op_mul, h2]; rfl
    · rw [← MulOpposite.op_mul, h4]; rfl
  · rintro ⟨a, b, c, d, h1, h2, h3, h4⟩
    refine ⟨c.unop, d.unop, a.unop, b.unop, ?_, ?_, ?_, ?_⟩
    · have := congrArg MulOpposite.unop h1; simpa using this
    · have := congrArg MulOpposite.unop h3; simpa using this
    · have := congrArg MulOpposite.unop h2; simpa using this
    · have := congrArg MulOpposite.unop h4; simpa using this
