import OMAStatements.S_arxiv_2204_10924
import Mathlib

-- Credit: @AbelCz

open scoped nonZeroDivisors

lemma key_semilocal (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
    [IsFractionRing R A] [Finite (MaximalSpectrum R)] (I J : FractionalIdeal R⁰ A)
    (h : I * J = 1) : ∃ a : Aˣ, I = FractionalIdeal.spanSingleton R⁰ (a : A) := by
  classical
  have F1 : ∀ x ∈ I, ∀ y ∈ J, ∃ r : R, algebraMap R A r = x * y := fun x hx y hy => by
    have := FractionalIdeal.mul_mem_mul hx hy
    rw [h] at this
    exact (FractionalIdeal.mem_one_iff R⁰).1 this
  have inj : Function.Injective (algebraMap R A) := IsFractionRing.injective R A
  let K : A → Ideal R := fun x =>
    { carrier := {r | ∃ y ∈ J, x * y = algebraMap R A r}
      add_mem' := by
        rintro a b ⟨y1, hy1, e1⟩ ⟨y2, hy2, e2⟩
        exact ⟨y1 + y2, (J : Submodule R A).add_mem hy1 hy2, by rw [mul_add, e1, e2, map_add]⟩
      zero_mem' := ⟨0, (J : Submodule R A).zero_mem, by simp⟩
      smul_mem' := by
        rintro c a ⟨y, hy, e⟩
        refine ⟨c • y, (J : Submodule R A).smul_mem c hy, ?_⟩
        rw [smul_eq_mul, Algebra.smul_def, mul_left_comm, e, map_mul] }
  have hK : ∀ x r, r ∈ K x ↔ ∃ y ∈ J, x * y = algebraMap R A r := fun _ _ => Iff.rfl
  have hA : ∀ m : Ideal R, m.IsMaximal →
      ∃ x ∈ I, ∃ y ∈ J, ∃ r : R, algebraMap R A r = x * y ∧ r ∉ m := by
    intro m hm
    by_contra hcon
    push Not at hcon
    have h1 : (1 : A) ∈ I * J := by
      rw [h]; exact (FractionalIdeal.mem_one_iff R⁰).2 ⟨1, map_one _⟩
    have : ∃ r ∈ m, algebraMap R A r = 1 := by
      refine FractionalIdeal.mul_induction_on (C := fun z => ∃ r ∈ m, algebraMap R A r = z) h1 ?_ ?_
      · intro i hi j hj
        obtain ⟨r, hr⟩ := F1 i hi j hj
        exact ⟨r, hcon i hi j hj r hr, hr⟩
      · rintro x y ⟨r, hr, rfl⟩ ⟨s, hs, rfl⟩
        exact ⟨r + s, m.add_mem hr hs, map_add _ _ _⟩
    obtain ⟨r, hr, hr1⟩ := this
    have : r = 1 := inj (by rw [hr1, map_one])
    subst this
    exact hm.ne_top ((Ideal.eq_top_iff_one _).2 hr)
  haveI : Fintype (MaximalSpectrum R) := Fintype.ofFinite _
  have hA' : ∀ t : MaximalSpectrum R,
      ∃ x ∈ I, ∃ y ∈ J, ∃ r : R, algebraMap R A r = x * y ∧ r ∉ t.asIdeal :=
    fun t => hA t.asIdeal t.isMaximal
  choose X hX Y hY c hc using hA'
  have hcop : Pairwise (Function.onFun IsCoprime fun s : MaximalSpectrum R => s.asIdeal) := by
    intro s t hst
    exact Ideal.isCoprime_iff_sup_eq.2
      (s.isMaximal.coprime_of_ne t.isMaximal (fun e => hst (MaximalSpectrum.ext e)))
  have hcrt : ∀ t : MaximalSpectrum R, ∃ r : R, r - 1 ∈ t.asIdeal ∧
      ∀ s : MaximalSpectrum R, s ≠ t → r ∈ s.asIdeal := by
    intro t
    obtain ⟨r, hr⟩ := Ideal.exists_forall_sub_mem_ideal hcop
      (fun s => if s = t then (1 : R) else 0)
    refine ⟨r, ?_, fun s hs => ?_⟩
    · simpa using hr t
    · simpa [hs] using hr s
  choose r hr1 hr0 using hcrt
  set x : A := ∑ t, algebraMap R A (r t) * X t with hx
  have hxI : x ∈ I := by
    have : x ∈ (I : Submodule R A) := by
      refine Submodule.sum_mem _ fun t _ => ?_
      rw [← Algebra.smul_def]
      exact (I : Submodule R A).smul_mem _ (hX t)
    exact this
  have hB : ∀ t : MaximalSpectrum R, ∃ e ∈ K x, e ∉ t.asIdeal := by
    intro t
    have hd : ∀ s, ∃ d : R, algebraMap R A d = X s * Y t := fun s => F1 _ (hX s) _ (hY t)
    choose d hd using hd
    have hdt : d t = c t := inj (by rw [hd t, (hc t).1])
    refine ⟨∑ s, r s * d s, ?_, ?_⟩
    · rw [hK]
      refine ⟨Y t, hY t, ?_⟩
      rw [hx, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_mul, hd s, mul_assoc]
    · intro he
      have hsplit : ∑ s, r s * d s = r t * d t + ∑ s ∈ Finset.univ.erase t, r s * d s :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ t)).symm
      have hrest : ∑ s ∈ Finset.univ.erase t, r s * d s ∈ t.asIdeal :=
        Ideal.sum_mem _ fun s hs =>
          Ideal.mul_mem_right _ _ (hr0 s t (Finset.ne_of_mem_erase hs).symm)
      have hdt' : d t ∈ t.asIdeal := by
        have : d t = ∑ s, r s * d s - ∑ s ∈ Finset.univ.erase t, r s * d s
            - (r t - 1) * d t := by rw [hsplit]; ring
        rw [this]
        exact Ideal.sub_mem _ (Ideal.sub_mem _ he hrest) (Ideal.mul_mem_right _ _ (hr1 t))
      exact (hc t).2 (hdt ▸ hdt')
  have hKtop : K x = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨e, heK, hem⟩ := hB ⟨m, hm⟩
    exact hem (hle heK)
  have h1 : (1 : R) ∈ K x := by rw [hKtop]; exact Submodule.mem_top
  obtain ⟨y0, hy0, hxy⟩ := (hK x 1).1 h1
  rw [map_one] at hxy
  refine ⟨Units.mkOfMulEqOne x y0 hxy, ?_⟩
  ext z
  rw [FractionalIdeal.mem_spanSingleton]
  constructor
  · intro hz
    obtain ⟨s, hs⟩ := F1 z hz y0 hy0
    refine ⟨s, ?_⟩
    rw [Algebra.smul_def, hs]
    show z * y0 * x = z
    calc z * y0 * x = z * (x * y0) := by ring
      _ = z := by rw [hxy, mul_one]
  · rintro ⟨s, rfl⟩
    exact (I : Submodule R A).smul_mem s hxI

open OMA.S_arxiv_2204_10924 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2204_10924.main := by
  intro R A _ _ _ _ _ I
  constructor
  · intro hI
    obtain ⟨u, rfl⟩ := hI
    exact key_semilocal R A _ _ u.mul_inv
  · rintro ⟨a, rfl⟩
    refine IsUnit.of_mul_eq_one (FractionalIdeal.spanSingleton R⁰ ((a⁻¹ : Aˣ) : A)) ?_
    rw [FractionalIdeal.spanSingleton_mul_spanSingleton]
    simp [FractionalIdeal.spanSingleton_one]
