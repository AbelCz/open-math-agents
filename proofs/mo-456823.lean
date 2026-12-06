import OMAStatements.S_mo_456823
import Mathlib

open CategoryTheory OMA.S_mo_456823

abbrev DS (k : Type) [Field k] {ι : Type} (J : ι → Set ℝ) (t : ℝ) :=
  DirectSum ι (fun j => intervalFiber k (J j) t)

noncomputable def crdL {k : Type} [Field k] {ι : Type} {J : ι → Set ℝ} {t : ℝ} (i : ι) :
    DS k J t →ₗ[k] k where
  toFun x := (x i).1
  map_add' x y := by simp
  map_smul' c x := by
    show ((c • x) i).1 = c * (x i).1
    rw [DFinsupp.smul_apply]; rfl

lemma intervalFiber_of_mem {k : Type} [Field k] {J : Set ℝ} {t : ℝ} (h : t ∈ J) :
    intervalFiber k J t = ⊤ := by simp [intervalFiber, h]

lemma intervalFiber_of_not_mem {k : Type} [Field k] {J : Set ℝ} {t : ℝ} (h : t ∉ J) :
    intervalFiber k J t = ⊥ := by simp [intervalFiber, h]

lemma one_mem_fiber {k : Type} [Field k] {J : Set ℝ} {t : ℝ} (h : t ∈ J) :
    (1 : k) ∈ intervalFiber k J t := by
  rw [intervalFiber_of_mem h]; exact Submodule.mem_top

lemma crd_ext {k : Type} [Field k] {ι : Type} {J : ι → Set ℝ} {t : ℝ} {x y : DS k J t}
    (h : ∀ i, crdL (k := k) i x = crdL i y) : x = y :=
  DFinsupp.ext fun i => Subtype.ext (h i)

noncomputable def gen {k : Type} [Field k] {ι : Type} [DecidableEq ι] {J : ι → Set ℝ} {t : ℝ}
    (i : ι) (h : t ∈ J i) : DS k J t :=
  DirectSum.of (fun j => intervalFiber k (J j) t) i ⟨1, one_mem_fiber h⟩

lemma gen_coord {k : Type} [Field k] {ι : Type} [DecidableEq ι] {J : ι → Set ℝ} {t : ℝ}
    (i j : ι) (h : t ∈ J i) :
    crdL (k := k) j (gen i h : DS k J t) = if j = i then 1 else 0 := by
  unfold gen
  by_cases hji : j = i
  · subst hji
    rw [if_pos rfl]
    show ((DirectSum.of (fun j => intervalFiber k (J j) t) j ⟨1, one_mem_fiber h⟩) j).1 = 1
    rw [DirectSum.of_eq_same]
  · rw [if_neg hji]
    have := DirectSum.of_eq_of_ne (β := fun j => intervalFiber k (J j) t) i j ⟨1, one_mem_fiber h⟩ hji
    show ((DirectSum.of (fun j => intervalFiber k (J j) t) i ⟨1, one_mem_fiber h⟩) j).1 = 0
    rw [this]; rfl

lemma map_crd {k : Type} [Field k] {ι : Type} (J : ι → Set ℝ) (hJ : ∀ i, Set.OrdConnected (J i))
    (s t : ℝ) (h : s ≤ t) (x : DS k J s) (i : ι) :
    crdL (k := k) i (((directSumIntervals k J hJ).map (homOfLE h)).hom x : DS k J t)
      = (intervalMap k (J i) s t (x i)).1 := rfl

lemma map_crd_zero {k : Type} [Field k] {ι : Type} (J : ι → Set ℝ) (hJ : ∀ i, Set.OrdConnected (J i))
    (s t : ℝ) (h : s ≤ t) (x : DS k J s) (i : ι) (hs : s ∉ J i) :
    crdL (k := k) i (((directSumIntervals k J hJ).map (homOfLE h)).hom x : DS k J t) = 0 := by
  rw [map_crd]
  by_cases ht : t ∈ J i
  · simp [intervalMap, hs, ht]
  · simp [intervalMap, ht]

lemma webb_floor (m : ℕ) : -min ⌊-(m:ℝ)⌋ 0 = (m : ℤ) := by
  have : ⌊-(m:ℝ)⌋ = -(m:ℤ) := by rw [Int.floor_neg, Int.ceil_natCast]
  rw [this]; omega

lemma inf_pow (k : Type) [Field k] : Cardinal.aleph0 < Module.rank k (ℕ → k) := by
  rw [rank_fun_infinite]
  have : Uncountable (ℕ → k) := by
    have hinj : Function.Injective (fun (g : ℕ → Bool) (n : ℕ) => if g n then (1:k) else 0) := by
      intro g g' h
      funext n
      have := congrFun h n
      by_cases a : g n <;> by_cases b : g' n <;> simp_all
    have hu : Uncountable (ℕ → Bool) := by
      have : Cardinal.aleph0 < Cardinal.mk (ℕ → Bool) := by
        rw [Cardinal.mk_pi]; simp; exact Cardinal.aleph0_lt_continuum
      exact Cardinal.aleph0_lt_mk_iff.1 this
    exact hinj.uncountable
  exact Cardinal.aleph0_lt_mk_iff.2 this

theorem OMA.solution : type_of% @OMA.S_mo_456823.main := by
  intro k _
  classical
  rintro ⟨ι, J, hJ, ⟨e⟩⟩
  set D := directSumIntervals k J hJ with hD
  set M := webbModule k with hM
  have nat : ∀ (s t : ℝ) (h : s ≤ t) (x : M.obj s),
      (e.hom.app t).hom ((M.map (homOfLE h)).hom x) = (D.map (homOfLE h)).hom ((e.hom.app s).hom x) := by
    intro s t h x
    have := congrArg (fun φ => φ.hom x) (e.hom.naturality (homOfLE h))
    simpa [ModuleCat.hom_comp] using this
  have hih : ∀ (t : ℝ) (x : D.obj t), (e.hom.app t).hom ((e.inv.app t).hom x) = x := by
    intro t x
    have := congrArg (fun φ => φ.hom x) (e.inv_hom_id_app t)
    simpa [ModuleCat.hom_comp] using this
  have hhi : ∀ (t : ℝ) (x : M.obj t), (e.inv.app t).hom ((e.hom.app t).hom x) = x := by
    intro t x
    have := congrArg (fun φ => φ.hom x) (e.hom_inv_id_app t)
    simpa [ModuleCat.hom_comp] using this
  have M_map : ∀ (s t : ℝ) (h : s ≤ t) (x : M.obj s), ((M.map (homOfLE h)).hom x).1 = x.1 := by
    intro s t h x; rfl
  have ginj : ∀ i (hi : (0:ℝ) ∈ J i), (gen i hi : DS k J 0) ≠ 0 := by
    intro i hi h0
    have := gen_coord (k := k) (J := J) (t := 0) i i hi
    rw [h0] at this
    simp at this
  -- Claim A
  have claimA : ∀ i, (0:ℝ) ∈ J i → ∃ m : ℕ, (-(m:ℝ)) ∉ J i := by
    intro i hi
    by_contra hcon
    push Not at hcon
    set y : M.obj 0 := (e.inv.app 0).hom (gen i hi : DS k J 0) with hy
    have hy0 : ∀ n : ℕ, y.1 n = 0 := by
      intro n
      have hle : (-((n+1 : ℕ) : ℝ)) ≤ 0 := by
        have : (0:ℝ) ≤ ((n+1 : ℕ) : ℝ) := by positivity
        linarith
      let z : DS k J (-((n+1 : ℕ) : ℝ)) := gen i (hcon (n+1))
      have hz : (D.map (homOfLE hle)).hom z = (gen i hi : DS k J 0) := by
        refine crd_ext (fun j => ?_)
        rw [map_crd, gen_coord]
        by_cases hji : j = i
        · subst hji
          rw [if_pos rfl]
          have hz' : z j = ⟨1, one_mem_fiber (hcon (n+1))⟩ := by
            show (DirectSum.of (fun j' => intervalFiber k (J j') (-((n+1 : ℕ) : ℝ))) j
              ⟨1, one_mem_fiber (hcon (n+1))⟩) j = _
            rw [DirectSum.of_eq_same]
          rw [hz']
          unfold intervalMap
          simp only [dif_pos hi, dif_pos (hcon (n+1))]
          rfl
        · have := gen_coord (k := k) (J := J) (t := -((n+1 : ℕ) : ℝ)) i j (hcon (n+1))
          rw [if_neg hji] at this ⊢
          have h0 : z j = 0 := by
            apply Subtype.ext
            have h' : crdL (k := k) j z = 0 := by simpa [z] using this
            exact h'
          rw [h0]; simp
      set u : M.obj (-((n+1 : ℕ) : ℝ)) := (e.inv.app _).hom z with hu
      have h1 : (M.map (homOfLE hle)).hom u = y := by
        have h2 : (e.hom.app 0).hom ((M.map (homOfLE hle)).hom u) = (gen i hi : DS k J 0) := by
          rw [nat, hu]; erw [hih]; exact hz
        rw [hy, ← h2, hhi]
      have := u.2 n (by rw [webb_floor]; push_cast; omega)
      rw [← h1, M_map]
      exact this
    have : y = 0 := Subtype.ext (funext hy0)
    apply ginj i hi
    have h3 := hih 0 (gen i hi : DS k J 0)
    rw [← h3, ← hy, this]
    exact map_zero _
  -- Claim B
  have claimB : ∀ m : ℕ, Set.Finite {i | (0:ℝ) ∈ J i ∧ (-(m:ℝ)) ∉ J i} := by
    intro m
    set F := {i | (0:ℝ) ∈ J i ∧ (-(m:ℝ)) ∉ J i} with hF
    let q : M.obj 0 →ₗ[k] (Fin m → k) :=
      (LinearMap.pi (fun j : Fin m => (LinearMap.proj (j : ℕ)).comp (webbSubmodule k 0).subtype) :
        ↥(webbSubmodule k 0) →ₗ[k] (Fin m → k))
    let v : F → (Fin m → k) := fun i => q ((e.inv.app 0).hom (gen i.1 i.2.1 : DS k J 0))
    have hli : LinearIndependent k v := by
      rw [linearIndependent_iff']
      intro s g hg i hi
      set w : M.obj 0 := ∑ j ∈ s, g j • (e.inv.app 0).hom (gen j.1 j.2.1 : DS k J 0) with hw
      have hqw : q w = 0 := by
        rw [hw, map_sum]
        simpa [v] using hg
      have hwz : ∀ n : ℕ, n < m → w.1 n = 0 := by
        intro n hn
        have h := congrFun hqw ⟨n, hn⟩
        exact h
      have hle : (-(m:ℝ)) ≤ 0 := by
        have : (0:ℝ) ≤ m := by positivity
        linarith
      let u : M.obj (-(m:ℝ)) :=
        ⟨w.1, fun n hn => hwz n (by rw [webb_floor] at hn; exact_mod_cast hn)⟩
      have h1 : (M.map (homOfLE hle)).hom u = w := Subtype.ext rfl
      have h2 : (e.hom.app 0).hom w = ∑ j ∈ s, g j • (gen j.1 j.2.1 : DS k J 0) := by
        rw [hw, map_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [map_smul]
        erw [hih]
        rfl
      have h3 : (e.hom.app 0).hom w = (D.map (homOfLE hle)).hom ((e.hom.app _).hom u) := by
        rw [← h1, nat]
      have h4 := map_crd_zero J hJ (-(m:ℝ)) 0 hle ((e.hom.app _).hom u) i.1 i.2.2
      have h5 : crdL (k := k) i.1 ((e.hom.app 0).hom w) = g i := by
        rw [h2, map_sum, Finset.sum_eq_single i]
        · rw [map_smul, gen_coord]; simp
        · intro j _ hji
          rw [map_smul, gen_coord, if_neg]
          · simp
          · intro h; exact hji (Subtype.ext h.symm)
        · intro h; exact absurd hi h
      rw [h3, h4] at h5
      exact h5.symm
    have : Finite F := hli.finite
    exact Set.toFinite F
  have hcount : Set.Countable {i | (0:ℝ) ∈ J i} := by
    have hsub : {i | (0:ℝ) ∈ J i} ⊆ ⋃ m : ℕ, {i | (0:ℝ) ∈ J i ∧ (-(m:ℝ)) ∉ J i} := by
      intro i hi
      obtain ⟨m, hm⟩ := claimA i hi
      exact Set.mem_iUnion.2 ⟨m, hi, hm⟩
    exact (Set.countable_iUnion (fun m => (claimB m).countable)).mono hsub
  set S : Set (DS k J 0) :=
    Set.range (fun i : {i | (0:ℝ) ∈ J i} => (gen i.1 i.2 : DS k J 0)) with hS
  have hspan : Submodule.span k S = ⊤ := by
    rw [eq_top_iff]
    intro x _
    refine DirectSum.induction_on x ?_ ?_ ?_
    · exact Submodule.zero_mem _
    · intro i b
      by_cases hi : (0:ℝ) ∈ J i
      · have hb : b = b.1 • (⟨1, one_mem_fiber hi⟩ : intervalFiber k (J i) 0) :=
          Subtype.ext (by simp)
        have hof : DirectSum.of (fun j => intervalFiber k (J j) 0) i b
            = b.1 • (gen i hi : DS k J 0) := by
          have := (DirectSum.lof k ι (fun j => intervalFiber k (J j) 0) i).map_smul b.1
            ⟨1, one_mem_fiber hi⟩
          rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of, ← hb] at this
          exact this
        rw [hof]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
      · have hb : b = 0 := by
          have hmem : b.1 ∈ (⊥ : Submodule k k) :=
            Eq.mp (congrArg (b.1 ∈ ·) (intervalFiber_of_not_mem hi)) b.2
          exact Subtype.ext (Submodule.mem_bot k |>.1 hmem)
        rw [hb, map_zero]
        exact Submodule.zero_mem _
    · intro x y hx hy
      exact Submodule.add_mem _ hx hy
  have hcard : Cardinal.mk S ≤ Cardinal.aleph0 := by
    have : Countable {i | (0:ℝ) ∈ J i} := hcount.to_subtype
    exact Cardinal.mk_range_le.trans Cardinal.mk_le_aleph0
  have hrk : Module.rank k (DS k J 0) ≤ Cardinal.aleph0 := by
    calc Module.rank k (DS k J 0) = Module.rank k (⊤ : Submodule k (DS k J 0)) := (rank_top k _).symm
      _ = Module.rank k (Submodule.span k S) := by rw [hspan]
      _ ≤ Cardinal.mk S := rank_span_le S
      _ ≤ Cardinal.aleph0 := hcard
  have htop : webbSubmodule k 0 = ⊤ := by
    ext f
    simp [webbSubmodule]
  have hM0 : Module.rank k (webbSubmodule k 0) = Module.rank k (ℕ → k) := by
    rw [htop, rank_top]
  let L : M.obj 0 ≃ₗ[k] D.obj 0 :=
    LinearEquiv.ofLinear (e.hom.app 0).hom (e.inv.app 0).hom (LinearMap.ext (hih 0))
      (LinearMap.ext (hhi 0))
  have hL : Module.rank k (M.obj 0) = Module.rank k (D.obj 0) := L.rank_eq
  have h6 : Module.rank k (M.obj 0) = Module.rank k (ℕ → k) := hM0
  have h7 : Module.rank k (D.obj 0) ≤ Cardinal.aleph0 := hrk
  have := inf_pow k
  rw [← h6, hL] at this
  exact absurd this (not_lt.2 h7)
