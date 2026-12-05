import OMAStatements.S_mo_241776
import Mathlib

open OMA.S_mo_241776

namespace SonSel

variable {G X : Type} [Group G]

theorem select_sub (rel : Table G X → Table G X → Prop) [DecidableRel rel] :
    ∀ (l : List (Table G X)), ∀ u ∈ select rel l, u ∈ l := by
  intro l
  induction l with
  | nil => simp [select]
  | cons t ts ih =>
    intro u hu
    unfold select at hu
    dsimp only at hu
    split_ifs at hu with h
    · exact List.mem_cons_of_mem _ (ih u hu)
    · rcases List.mem_cons.1 hu with rfl | hu
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih u hu)

theorem select_cover (rel : Table G X → Table G X → Prop) [DecidableRel rel]
    (hrefl : ∀ a, rel a a) :
    ∀ (l : List (Table G X)), ∀ t ∈ l, ∃ u ∈ select rel l, rel t u := by
  intro l
  induction l with
  | nil => simp
  | cons t0 ts ih =>
    intro t ht
    unfold select
    dsimp only
    split_ifs with h
    · rcases List.mem_cons.1 ht with rfl | ht
      · simp only [List.any_eq_true, decide_eq_true_eq] at h
        exact h
      · exact ih t ht
    · rcases List.mem_cons.1 ht with rfl | ht
      · exact ⟨t, List.mem_cons_self, hrefl t⟩
      · obtain ⟨u, hu, hr⟩ := ih t ht
        exact ⟨u, List.mem_cons_of_mem _ hu, hr⟩

theorem select_pairwise (rel : Table G X → Table G X → Prop) [DecidableRel rel] :
    ∀ (l : List (Table G X)), (select rel l).Pairwise (fun t u => ¬ rel t u) := by
  intro l
  induction l with
  | nil => simp [select]
  | cons t0 ts ih =>
    unfold select
    dsimp only
    split_ifs with h
    · exact ih
    · refine List.Pairwise.cons ?_ ih
      intro u hu hr
      apply h
      simp only [List.any_eq_true, decide_eq_true_eq]
      exact ⟨u, hu, hr⟩


theorem edge_hom {J : Type} (gens : J → G) (words : G → List J)
    (hw : ∀ g, wordValue gens (words g) = g) (t : Table G X)
    (he : edgeTest gens t) : ∀ g h, t (g * h) = t g * t h := by
  have key : ∀ (g : G) (w : List J), t (g * wordValue gens w) = t g * t (wordValue gens w) := by
    intro g w
    induction w using List.reverseRecOn with
    | nil => simp [wordValue, he.1]
    | append_singleton w j ih =>
      have e1 : wordValue gens (w ++ [j]) = wordValue gens w * gens j := by
        simp [wordValue]
      rw [e1, ← mul_assoc, he.2, he.2, ih, mul_assoc]
  intro g h
  have := key g (words h)
  rwa [hw] at this


variable {I : Type}

theorem profile_of_same [Fintype X] (c : X → I) (ρ σ : G →* Equiv.Perm X)
    (h : same c (⇑ρ : Table G X) (⇑σ : Table G X)) :
    profile c (⇑ρ : Table G X) = profile c (⇑σ : Table G X) := by
  classical
  obtain ⟨π, hc, hπ⟩ := h
  have hπ' : ∀ g x, π (ρ g x) = σ g (π x) := fun g x => hπ g x
  have hdesc : ∀ x, ((({g | σ g (π x) = π x} : Set G), fun g => c (σ g (π x))) :
      Set G × (G → I)) = (({g | ρ g x = x} : Set G), fun g => c (ρ g x)) := by
    intro x
    refine Prod.ext ?_ ?_
    · ext g
      simp only [Set.mem_setOf_eq]
      rw [← hπ']
      exact π.injective.eq_iff
    · funext g
      simp only
      rw [← hπ', hc]
  have hname : ∀ O : Set X, partName c (⇑σ : Table G X) (π '' O) = partName c (⇑ρ : Table G X) O := by
    intro O
    ext z
    simp only [partName, Set.mem_setOf_eq, Set.mem_image]
    constructor
    · rintro ⟨y, ⟨x, hx, rfl⟩, hz⟩
      exact ⟨x, hx, by rw [← hz, ← hdesc x]⟩
    · rintro ⟨x, hx, hz⟩
      exact ⟨π x, ⟨x, hx, rfl⟩, by rw [hdesc x, hz]⟩
  have hparts : parts (⇑σ : Table G X) = (parts (⇑ρ : Table G X)).image (fun O => π '' O) := by
    ext O
    simp only [parts, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨x, rfl⟩ := π.surjective y
      refine ⟨Set.range (fun g => ρ g x), ⟨x, rfl⟩, ?_⟩
      ext z
      simp only [Set.mem_image, Set.mem_range]
      constructor
      · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
        exact ⟨g, (hπ' g x).symm⟩
      · rintro ⟨g, rfl⟩
        exact ⟨_, ⟨g, rfl⟩, hπ' g x⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      refine ⟨π x, ?_⟩
      ext z
      simp only [Set.mem_image, Set.mem_range]
      constructor
      · rintro ⟨g, rfl⟩
        exact ⟨_, ⟨g, rfl⟩, hπ' g x⟩
      · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
        exact ⟨g, (hπ' g x).symm⟩
  have hinj : Set.InjOn (fun O : Set X => π '' O) (parts (⇑ρ : Table G X) : Set (Set X)) :=
    fun a _ b _ hab => (Set.image_injective.2 π.injective) hab
  unfold profile
  rw [hparts, Finset.image_val_of_injOn hinj, Multiset.map_map]
  congr 1
  funext O
  exact (hname O).symm


theorem exists_equiv_of_map_eq {α β R : Type} (A : Finset α) (B : Finset β) (f : α → R) (g : β → R)
    (h : A.val.map f = B.val.map g) : ∃ e : A ≃ B, ∀ a, g (e a) = f a := by
  classical
  have hc : ∀ r, Fintype.card {a : A // f a = r} = Fintype.card {b : B // g b = r} := by
    intro r
    have h1 : ∀ {γ : Type} (S : Finset γ) (k : γ → R), Fintype.card {a : S // k a = r} = Multiset.count r (S.val.map k) := by
      intro γ S k
      rw [Multiset.count_map, Fintype.card_subtype]
      show _ = (S.filter (fun a => r = k a)).card
      refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp [hx.symm, x.2]
      · intro x _ y _ hxy; exact Subtype.ext hxy
      · intro b hb
        simp only [Finset.mem_filter] at hb
        exact ⟨⟨b, hb.1⟩, by simp [hb.2.symm], rfl⟩
    rw [h1, h1, h]
  have := fun r => Fintype.equivOfCardEq (hc r)
  exact ⟨Equiv.ofFiberEquiv (f := fun a : A => f a) (g := fun b : B => g b) this, fun a => Equiv.ofFiberEquiv_map (f := fun a : A => f a) (g := fun b : B => g b) this a⟩

theorem orbit_eq {X : Type} (ρ : G →* Equiv.Perm X) {y z : X} (h : ∃ g, ρ g y = z) :
    Set.range (fun g => ρ g z) = Set.range (fun g => ρ g y) := by
  obtain ⟨a, rfl⟩ := h
  ext w
  simp only [Set.mem_range]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g * a, by simp⟩
  · rintro ⟨g, rfl⟩
    exact ⟨g * a⁻¹, by simp [← Equiv.Perm.mul_apply, ← map_mul]⟩

theorem parts_eq [Fintype X] (σ : G →* Equiv.Perm X) {P Q : Set X}
    (hP : P ∈ parts (⇑σ : Table G X)) (hQ : Q ∈ parts (⇑σ : Table G X)) {w : X}
    (hwP : w ∈ P) (hwQ : w ∈ Q) : P = Q := by
  simp only [parts, Finset.mem_image, Finset.mem_univ, true_and] at hP hQ
  obtain ⟨x, rfl⟩ := hP
  obtain ⟨y, rfl⟩ := hQ
  obtain ⟨a, rfl⟩ := hwP
  obtain ⟨b, hb⟩ := hwQ
  rw [← orbit_eq σ ⟨a, rfl⟩, ← orbit_eq σ (y := y) (z := σ a x) ⟨b, hb⟩]

theorem mem_of_mem_parts [Fintype X] (σ : G →* Equiv.Perm X) {P : Set X}
    (hP : P ∈ parts (⇑σ : Table G X)) {r : X} (hr : r ∈ P) (g : G) : σ g r ∈ P := by
  simp only [parts, Finset.mem_image, Finset.mem_univ, true_and] at hP
  obtain ⟨x, rfl⟩ := hP
  obtain ⟨a, rfl⟩ := hr
  exact ⟨g * a, by simp⟩


theorem same_of_profile [Fintype X] (c : X → I) (ρ σ : G →* Equiv.Perm X)
    (h : profile c (⇑ρ : Table G X) = profile c (⇑σ : Table G X)) :
    same c (⇑ρ : Table G X) (⇑σ : Table G X) := by
  classical
  obtain ⟨e, he⟩ := exists_equiv_of_map_eq (parts (⇑ρ : Table G X)) (parts (⇑σ : Table G X))
    (partName c (⇑ρ : Table G X)) (partName c (⇑σ : Table G X)) h
  have mem_orb : ∀ y, Set.range (fun g => ρ g y) ∈ parts (⇑ρ : Table G X) := fun y => by
    simp only [parts, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨y, rfl⟩
  let orb : X → parts (⇑ρ : Table G X) := fun y => ⟨_, mem_orb y⟩
  have hroot : ∀ O : parts (⇑ρ : Table G X), ∃ x, x ∈ O.1 := by
    intro O
    have := O.2
    simp only [parts, Finset.mem_image, Finset.mem_univ, true_and] at this
    obtain ⟨x, hx⟩ := this
    exact ⟨x, by rw [← hx]; exact ⟨1, by simp⟩⟩
  choose root hroot_mem using hroot
  have hroot' : ∀ O : parts (⇑ρ : Table G X), ∃ x' ∈ (e O).1,
      ((({g | σ g x' = x'} : Set G), fun g => c (σ g x')) : Set G × (G → I)) =
      (({g | ρ g (root O) = root O} : Set G), fun g => c (ρ g (root O))) := by
    intro O
    have h1 : (({g | ρ g (root O) = root O} : Set G), fun g => c (ρ g (root O))) ∈
        partName c (⇑ρ : Table G X) O.1 := ⟨root O, hroot_mem O, rfl⟩
    rw [← he O] at h1
    obtain ⟨x', hx', hx'e⟩ := h1
    exact ⟨x', hx', hx'e⟩
  choose root' hroot'_mem hroot'_desc using hroot'
  have hstab : ∀ O g, σ g (root' O) = root' O ↔ ρ g (root O) = root O := by
    intro O g
    have := congrArg Prod.fst (hroot'_desc O)
    exact Set.ext_iff.1 this g
  have hcol : ∀ O g, c (σ g (root' O)) = c (ρ g (root O)) := by
    intro O g
    exact congrFun (congrArg Prod.snd (hroot'_desc O)) g
  have hg : ∀ y, ∃ g, ρ g (root (orb y)) = y := by
    intro y
    obtain ⟨g, hg⟩ := hroot_mem (orb y)
    refine ⟨g⁻¹, ?_⟩
    rw [← hg]
    simp [← Equiv.Perm.mul_apply, ← map_mul]
  choose gg hgg using hg
  let π : X → X := fun y => σ (gg y) (root' (orb y))
  have L : ∀ y g, ρ g (root (orb y)) = y → σ g (root' (orb y)) = π y := by
    intro y g hgy
    have h1 : ρ (g⁻¹ * gg y) (root (orb y)) = root (orb y) := by
      rw [map_mul, Equiv.Perm.mul_apply, hgg y]
      calc ρ g⁻¹ y = ρ g⁻¹ (ρ g (root (orb y))) := by rw [hgy]
        _ = root (orb y) := by simp [← Equiv.Perm.mul_apply, ← map_mul]
    have h2 := (hstab (orb y) _).2 h1
    show _ = σ (gg y) _
    rw [map_mul, Equiv.Perm.mul_apply] at h2
    have := congrArg (fun z => σ g z) h2
    simp only [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel_left] at this
    simpa [← Equiv.Perm.mul_apply, ← map_mul] using this.symm
  have horb : ∀ y g, orb (ρ g y) = orb y := by
    intro y g
    exact Subtype.ext (orbit_eq ρ ⟨g, rfl⟩)
  have heq : ∀ g y, π (ρ g y) = σ g (π y) := by
    intro g y
    have h1 : ρ (g * gg y) (root (orb (ρ g y))) = ρ g y := by
      rw [horb, map_mul, Equiv.Perm.mul_apply, hgg y]
    have := L _ _ h1
    rw [horb, map_mul, Equiv.Perm.mul_apply] at this
    exact this.symm
  have hcπ : ∀ y, c (π y) = c y := by
    intro y
    show c (σ (gg y) (root' (orb y))) = c y
    rw [hcol, hgg y]
  have hmem : ∀ y, π y ∈ (e (orb y)).1 := fun y =>
    mem_of_mem_parts σ (e (orb y)).2 (hroot'_mem (orb y)) _
  have hinj : Function.Injective π := by
    intro y z hyz
    have hP : e (orb y) = e (orb z) :=
      Subtype.ext (parts_eq σ (e (orb y)).2 (e (orb z)).2 (hmem y) (by rw [hyz]; exact hmem z))
    have ho : orb y = orb z := e.injective hP
    have h1 : σ (gg y) (root' (orb y)) = σ (gg z) (root' (orb y)) := by
      have : π y = π z := hyz
      simp only [π] at this
      rw [← ho] at this
      exact this
    have h2 : σ ((gg z)⁻¹ * gg y) (root' (orb y)) = root' (orb y) := by
      rw [map_mul, Equiv.Perm.mul_apply, h1]
      simp [← Equiv.Perm.mul_apply, ← map_mul]
    have h3 := (hstab (orb y) _).1 h2
    rw [map_mul, Equiv.Perm.mul_apply] at h3
    have h4 : ρ (gg y) (root (orb y)) = ρ (gg z) (root (orb y)) := by
      rw [map_inv] at h3
      calc ρ (gg y) (root (orb y)) = ρ (gg z) ((ρ (gg z))⁻¹ (ρ (gg y) (root (orb y)))) :=
            (Equiv.apply_symm_apply _ _).symm
        _ = ρ (gg z) (root (orb y)) := by rw [h3]
    have h5 : y = z := by
      rw [← hgg y, h4, ho]; exact hgg z
    exact h5
  have hsurj : Function.Surjective π := Finite.injective_iff_surjective.1 hinj
  refine ⟨Equiv.ofBijective π ⟨hinj, hsurj⟩, fun x => hcπ x, fun g x => heq g x⟩

end SonSel

theorem OMA.solution : type_of% @OMA.S_mo_241776.main := by
  intro G X I J _ _ _ _ _ _ gens words hw color allowed out
  classical
  have hcand : ∀ t ∈ ((Finset.univ : Finset (J → Equiv.Perm X)).toList.map (build words)).filter
      (fun t => decide (edgeTest gens t ∧ permitted color allowed t)),
      (∃ ρ : G →* Equiv.Perm X, (⇑ρ : Table G X) = t) ∧ permitted color allowed t := by
    intro t ht
    rw [List.mem_filter] at ht
    have h2 := of_decide_eq_true ht.2
    exact ⟨⟨MonoidHom.mk' t (SonSel.edge_hom gens words hw t h2.1), rfl⟩, h2.2⟩
  have hsub : ∀ t ∈ out, (∃ ρ : G →* Equiv.Perm X, (⇑ρ : Table G X) = t) ∧ permitted color allowed t := by
    intro t ht
    exact hcand t (SonSel.select_sub _ _ t ht)
  refine ⟨fun t ht => ?_, ?_, ?_⟩
  · obtain ⟨⟨ρ, hρ⟩, hp⟩ := hsub t ht
    exact ⟨ρ, hρ, hp⟩
  · refine (SonSel.select_pairwise _ _).imp_of_mem ?_
    intro t u ht hu hr hs
    obtain ⟨⟨ρ, rfl⟩, _⟩ := hsub t ht
    obtain ⟨⟨σ, rfl⟩, _⟩ := hsub u hu
    exact hr (SonSel.profile_of_same color ρ σ hs)
  · intro ρ hρ
    have hb : build words (fun j => ρ (gens j)) = (⇑ρ : Table G X) := by
      funext g
      have key : ρ (wordValue gens (words g)) = wordValue (fun j => ρ (gens j)) (words g) := by
        unfold wordValue
        rw [map_list_prod, List.map_map]
        rfl
      show wordValue (fun j => ρ (gens j)) (words g) = ρ g
      rw [← key, hw]
    have hin : (⇑ρ : Table G X) ∈ ((Finset.univ : Finset (J → Equiv.Perm X)).toList.map (build words)).filter
        (fun t => decide (edgeTest gens t ∧ permitted color allowed t)) := by
      rw [List.mem_filter]
      refine ⟨List.mem_map.2 ⟨fun j => ρ (gens j), Finset.mem_toList.2 (Finset.mem_univ _), hb⟩, ?_⟩
      refine decide_eq_true ⟨⟨by simp, fun g j => by simp⟩, hρ⟩
    obtain ⟨u, hu, hr⟩ := SonSel.select_cover (fun a b => profile color a = profile color b) (fun a => rfl) _ _ hin
    obtain ⟨⟨σ, rfl⟩, _⟩ := hsub u hu
    exact ⟨_, hu, SonSel.same_of_profile color ρ σ hr⟩
