import OMAStatements.S_mo_506166
import Mathlib
universe u
open AddMonoidAlgebra
noncomputable section
namespace OMA.D506166
abbrev G : Type := ℤ × ℤ × ℕ × ℕ
abbrev T : Type := AddMonoidAlgebra (ZMod 2) G

def ok (g : G) : Prop :=
  (g.2.2.1 = 0 ∧ g.2.2.2 = 0 ∧ 0 ≤ g.1 ∧ 0 ≤ g.2.1) ∨
  (g.2.2.1 + g.2.2.2 = 1 ∧ (0 ≤ g.1 ∨ 0 ≤ g.2.1)) ∨ 2 ≤ g.2.2.1 + g.2.2.2

lemma ok_add {g h : G} (hg : ok g) (hh : ok h) : ok (g + h) := by
  obtain ⟨i, j, p, q⟩ := g
  obtain ⟨i', j', p', q'⟩ := h
  simp only [ok, Prod.mk_add_mk] at *
  omega

lemma ok_zero : ok (0 : G) := by
  simp [ok]

lemma supp_single {g : G} {n : ZMod 2} {g' : G} (h : g' ∈ (single g n).coeff.support) : g' = g := by
  rw [coeff_single] at h
  exact Finset.mem_singleton.mp (Finsupp.support_single_subset h)

def Rr : Subring T where
  carrier := {f | ∀ g ∈ f.coeff.support, ok g}
  zero_mem' := by simp
  one_mem' := by
    intro g hg
    have := supp_single (g := 0) (n := 1) (g' := g) (by rwa [← one_def])
    subst this; exact ok_zero
  add_mem' := by
    intro f f' hf hf' g hg
    rw [coeff_add] at hg
    rcases Finset.mem_union.mp (Finsupp.support_add hg) with h | h
    · exact hf g h
    · exact hf' g h
  mul_mem' := by
    classical
    intro f f' hf hf' g hg
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_coeff_mul_subset f f' hg)
    exact ok_add (hf a ha) (hf' b hb)
  neg_mem' := by
    intro f hf g hg
    rw [coeff_neg, Finsupp.support_neg] at hg
    exact hf g hg

lemma single_mem {g : G} (h : ok g) (n : ZMod 2) : single g n ∈ Rr := by
  intro g' hg'
  rw [supp_single hg']; exact h


def x1 : T := single ((1, 0, 0, 0) : G) 1
def y1 : T := single ((0, 1, 0, 0) : G) 1

lemma x1_mem : x1 ∈ Rr := single_mem (by simp [ok]) 1
lemma y1_mem : y1 ∈ Rr := single_mem (by simp [ok]) 1

def Qp (f : T) : Prop :=
  ∃ ε : ZMod 2, ∃ c d : T, c ∈ Rr ∧ d ∈ Rr ∧ f = single 0 ε + x1 * c + y1 * d

lemma Qp_add {f f' : T} (h : Qp f) (h' : Qp f') : Qp (f + f') := by
  obtain ⟨e, c, d, hc, hd, rfl⟩ := h
  obtain ⟨e', c', d', hc', hd', rfl⟩ := h'
  refine ⟨e + e', c + c', d + d', Rr.add_mem hc hc', Rr.add_mem hd hd', ?_⟩
  rw [single_add]; ring

lemma Qp_zero : Qp 0 := ⟨0, 0, 0, Rr.zero_mem, Rr.zero_mem, by simp⟩

lemma Qp_x {g c : G} (h : g = (1, 0, 0, 0) + c) (hc : ok c) (n : ZMod 2) : Qp (single g n) := by
  refine ⟨0, single c n, 0, single_mem hc n, Rr.zero_mem, ?_⟩
  simp [x1, single_mul_single, h]

lemma Qp_y {g c : G} (h : g = (0, 1, 0, 0) + c) (hc : ok c) (n : ZMod 2) : Qp (single g n) := by
  refine ⟨0, 0, single c n, Rr.zero_mem, single_mem hc n, ?_⟩
  simp [y1, single_mul_single, h]

lemma Qp_mono {g : G} (hg : ok g) (n : ZMod 2) : Qp (single g n) := by
  obtain ⟨i, j, p, q⟩ := g
  simp only [ok] at hg
  by_cases h0 : p = 0 ∧ q = 0
  · obtain ⟨rfl, rfl⟩ := h0
    by_cases hi : 1 ≤ i
    · exact Qp_x (c := (i - 1, j, 0, 0)) (by ext <;> simp) (by simp only [ok, true_and]; omega) n
    by_cases hj : 1 ≤ j
    · exact Qp_y (c := (i, j - 1, 0, 0)) (by ext <;> simp) (by simp only [ok, true_and]; omega) n
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0 hj0
    exact ⟨n, 0, 0, Rr.zero_mem, Rr.zero_mem, by simp; rfl⟩
  · by_cases h1 : p + q = 1
    · by_cases hj : 0 ≤ j
      · exact Qp_x (c := (i - 1, j, p, q)) (by ext <;> simp) (by simp only [ok, true_and]; omega) n
      · exact Qp_y (c := (i, j - 1, p, q)) (by ext <;> simp) (by simp only [ok, true_and]; omega) n
    · exact Qp_x (c := (i - 1, j, p, q)) (by ext <;> simp) (by simp only [ok, true_and]; omega) n

lemma decomp (r : T) : r = ∑ g ∈ r.coeff.support, single g (r.coeff g) := by
  apply coeff_injective
  rw [coeff_sum]
  simp only [coeff_single]
  exact (Finsupp.sum_single r.coeff).symm

lemma Qp_all {r : T} (hr : r ∈ Rr) : Qp r := by
  rw [decomp r]
  exact Finset.sum_induction _ Qp (fun _ _ => Qp_add) Qp_zero (fun g hg => Qp_mono (hr g hg) _)

lemma not_mem {z : G} (hz : ¬ ok z) {f : T} (hf : f.coeff ((1, 1, 0, 0) + z) ≠ 0) {c : T}
    (hc : c ∈ Rr) : f ≠ single ((1, 1, 0, 0) : G) 1 * c := by
  intro h
  have := coeff_single_mul_eq_mul_coeff (m := ((1, 1, 0, 0) : G)) (r := (1 : ZMod 2)) (x := c)
    (m₁ := (1, 1, 0, 0) + z) z (by intro m' _; simp)
  rw [← h, one_mul] at this
  exact hz (hc z (Finsupp.mem_support_iff.mpr (this ▸ hf)))

lemma memIJ {R : Type u} [CommRing R] (a b z : R) :
    z ∈ (Ideal.span {a} * Ideal.span {b} : Ideal R) ↔ ∃ c, c * (a * b) = z := by
  rw [Ideal.span_singleton_mul_span_singleton, Ideal.mem_span_singleton']

lemma absl {R : Type u} [CommRing R] (a b p q : R)
    (hpa : a ∣ p) (hpb : b ∣ p) (hqa : a ∣ q) (hqb : b ∣ q)
    (h1 : ∀ c, c * (a * b) ≠ p) (h2 : ∀ c, c * (a * b) ≠ q) (h3 : ∀ c, c * (a * b) ≠ p - q)
    (hc : ∀ r : R, (∃ c d, c * a + d * b = r) ∨ (∃ c d, c * a + d * b = r - 1))
    (hle : Cardinal.mk (↥(Ideal.span {a} ⊓ Ideal.span {b} : Ideal R) ⧸
        Submodule.comap (Ideal.span {a} ⊓ Ideal.span {b} : Ideal R).subtype
          (Ideal.span {a} * Ideal.span {b})) ≤
      Cardinal.mk (R ⧸ (Ideal.span {a} ⊔ Ideal.span {b} : Ideal R))) : False := by
  have hP : p ∈ (Ideal.span {a} ⊓ Ideal.span {b} : Ideal R) :=
    ⟨Ideal.mem_span_singleton.mpr hpa, Ideal.mem_span_singleton.mpr hpb⟩
  have hQ : q ∈ (Ideal.span {a} ⊓ Ideal.span {b} : Ideal R) :=
    ⟨Ideal.mem_span_singleton.mpr hqa, Ideal.mem_span_singleton.mpr hqb⟩
  have key : ∀ x y : ↥(Ideal.span {a} ⊓ Ideal.span {b} : Ideal R),
      (Submodule.Quotient.mk x : ↥(Ideal.span {a} ⊓ Ideal.span {b} : Ideal R) ⧸
        Submodule.comap (Ideal.span {a} ⊓ Ideal.span {b} : Ideal R).subtype
          (Ideal.span {a} * Ideal.span {b})) = Submodule.Quotient.mk y →
        ∃ c, c * (a * b) = x.1 - y.1 := by
    intro x y h
    rw [Submodule.Quotient.eq] at h
    exact (memIJ a b _).mp h
  let e : Fin 3 → (↥(Ideal.span {a} ⊓ Ideal.span {b} : Ideal R) ⧸
        Submodule.comap (Ideal.span {a} ⊓ Ideal.span {b} : Ideal R).subtype
          (Ideal.span {a} * Ideal.span {b})) :=
    ![Submodule.Quotient.mk 0, Submodule.Quotient.mk ⟨p, hP⟩, Submodule.Quotient.mk ⟨q, hQ⟩]
  have einj : Function.Injective e := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | skip
    all_goals first
      | (obtain ⟨c, hc⟩ := key _ _ hij
         try simp at hc
         first
          | exact absurd (by linear_combination hc) (h1 c)
          | exact absurd (by linear_combination -hc) (h1 (-c))
          | exact absurd (by linear_combination hc) (h2 c)
          | exact absurd (by linear_combination -hc) (h2 (-c))
          | exact absurd (by linear_combination hc) (h3 c)
          | exact absurd (by linear_combination -hc) (h3 (-c)))
      | (obtain ⟨c, hc⟩ := key _ _ hij.symm
         try simp at hc
         first
          | exact absurd (by linear_combination hc) (h1 c)
          | exact absurd (by linear_combination -hc) (h1 (-c))
          | exact absurd (by linear_combination hc) (h2 c)
          | exact absurd (by linear_combination -hc) (h2 (-c))
          | exact absurd (by linear_combination hc) (h3 c)
          | exact absurd (by linear_combination -hc) (h3 (-c)))
  have h3le : Cardinal.mk (ULift.{u} (Fin 3)) ≤ Cardinal.mk (↥(Ideal.span {a} ⊓ Ideal.span {b} : Ideal R) ⧸
        Submodule.comap (Ideal.span {a} ⊓ Ideal.span {b} : Ideal R).subtype
          (Ideal.span {a} * Ideal.span {b})) := Cardinal.mk_le_of_injective (f := fun i : ULift.{u} (Fin 3) => e i.down) (fun i j h => ULift.ext _ _ (einj h))
  let f : ULift.{u} Bool → R ⧸ (Ideal.span {a} ⊔ Ideal.span {b} : Ideal R) :=
    fun t => Ideal.Quotient.mk _ (if t.down then 1 else 0)
  have fsurj : Function.Surjective f := by
    intro z
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    have mem : ∀ s : R, (∃ c d, c * a + d * b = s) → s ∈ (Ideal.span {a} ⊔ Ideal.span {b} : Ideal R) := by
      rintro s ⟨c, d, rfl⟩
      exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton'.mpr ⟨c, rfl⟩))
        (Ideal.mem_sup_right (Ideal.mem_span_singleton'.mpr ⟨d, rfl⟩))
    rcases hc r with h | h
    · exact ⟨ULift.up false, by simp only [f]; simpa using ((Ideal.Quotient.eq_zero_iff_mem).mpr (mem r h)).symm⟩
    · refine ⟨ULift.up true, ?_⟩
      simp only [f, if_true]
      rw [Ideal.Quotient.eq]
      have := mem _ h
      simpa [neg_sub] using (Ideal.neg_mem_iff _).mpr this
  have h2le := Cardinal.mk_le_of_surjective fsurj
  have := h3le.trans (hle.trans h2le)
  simp at this
  norm_cast at this


def aa : ↥Rr := ⟨x1, x1_mem⟩
def bb : ↥Rr := ⟨y1, y1_mem⟩
def pp : ↥Rr := ⟨single ((0, 0, 1, 0) : G) 1, single_mem (by simp [ok]) 1⟩
def qq : ↥Rr := ⟨single ((0, 0, 0, 1) : G) 1, single_mem (by simp [ok]) 1⟩

lemma xy : x1 * y1 = single ((1, 1, 0, 0) : G) 1 := by
  simp [x1, y1, single_mul_single]

lemma aa_dvd_pp : aa ∣ pp := ⟨⟨single ((-1, 0, 1, 0) : G) 1, single_mem (by simp [ok]) 1⟩,
  Subtype.ext (by simp [aa, pp, x1, single_mul_single])⟩
lemma bb_dvd_pp : bb ∣ pp := ⟨⟨single ((0, -1, 1, 0) : G) 1, single_mem (by simp [ok]) 1⟩,
  Subtype.ext (by simp [bb, pp, y1, single_mul_single])⟩
lemma aa_dvd_qq : aa ∣ qq := ⟨⟨single ((-1, 0, 0, 1) : G) 1, single_mem (by simp [ok]) 1⟩,
  Subtype.ext (by simp [aa, qq, x1, single_mul_single])⟩
lemma bb_dvd_qq : bb ∣ qq := ⟨⟨single ((0, -1, 0, 1) : G) 1, single_mem (by simp [ok]) 1⟩,
  Subtype.ext (by simp [bb, qq, y1, single_mul_single])⟩

lemma nm {z : G} (hz : ¬ ok z) {r : ↥Rr} (hf : r.1.coeff ((1, 1, 0, 0) + z) ≠ 0) :
    ∀ c : ↥Rr, c * (aa * bb) ≠ r := by
  intro c h
  have h' := congrArg Subtype.val h
  have : (c * (aa * bb)).1 = single ((1, 1, 0, 0) : G) 1 * c.1 := by
    rw [← xy, mul_comm]; rfl
  rw [this] at h'
  exact not_mem hz hf c.2 h'.symm

lemma h1 : ∀ c : ↥Rr, c * (aa * bb) ≠ pp :=
  nm (z := (-1, -1, 1, 0)) (by simp [ok]) (by simp [pp, coeff_single, Finsupp.single_apply])

lemma h2 : ∀ c : ↥Rr, c * (aa * bb) ≠ qq :=
  nm (z := (-1, -1, 0, 1)) (by simp [ok]) (by simp [qq, coeff_single, Finsupp.single_apply])

lemma h3 : ∀ c : ↥Rr, c * (aa * bb) ≠ pp - qq :=
  nm (z := (-1, -1, 1, 0)) (by simp [ok]) (by
    simp [pp, qq, coeff_single, Finsupp.single_apply, coeff_sub])

lemma hcc : ∀ r : ↥Rr, (∃ c d, c * aa + d * bb = r) ∨ (∃ c d, c * aa + d * bb = r - 1) := by
  intro r
  obtain ⟨ε, c, d, hc, hd, h⟩ := Qp_all r.2
  have hε : ε = 0 ∨ ε = 1 := (by decide : ∀ e : ZMod 2, e = 0 ∨ e = 1) ε
  rcases hε with rfl | rfl
  · left
    refine ⟨⟨c, hc⟩, ⟨d, hd⟩, Subtype.ext ?_⟩
    rw [single_zero] at h
    simp [aa, bb, h, mul_comm]
  · right
    refine ⟨⟨c, hc⟩, ⟨d, hd⟩, Subtype.ext ?_⟩
    have h1' : (single (0 : G) (1 : ZMod 2)) = 1 := one_def.symm
    rw [h1'] at h
    simp [aa, bb, h, mul_comm, add_assoc]


lemma aa_ne : aa ≠ 0 := by
  intro h
  have := congrArg Subtype.val h
  exact (single_ne_zero.mpr one_ne_zero) this

lemma bb_ne : bb ≠ 0 := by
  intro h
  have := congrArg Subtype.val h
  exact (single_ne_zero.mpr one_ne_zero) this

end OMA.D506166
end

open OMA.D506166 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_506166.main) := by
  intro h
  let φ : ↥Rr ≃+* ULift ↥Rr := ULift.ringEquiv.symm
  have hn : ∀ {r : ↥Rr} (c' : ULift ↥Rr), (∀ c : ↥Rr, c * (aa * bb) ≠ r) →
      c' * (φ aa * φ bb) ≠ φ r := by
    intro r c' hr hc'
    apply hr (φ.symm c')
    apply φ.injective
    simp only [map_mul, RingEquiv.apply_symm_apply]
    exact hc'
  haveI : IsDomain (ULift ↥Rr) := φ.symm.isDomain
  have := h (ULift ↥Rr) (φ aa) (φ bb) (by simpa using aa_ne) (by simpa using bb_ne)
  refine absl (φ aa) (φ bb) (φ pp) (φ qq) (map_dvd φ aa_dvd_pp) (map_dvd φ bb_dvd_pp)
    (map_dvd φ aa_dvd_qq) (map_dvd φ bb_dvd_qq) (hn · (OMA.D506166.h1)) (hn · OMA.D506166.h2)
    (fun c' => by rw [← map_sub]; exact hn c' OMA.D506166.h3 ) ?_ this
  intro r'
  obtain ⟨c, d, hcd⟩ | ⟨c, d, hcd⟩ := hcc (φ.symm r')
  · left
    refine ⟨φ c, φ d, ?_⟩
    apply φ.symm.injective
    simp [hcd]
  · right
    refine ⟨φ c, φ d, ?_⟩
    apply φ.symm.injective
    simp [hcd]
