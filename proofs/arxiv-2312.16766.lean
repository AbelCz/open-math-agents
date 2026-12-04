import OMAStatements.S_arxiv_2312_16766

namespace OMA.Fab

open OMA.S_arxiv_2312_16766

abbrev W (k : ℕ) := Fin (k + 1) → Sl

def get {k : ℕ} (v : W k) (i : ℕ) : Sl := if h : i < k + 1 then v ⟨i, h⟩ else 0

lemma get_add {k : ℕ} (v w : W k) (i : ℕ) : get (v + w) i = get v i + get w i := by
  unfold get; split_ifs <;> simp

lemma get_smul {k : ℕ} (c : ℂ) (v : W k) (i : ℕ) : get (c • v) i = c • get v i := by
  unfold get; split_ifs <;> simp

lemma get_fin {k : ℕ} (v : W k) (j : Fin (k + 1)) : get v j.val = v j := by
  unfold get; rw [dif_pos j.isLt]

def actB (k n : ℕ) : Sl →ₗ[ℂ] Module.End ℂ (W k) :=
  LinearMap.mk₂ ℂ (fun x v j => if n ≤ j.val then ⁅x, get v (j.val - n)⁆ else 0)
    (by intro x y v; funext j; simp only [Pi.add_apply]; split_ifs <;> simp)
    (by intro c x v; funext j; simp only [Pi.smul_apply]; split_ifs <;> simp)
    (by intro x v w; funext j; simp only [Pi.add_apply, get_add]; split_ifs <;> simp)
    (by intro c x v; funext j; simp only [Pi.smul_apply, get_smul]; split_ifs <;> simp)

lemma actB_apply (k n : ℕ) (x : Sl) (v : W k) (j : Fin (k + 1)) :
    actB k n x v j = if n ≤ j.val then ⁅x, get v (j.val - n)⁆ else 0 := rfl

lemma get_actB (k n : ℕ) (x : Sl) (v : W k) (i : ℕ) :
    get (actB k n x v) i = if n ≤ i ∧ i < k + 1 then ⁅x, get v (i - n)⁆ else 0 := by
  by_cases hi : i < k + 1
  · rw [get, dif_pos hi, actB_apply]
    by_cases hn : n ≤ i <;> simp [hn, hi]
  · rw [get, dif_neg hi]; simp [hi]

def projB (k : ℕ) (i : ℤ) : Module.End ℂ (W k) where
  toFun v j := if (j.val : ℤ) - k = i then v j else 0
  map_add' v w := by funext j; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c v := by funext j; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

lemma projB_apply (k : ℕ) (i : ℤ) (v : W k) (j : Fin (k + 1)) :
    projB k i v j = if (j.val : ℤ) - k = i then v j else 0 := rfl

lemma get_projB (k : ℕ) (i : ℤ) (v : W k) (a : ℕ) :
    get (projB k i v) a = if (a : ℤ) - k = i then get v a else 0 := by
  by_cases ha : a < k + 1
  · rw [get, dif_pos ha, projB_apply, get, dif_pos ha]
  · rw [get, dif_neg ha, get, dif_neg ha]; simp

noncomputable def B (k : ℕ) : Rep where
  V := W k
  proj := projB k
  orthogonal i j v := by
    funext a
    by_cases h : i = j
    · subst h; simp only [projB_apply, if_true]; split_ifs <;> rfl
    · simp only [projB_apply, if_neg h, Pi.zero_apply]
      split_ifs with h1 h2
      · exact absurd (h1.symm.trans h2) h
      · rfl
      · rfl
  grading := by
    refine ⟨Finset.image (fun j : Fin (k + 1) => (j.val : ℤ) - k) Finset.univ, ?_, ?_⟩
    · intro i hi
      refine LinearMap.ext fun v => funext fun j => ?_
      rw [projB_apply, if_neg]
      · rfl
      · intro h
        exact hi (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h⟩)
    · intro v
      funext j
      rw [Finset.sum_apply]
      simp only [projB_apply]
      rw [Finset.sum_ite_eq]
      rw [if_pos (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)]
  act := actB k
  shifts n x j v := by
    funext a
    rw [projB_apply, actB_apply, actB_apply]
    by_cases hn : n ≤ a.val
    · rw [if_pos hn, if_pos hn, get_projB]
      have : (((a.val - n : ℕ) : ℤ) - k = j - n) ↔ ((a.val : ℤ) - k = j) := by omega
      by_cases hj : (a.val : ℤ) - k = j
      · rw [if_pos hj, if_pos (this.mpr hj)]
      · rw [if_neg hj, if_neg (fun h => hj (this.mp h)), lie_zero]
    · rw [if_neg hn, if_neg hn]; simp
  bracket m n x y v := by
    funext a
    rw [Pi.sub_apply, actB_apply, actB_apply, actB_apply, get_actB, get_actB]
    by_cases h : m + n ≤ a.val
    · have h1 : m ≤ a.val := by omega
      have h2 : n ≤ a.val := by omega
      have h3 : n ≤ a.val - m ∧ a.val - m < k + 1 := by omega
      have h4 : m ≤ a.val - n ∧ a.val - n < k + 1 := by omega
      have e1 : a.val - m - n = a.val - (m + n) := by omega
      have e2 : a.val - n - m = a.val - (m + n) := by omega
      rw [if_pos h, if_pos h1, if_pos h2, if_pos h3, if_pos h4, e1, e2, lie_lie]
    · rw [if_neg h]
      have h3 : ¬ (m ≤ a.val ∧ (n ≤ a.val - m ∧ a.val - m < k + 1)) := by omega
      have h4 : ¬ (n ≤ a.val ∧ (m ≤ a.val - n ∧ a.val - n < k + 1)) := by omega
      by_cases h1 : m ≤ a.val
      · have : ¬ (n ≤ a.val - m ∧ a.val - m < k + 1) := fun hh => h3 ⟨h1, hh⟩
        rw [if_pos h1, if_neg this, lie_zero]
        by_cases h2 : n ≤ a.val
        · have : ¬ (m ≤ a.val - n ∧ a.val - n < k + 1) := fun hh => h4 ⟨h2, hh⟩
          rw [if_pos h2, if_neg this, lie_zero, sub_zero]
        · rw [if_neg h2, sub_zero]
      · rw [if_neg h1]
        by_cases h2 : n ≤ a.val
        · have : ¬ (m ≤ a.val - n ∧ a.val - n < k + 1) := fun hh => h4 ⟨h2, hh⟩
          rw [if_pos h2, if_neg this, lie_zero, sub_zero]
        · rw [if_neg h2, sub_zero]

def uMap (k : ℕ) : W 0 →ₗ[ℂ] W k where
  toFun v j := if j.val = k then v 0 else 0
  map_add' v w := by funext j; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c v := by
    funext j; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

lemma uMap_apply (k : ℕ) (v : W 0) (j : Fin (k + 1)) :
    uMap k v j = if j.val = k then v 0 else 0 := rfl

lemma get_uMap (k : ℕ) (v : W 0) (i : ℕ) : get (uMap k v) i = if i = k then v 0 else 0 := by
  unfold get
  split_ifs with h1 h2 h2
  · rw [uMap_apply, if_pos h2]
  · rw [uMap_apply, if_neg h2]
  · omega
  · rfl

lemma uMap_proj (k : ℕ) (i : ℤ) (v : W 0) : uMap k (projB 0 i v) = projB k i (uMap k v) := by
  funext j
  rw [uMap_apply, projB_apply, projB_apply, uMap_apply]
  by_cases hj : j.val = k
  · have : (((0 : Fin (0 + 1)).val : ℤ) - (0 : ℕ) = i) ↔ ((j.val : ℤ) - k = i) := by
      simp [hj]
    rw [if_pos hj, if_pos hj]
    by_cases hi : (j.val : ℤ) - k = i
    · rw [if_pos hi, if_pos (this.mpr hi)]
    · rw [if_neg hi, if_neg (fun h => hi (this.mp h))]
  · rw [if_neg hj, if_neg hj, ite_self]

lemma uMap_act (k n : ℕ) (x : Sl) (v : W 0) : uMap k (actB 0 n x v) = actB k n x (uMap k v) := by
  funext j
  rw [uMap_apply, actB_apply, actB_apply, get_uMap]
  have hj := j.isLt
  by_cases hn : n = 0
  · subst hn
    have e : get v ((0 : Fin (0 + 1)).val - 0) = v 0 := get_fin v 0
    rw [if_pos (Nat.zero_le _), if_pos (Nat.zero_le _), e, Nat.sub_zero]
    by_cases hjk : j.val = k
    · rw [if_pos hjk, if_pos hjk]
    · rw [if_neg hjk, if_neg hjk, lie_zero]
  · have h0 : ¬ n ≤ (0 : Fin (0 + 1)).val := by
      have : (0 : Fin (0 + 1)).val = 0 := rfl
      omega
    rw [if_neg h0, ite_self]
    by_cases hnj : n ≤ j.val
    · rw [if_pos hnj, if_neg (show ¬ (j.val - n = k) by omega), lie_zero]
    · rw [if_neg hnj]

noncomputable def u (k : ℕ) : Hom (B 0) (B k) where
  map := uMap k
  grade := uMap_proj k
  equivariant := uMap_act k

lemma uMap_inj (k : ℕ) : Function.Injective (uMap k) := by
  intro v w h
  have h1 := congrFun h ⟨k, by omega⟩
  rw [uMap_apply, uMap_apply, if_pos rfl, if_pos rfl] at h1
  funext a
  have ha : a = 0 := Fin.ext (by omega)
  rw [ha, h1]

lemma exists_bracket : ∃ x y : Sl, ⁅x, y⁆ ≠ 0 := by
  by_contra hcon
  simp only [not_exists, not_not] at hcon
  have hab : IsLieAbelian Sl := ⟨hcon⟩
  exact LieAlgebra.SpecialLinear.sl_non_abelian (Fin 2) ℂ (by simp) hab

def v0 (k : ℕ) (y : Sl) : W k := fun j => if j.val = 0 then y else 0

lemma proj_v0 (k : ℕ) (y : Sl) : projB k (-(k : ℤ)) (v0 k y) = v0 k y := by
  funext j
  rw [projB_apply]
  by_cases hj : j.val = 0
  · rw [if_pos (by omega)]
  · rw [if_neg (by omega)]; unfold v0; rw [if_neg hj]

lemma act_v0 (k : ℕ) (x y : Sl) : actB k k x (v0 k y) = uMap k (fun _ => ⁅x, y⁆) := by
  funext j
  rw [actB_apply, uMap_apply]
  have hj := j.isLt
  by_cases hjk : j.val = k
  · have : get (v0 k y) (j.val - k) = y := by
      unfold get v0
      rw [dif_pos (by omega), if_pos (by simp; omega)]
    rw [if_pos (by omega), if_pos hjk, this]
  · rw [if_neg (by omega), if_neg hjk]

lemma not_enough : ¬ EnoughInjectives := by
  intro h
  obtain ⟨I, f, hf, hI⟩ := h (B 0)
  obtain ⟨S, hS0, -⟩ := I.grading
  obtain ⟨m, hm⟩ := S.bddBelow
  have hk : (-((m.natAbs + 1 : ℕ) : ℤ)) ∉ S := by
    intro hmem
    have := hm hmem
    omega
  generalize m.natAbs + 1 = k at hk
  have hp : I.proj (-(k : ℤ)) = 0 := hS0 _ hk
  obtain ⟨g, hg⟩ := hI (B 0) (B k) (u k) f (uMap_inj k)
  obtain ⟨x, y, hxy⟩ := exists_bracket
  have h2 : g.map (v0 k y) = 0 := by
    have := g.grade (-(k : ℤ)) (v0 k y)
    rw [hp] at this
    rw [← proj_v0 k y]
    exact this
  let c : (B 0).V := ((fun _ => ⁅x, y⁆) : W 0)
  have e3 : (u k).map c = (B k).act k x (v0 k y) := (act_v0 k x y).symm
  have h4 : f.map c = 0 := by
    have t := g.equivariant k x (v0 k y)
    rw [h2, map_zero] at t
    exact (hg c).symm.trans ((congrArg g.map e3).trans t)
  have h5 : c = 0 := hf (h4.trans (map_zero f.map).symm)
  exact hxy (congrFun h5 0)

end OMA.Fab

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2312_16766.main) := by
  rintro ⟨c⟩
  exact OMA.Fab.not_enough c.enoughInjectives
