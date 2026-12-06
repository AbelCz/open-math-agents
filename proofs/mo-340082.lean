import OMAStatements.S_mo_340082

def tau (p j : ℕ) : ℕ :=
  if p % 2 = 1 then j else if j < p / 2 then j else if j = p - 1 then p / 2 else j + 1

def mix (p a b : ℕ) : ℕ := if a + b < p then a + b else a + b - p

lemma tau_lt (p j : ℕ) (h : j < p) : tau p j < p := by
  unfold tau; split_ifs <;> omega

lemma tau_inj (p a b : ℕ) (ha : a < p) (hb : b < p) (h : tau p a = tau p b) : a = b := by
  unfold tau at h; split_ifs at h <;> omega

lemma mix_lt (p a b : ℕ) (ha : a < p) (hb : b < p) : mix p a b < p := by
  unfold mix; split_ifs <;> omega

lemma mix_inj1 (p a a' b : ℕ) (ha : a < p) (ha' : a' < p) (hb : b < p)
    (h : mix p a b = mix p a' b) : a = a' := by
  unfold mix at h; split_ifs at h <;> omega

lemma mix_inj2 (p a b b' : ℕ) (ha : a < p) (hb : b < p) (hb' : b' < p)
    (h : mix p a b = mix p a b') : b = b' := by
  unfold mix at h; split_ifs at h <;> omega

lemma diag_inj (p a b : ℕ) (ha : a + 1 < p) (hb : b + 1 < p)
    (h : mix p a (tau p a) = mix p b (tau p b)) : a = b := by
  unfold mix tau at h; split_ifs at h <;> omega

theorem OMA.solution : type_of% @OMA.S_mo_340082.main := by
  intro m n p hm hn hmn hp
  have hp0 : 0 < p := by omega
  refine ⟨fun i j => ⟨mix p i.val (tau p j.val),
    mix_lt p _ _ (by omega) (tau_lt p _ (by omega))⟩, ?_, ?_, ?_⟩
  · intro i j k h
    have h := Fin.mk.inj h
    exact Fin.ext (tau_inj p _ _ (by omega) (by omega)
      (mix_inj2 p _ _ _ (by omega) (tau_lt p _ (by omega)) (tau_lt p _ (by omega)) h))
  · intro j i k h
    have h := Fin.mk.inj h
    exact Fin.ext (mix_inj1 p _ _ _ (by omega) (by omega) (tau_lt p _ (by omega)) h)
  · intro a b h
    have h := Fin.mk.inj h
    simp only [Fin.coe_castLE] at h
    exact Fin.ext (diag_inj p _ _ (by omega) (by omega) h)
