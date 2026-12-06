import OMAStatements.S_arxiv_2002_03615

open Dynamics OMA.S_arxiv_2002_03615 Filter

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_03615.main := by
  intro X _ _ f hent ε hε
  obtain ⟨b, hb0, hb1, hcov⟩ := hent
  obtain ⟨C, hC, hS⟩ := hcov (ε / 2) (by positivity)
  -- choose n with n^(1-b) > C
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - b)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n, hn⟩ := (hlim.eventually_gt_atTop C).and (eventually_ge_atTop 1) |>.exists
  obtain ⟨hnC, hn1⟩ := hn
  refine ⟨n, by omega, ?_⟩
  intro x
  by_contra hcon
  push Not at hcon
  -- no return for x; derive contradiction
  obtain ⟨S, hSc, hScard⟩ := hS n (by omega)
  -- points p t
  set g : X → X := ⇑f.symm with hg
  have hfg : ∀ t : ℕ, f^[t] (g^[t] x) = x := by
    intro t
    have : Function.LeftInverse f g := f.right_inv
    exact (this.iterate t) x
  have hpt : ∀ t : ℕ, g^[t] x ∈ (Set.univ : Set X) := fun _ => trivial
  have hex : ∀ t : Fin n, ∃ s ∈ S, ∀ i < n, dist (f^[i] (g^[t] x)) (f^[i] s) < ε / 2 := by
    intro t
    obtain ⟨s, hs, hrel⟩ := hSc (hpt t)
    refine ⟨s, by exact_mod_cast hs, ?_⟩
    have := mem_dynEntourage.mp hrel
    intro i hi
    simpa using this i hi
  choose φ hφS hφ using hex
  have key : ∀ t t' : Fin n, t' < t → φ t ≠ φ t' := by
    intro t t' hlt htt
    have h1 := hφ t t t.2
    have h2 := hφ t' t t.2
    rw [← htt] at h2
    rw [hfg] at h1
    have h3 : f^[(t:ℕ)] (g^[(t':ℕ)] x) = f^[(t:ℕ) - t'] x := by
      have : (t:ℕ) = ((t:ℕ) - t') + t' := by omega
      conv_lhs => rw [this, Function.iterate_add_apply, hfg]
    rw [h3] at h2
    have hlt' : (t:ℕ) - t' ≤ n := by omega
    have hpos : 0 < (t:ℕ) - t' := by omega
    have := hcon ((t:ℕ) - t') hpos hlt'
    have h4 : dist x (f^[(t:ℕ) - t'] x) < ε := by
      calc dist x (f^[(t:ℕ) - t'] x) ≤ dist x (f^[t] (φ t)) + dist (f^[t] (φ t)) (f^[(t:ℕ) - t'] x) :=
            dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := by
            apply add_lt_add
            · exact h1
            · rw [dist_comm]; exact h2
        _ = ε := by ring
    linarith
  have hinj : Function.Injective φ := by
    intro t t' htt
    rcases lt_trichotomy t t' with h | h | h
    · exact absurd htt.symm (key t' t h)
    · exact h
    · exact absurd htt (key t t' h)
  have hcard : n ≤ S.card := by
    have := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin n))) (t := S) (fun t => φ t)
      (fun t _ => hφS t) (fun a _ b _ h => hinj h)
    simpa using this
  have h5 : (S.card : ℝ) ≤ C * (n : ℝ) ^ b := hScard
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have h6 : C < (n : ℝ) ^ (1 - b) := hnC
  have h7 : (n : ℝ) ^ (1 - b) * (n : ℝ) ^ b = n := by
    rw [← Real.rpow_add hnpos]; simp
  have h8 : C * (n : ℝ) ^ b < n := by
    have hb : 0 < (n : ℝ) ^ b := Real.rpow_pos_of_pos hnpos b
    nlinarith
  have : (n : ℝ) ≤ S.card := by exact_mod_cast hcard
  linarith
