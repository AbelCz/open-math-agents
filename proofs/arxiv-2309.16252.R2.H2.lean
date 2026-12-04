import OMAReductions.R_arxiv_2309_16252_R2
import Mathlib

-- Step arxiv-2309.16252.R2.H2: hypothesis H2 of reduction arxiv-2309.16252.R2
-- Credit: @AbelCz
-- H2 := ∀ (Γ : Type) [Group Γ], Group.FG Γ → commutator Γ = ⊤ →     ∃ (P : Type) (_ : Group P), Group.FG P ∧ commutator P = ⊤ ∧       ∃ p : P →* Γ, Function.Surjective p ∧         ∀ (A B : Type) [Group A] [Group B] (q : A →* B) (f : Γ →* B),           Function.Surjective q → q.ker ≤ Subgroup.center A →           commutator A = ⊤ → Function.Surjective f →           ∃ g : P →* A, Function.Surjective g ∧ q.comp g = f.comp p

namespace OMA.UCE2309

open scoped commutatorElement

theorem comm_le_of_central {G : Type*} [Group G] (H : Subgroup G)
    (h : ∀ g : G, ∃ k ∈ H, ∃ z ∈ Subgroup.center G, g = k * z) :
    commutator G ≤ ⁅H, H⁆ := by
  rw [commutator_def, Subgroup.commutator_le]
  intro g1 _ g2 _
  obtain ⟨k1, hk1, z1, hz1, rfl⟩ := h g1
  obtain ⟨k2, hk2, z2, hz2, rfl⟩ := h g2
  rw [Subgroup.mem_center_iff] at hz1 hz2
  have e1 : ∀ g : G, ⁅k1 * z1, g⁆ = ⁅k1, g⁆ := by
    intro g
    simp only [commutatorElement_def]
    have a1 : k1 * z1 * g * (k1 * z1)⁻¹ * g⁻¹ = k1 * (z1 * g) * z1⁻¹ * k1⁻¹ * g⁻¹ := by group
    rw [a1, ← hz1 g]
    group
  have e2 : ⁅k1, k2 * z2⁆ = ⁅k1, k2⁆ := by
    simp only [commutatorElement_def]
    have a1 : k1 * (k2 * z2) * k1⁻¹ * (k2 * z2)⁻¹ = k1 * k2 * (z2 * k1⁻¹) * z2⁻¹ * k2⁻¹ := by
      group
    rw [a1, ← hz2 k1⁻¹]
    group
  have e : ⁅k1 * z1, k2 * z2⁆ = ⁅k1, k2⁆ := by rw [e1, e2]
  rw [e]
  exact Subgroup.commutator_mem_commutator hk1 hk2

theorem eq_top_of_central {G : Type*} [Group G] (H : Subgroup G)
    (h : ∀ g : G, ∃ k ∈ H, ∃ z ∈ Subgroup.center G, g = k * z)
    (hG : commutator G = ⊤) : H = ⊤ := by
  have h1 := comm_le_of_central H h
  have h2 : ⁅H, H⁆ ≤ H := by
    rw [Subgroup.commutator_le]
    intro a ha b hb
    rw [commutatorElement_def]
    exact H.mul_mem (H.mul_mem (H.mul_mem ha hb) (H.inv_mem ha)) (H.inv_mem hb)
  rw [hG] at h1
  exact top_le_iff.mp (h1.trans h2)

theorem fg_of_central {P Γ : Type*} [Group P] [Group Γ] (p : P →* Γ)
    (hp : Function.Surjective p) (hker : p.ker ≤ Subgroup.center P)
    (hP : commutator P = ⊤) (hΓ : Group.FG Γ) : Group.FG P := by
  obtain ⟨S, hS, hfin⟩ := Group.fg_iff.mp hΓ
  refine Group.fg_iff.mpr ⟨Function.surjInv hp '' S, ?_, hfin.image _⟩
  apply eq_top_of_central _ _ hP
  intro x
  have hx : p x ∈ (Subgroup.closure (Function.surjInv hp '' S)).map p := by
    rw [MonoidHom.map_closure, Set.image_image]
    simp only [Function.surjInv_eq hp, Set.image_id']
    rw [hS]
    exact Subgroup.mem_top _
  obtain ⟨w, hw, hwx⟩ := hx
  refine ⟨w, hw, w⁻¹ * x, hker ?_, by group⟩
  rw [MonoidHom.mem_ker, map_mul, map_inv, hwx]
  group

section
variable {F Γ : Type} [Group F] [Group Γ] (π : F →* Γ)

def N : Subgroup F := ⁅(⊤ : Subgroup F), π.ker⁆

instance instNormalN : (N π).Normal := by
  unfold N
  infer_instance

theorem N_le : N π ≤ π.ker := Subgroup.commutator_le_right _ _

def rho : F ⧸ N π →* Γ := QuotientGroup.lift (N π) π (N_le π)

theorem rho_mk (w : F) : rho π (QuotientGroup.mk w) = π w := rfl

theorem rho_surj (hπ : Function.Surjective π) : Function.Surjective (rho π) := by
  intro γ
  obtain ⟨w, rfl⟩ := hπ γ
  exact ⟨QuotientGroup.mk w, rfl⟩

theorem ker_rho_le : (rho π).ker ≤ Subgroup.center (F ⧸ N π) := by
  intro x hx
  induction x using QuotientGroup.induction_on with
  | H w =>
    rw [MonoidHom.mem_ker, rho_mk] at hx
    rw [Subgroup.mem_center_iff]
    intro g
    induction g using QuotientGroup.induction_on with
    | H v =>
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
      have e : (v * w)⁻¹ * (w * v) = ⁅w⁻¹, v⁻¹⁆ := by
        rw [commutatorElement_def]; group
      rw [e]
      unfold N
      rw [Subgroup.commutator_comm]
      exact Subgroup.commutator_mem_commutator (π.ker.inv_mem hx) (Subgroup.mem_top _)

def K : Subgroup (F ⧸ N π) := commutator (F ⧸ N π)

def pp : K π →* Γ := (rho π).comp (K π).subtype

theorem pp_surj (hπ : Function.Surjective π) (hΓ : commutator Γ = ⊤) :
    Function.Surjective (pp π) := by
  intro γ
  have h : γ ∈ (K π).map (rho π) := by
    unfold K
    rw [commutator_def, Subgroup.map_commutator, ← MonoidHom.range_eq_map,
      MonoidHom.range_eq_top.mpr (rho_surj π hπ), ← commutator_def, hΓ]
    exact Subgroup.mem_top _
  obtain ⟨k, hk, rfl⟩ := h
  exact ⟨⟨k, hk⟩, rfl⟩

theorem decomp (hπ : Function.Surjective π) (hΓ : commutator Γ = ⊤) (x : F ⧸ N π) :
    ∃ k ∈ K π, ∃ z ∈ Subgroup.center (F ⧸ N π), x = k * z := by
  obtain ⟨k, hk⟩ := pp_surj π hπ hΓ (rho π x)
  refine ⟨k.1, k.2, k.1⁻¹ * x, ker_rho_le π ?_, by group⟩
  have hk' : rho π k.1 = rho π x := hk
  rw [MonoidHom.mem_ker, map_mul, map_inv, hk']
  group

theorem K_perfect (hπ : Function.Surjective π) (hΓ : commutator Γ = ⊤) :
    commutator (K π) = ⊤ := by
  have h1 : K π ≤ ⁅K π, K π⁆ := comm_le_of_central (K π) (decomp π hπ hΓ)
  have h2 : (commutator (K π)).map (K π).subtype = ⁅K π, K π⁆ := by
    rw [commutator_def, Subgroup.map_commutator, ← MonoidHom.range_eq_map,
      Subgroup.range_subtype]
  rw [eq_top_iff]
  intro x _
  have hx : x.1 ∈ (commutator (K π)).map (K π).subtype := by
    rw [h2]; exact h1 x.2
  obtain ⟨y, hy, hyx⟩ := hx
  have : y = x := Subtype.ext hyx
  rw [← this]; exact hy

theorem ker_pp_le : (pp π).ker ≤ Subgroup.center (K π) := by
  intro x hx
  have h : x.1 ∈ Subgroup.center (F ⧸ N π) := ker_rho_le π hx
  rw [Subgroup.mem_center_iff] at h ⊢
  intro g
  exact Subtype.ext (h g.1)

theorem lift_exists {A B : Type} [Group A] [Group B] (q : A →* B) (f : Γ →* B)
    (hq : q.ker ≤ Subgroup.center A) (φ : F →* A) (hφ : q.comp φ = f.comp π) :
    ∃ ψ : F ⧸ N π →* A, q.comp ψ = f.comp (rho π) := by
  have hN : N π ≤ φ.ker := by
    unfold N
    rw [Subgroup.commutator_le]
    intro g1 _ g2 hg2
    have hc : φ g2 ∈ Subgroup.center A := by
      apply hq
      rw [MonoidHom.mem_ker]
      have := DFunLike.congr_fun hφ g2
      simp only [MonoidHom.comp_apply] at this
      rw [this, MonoidHom.mem_ker.mp hg2, map_one]
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact (Subgroup.mem_center_iff.mp hc (φ g1))
  refine ⟨QuotientGroup.lift (N π) φ hN, ?_⟩
  apply QuotientGroup.monoidHom_ext
  ext w
  exact DFunLike.congr_fun hφ w

end

theorem main (Γ : Type) [Group Γ] (hfg : Group.FG Γ) (hΓ : commutator Γ = ⊤) :
    ∃ (P : Type) (_ : Group P), Group.FG P ∧ commutator P = ⊤ ∧
      ∃ p : P →* Γ, Function.Surjective p ∧
        ∀ (A B : Type) [Group A] [Group B] (q : A →* B) (f : Γ →* B),
          Function.Surjective q → q.ker ≤ Subgroup.center A →
          commutator A = ⊤ → Function.Surjective f →
          ∃ g : P →* A, Function.Surjective g ∧ q.comp g = f.comp p := by
  let π : FreeGroup Γ →* Γ := FreeGroup.lift id
  have hπ : Function.Surjective π := fun γ => ⟨FreeGroup.of γ, by simp [π]⟩
  have hps := pp_surj π hπ hΓ
  have hperf := K_perfect π hπ hΓ
  refine ⟨K π, inferInstance, fg_of_central (pp π) hps (ker_pp_le π) hperf hfg, hperf,
    pp π, hps, ?_⟩
  intro A B _ _ q f hqs hq hA hf
  let φ : FreeGroup Γ →* A := FreeGroup.lift (fun γ => Function.surjInv hqs (f γ))
  have hφ : q.comp φ = f.comp π := by
    ext γ
    simp [φ, π, Function.surjInv_eq hqs]
  obtain ⟨ψ, hψ⟩ := lift_exists π q f hq φ hφ
  have hcomp : q.comp (ψ.comp (K π).subtype) = f.comp (pp π) := by
    ext k
    exact DFunLike.congr_fun hψ k.1
  refine ⟨ψ.comp (K π).subtype, ?_, hcomp⟩
  rw [← MonoidHom.range_eq_top]
  apply eq_top_of_central _ _ hA
  intro a
  obtain ⟨γ, hγ⟩ := hf (q a)
  obtain ⟨k, hk⟩ := hps γ
  refine ⟨ψ.comp (K π).subtype k, ⟨k, rfl⟩, (ψ.comp (K π).subtype k)⁻¹ * a, hq ?_, by group⟩
  have h1 : q (ψ.comp (K π).subtype k) = f (pp π k) := DFunLike.congr_fun hcomp k
  rw [MonoidHom.mem_ker, map_mul, map_inv, h1, hk, hγ]
  group

end OMA.UCE2309

theorem OMA.solution : OMA.R_arxiv_2309_16252_R2.H2 := by
  intro Γ _ hfg hΓ
  exact OMA.UCE2309.main Γ hfg hΓ
