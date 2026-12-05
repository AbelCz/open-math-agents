import OMAStatements.S_arxiv_2007_01660

-- Problem: On Extensions of Yang-Mills-Type Theories, Their Spaces and Their Categories
-- Upstream: formal-conjectures statements/arxiv-2007.01660.lean:0 (declaration OMA.S_arxiv_2007_01660.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_arxiv_2007_01660 Set in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2007_01660.main) := by
  intro h
  let _ : MulAction Unit ℝ := { smul := fun _ a => a, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  have hE := h PUnit ℝ PUnit Unit PUnit PUnit PUnit ℝ ℝ (MonoidHom.id PUnit)
    (fun _ _ v => v) (fun _ => (0:ℝ)) (LinearMap.mul ℝ ℝ) LinearMap.id
    (fun _ _ => id) ⟨0, fun _ _ => rfl⟩
  unfold Embedding at hE
  obtain ⟨R, Γ, _, _, _, add, module, _, _, hsum, _⟩ := hE
  let d := full {a : ℝ | ∀ (p v : PUnit.{1}), v = v} (fun (h : Unit) (a : ℝ) => h • a)
  letI : AddCommGroup (Extension (ymtAction (fun _ : PUnit => (0:ℝ)) (LinearMap.mul ℝ ℝ) LinearMap.id)
        (fun (h : Unit) (a : ℝ) => h • a) d.val) := add d
  let mk (U : Set ↥d.val) (hU : U.Nonempty) :
      Extension (ymtAction (fun _ : PUnit => (0:ℝ)) (LinearMap.mul ℝ ℝ) LinearMap.id)
        (fun (h : Unit) (a : ℝ) => h • a) d.val :=
    { correctionDomain := U, nonempty := hU, extendedAction := fun _ => 0,
      gaugeInvariant := fun _ _ _ => rfl, correction := fun _ => 0, delta := fun _ => 0,
      agrees := by intro a; simp [ymtAction] }
  let a0 : ↥d.val := ⟨0, mem_univ _⟩
  let a1 : ↥d.val := ⟨1, mem_univ _⟩
  have h01 : a0 ≠ a1 := by
    intro h; have := congrArg Subtype.val h; simp [a0, a1] at this
  let x := mk {a0} ⟨a0, rfl⟩
  let y := mk {a0, a1} ⟨a0, by simp⟩
  let y' := mk {a0} ⟨a0, rfl⟩
  have e1 : x + y = x := by
    refine hsum d x y x ⟨fun a => by simp [x, y, mk], ?_, ?_⟩
    · intro a
      simp [x, y, mk]
      intro h; exact Or.inl h
    · intro a hx hy hz
      simp [x, y, mk]
  have e2 : x + y' = x := by
    refine hsum d x y' x ⟨fun a => by simp [x, y', mk], ?_, ?_⟩
    · intro a
      simp [x, y', mk]
    · intro a hx hy hz
      simp [x, y', mk]
  have e3 : y = y' := add_left_cancel (e1.trans e2.symm)
  have e4 := congrArg Extension.correctionDomain e3
  have : a1 ∈ y.correctionDomain := by simp [y, mk]
  rw [e4] at this
  simp [y', mk, h01.symm] at this
