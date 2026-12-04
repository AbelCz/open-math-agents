import OMAStatements.S_mo_323880

-- Problem: Wave equation regularity
-- Upstream: formal-conjectures statements/mo-323880.lean:0 (declaration OMA.S_mo_323880.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_323880.main := by
  intro u p q f rho E hb hp hq hpde
  have h0 : (fun t => u t 0) = fun _ => (0 : ℝ) := funext fun t => (hb t).1
  have h1 : (fun t => u t 1) = fun _ => (0 : ℝ) := funext fun t => (hb t).2
  have hup : u 0 = p := funext hp
  have e0 := hq 0
  have e1 := hq 1
  have f0 := hpde 0
  have f1 := hpde 1
  rw [h0] at e0 f0
  rw [h1] at e1 f1
  rw [hup] at f0 f1
  simp at e0 e1 f0 f1
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith

