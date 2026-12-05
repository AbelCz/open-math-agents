import OMAStatements.S_mo_432854

theorem OMA.solution : type_of% @OMA.S_mo_432854.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro a a' h
    funext i
    fin_cases i
    · simpa [OMA.S_mo_432854.plane] using congrFun h 0
    · simpa [OMA.S_mo_432854.plane] using congrFun h 1
    · simpa [OMA.S_mo_432854.plane] using congrFun h 2
  · intro b b' h
    funext i
    fin_cases i
    · simpa [OMA.S_mo_432854.line] using congrFun h 3
    · simpa [OMA.S_mo_432854.line] using congrFun h 4
  · intro a b h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    have h3 := congrFun h 3
    have h4 := congrFun h 4
    simp [OMA.S_mo_432854.plane, OMA.S_mo_432854.line] at h0 h1 h2 h3 h4
    constructor
    · funext i; fin_cases i <;> simp [h0, h1, h2]
    · funext i; fin_cases i <;> simp [← h3, ← h4]
