import OMAStatements.S_arxiv_2403_19804

-- Problem: An explicit description for quiver Grassmannians of the Kronecker quiver
-- Upstream: formal-conjectures statements/arxiv-2403.19804.lean:0 (declaration OMA.S_arxiv_2403_19804.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace Son65
open OMA.S_arxiv_2403_19804

def Ok : Bool → List ℕ → Prop
  | _, [] => True
  | _, [_] => True
  | b, a :: c :: l => (if b then c < a else c ≤ a) ∧ Ok (!b) (c :: l)

lemma C_iff (η : ℕ) (l : List ℕ) :
    (∀ i (h : i + 1 < l.length), if Even (i + η) then l[i + 1] < l[i] else l[i + 1] ≤ l[i]) ↔
      Ok (decide (Even η)) l := by
  induction l generalizing η with
  | nil => simp [Ok]
  | cons a l ih =>
    cases l with
    | nil => simp [Ok]
    | cons c r =>
      have key := ih (η + 1)
      simp only [Ok]
      constructor
      · intro H
        refine ⟨?_, ?_⟩
        · have := H 0 (by simp)
          by_cases he : Even η <;> simpa [he] using this
        · have e : decide (Even (η + 1)) = !decide (Even η) := by
            by_cases hh : Even η <;> simp [Nat.even_add_one, hh]
          rw [← e, ← key]
          intro i h
          have := H (i + 1) (by simpa using h)
          have e2 : i + 1 + η = i + (η + 1) := by omega
          simpa [e2] using this
      · rintro ⟨h0, h1⟩ i hi
        have e : decide (Even (η + 1)) = !decide (Even η) := by
          by_cases hh : Even η <;> simp [Nat.even_add_one, hh]
        rw [← e, ← key] at h1
        cases i with
        | zero =>
          by_cases he : Even η <;> simpa [he] using h0
        | succ i =>
          have := h1 i (by simpa using hi)
          have e2 : i + 1 + η = i + (η + 1) := by omega
          simpa [e2] using this

lemma Ok_le (l : List ℕ) : ∀ (b : Bool) (v : ℕ), Ok b l → l.head? = some v → ∀ m ∈ l, m ≤ v := by
  induction l with
  | nil => simp
  | cons a r ih =>
    intro b v hok hh m hm
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    cases r with
    | nil => simp at hm; omega
    | cons c r' =>
      simp only [Ok] at hok
      obtain ⟨h1, h2⟩ := hok
      have h3 : c ≤ a := by cases b <;> simp at h1 <;> omega
      have := ih (!b) c h2 rfl
      rcases List.mem_cons.1 hm with h | h
      · omega
      · have := this m h; omega

lemma Ok_len (ν : ℕ) (l : List ℕ) : ∀ (b : Bool) (v : ℕ), Ok b l → l.head? = some v →
    (∀ m ∈ l, ν ≤ m) → l.length ≤ 2 * (v - ν) + (if b then 1 else 2) := by
  induction l with
  | nil => simp
  | cons a r ih =>
    intro b v hok hh hν
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    cases r with
    | nil => cases b <;> simp
    | cons c r' =>
      simp only [Ok] at hok
      obtain ⟨h1, h2⟩ := hok
      have hc : ν ≤ c := hν c (by simp)
      have := ih (!b) c h2 rfl (fun m hm => hν m (List.mem_cons_of_mem _ hm))
      cases b <;> simp at h1 this ⊢ <;> omega

def A (ν v : ℕ) : Set (List ℕ) := {l | l.head? = some v ∧ (∀ m ∈ l, ν ≤ m) ∧ Ok false l}
def B (ν v : ℕ) : Set (List ℕ) := {l | l.head? = some v ∧ (∀ m ∈ l, ν ≤ m) ∧ Ok true l}

lemma setA (ν v : ℕ) (hv : ν ≤ v) : A ν (v+1) =
    (fun l => (v+1) :: l.tail) '' A ν v ∪ (List.cons (v+1)) '' B ν (v+1) := by
  ext l
  constructor
  · rintro ⟨hh, hν, hok⟩
    match l, hh, hν, hok with
    | [a], hh, hν, hok =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      left
      refine ⟨[v], ⟨rfl, ?_, trivial⟩, rfl⟩
      intro m hm; simp at hm; omega
    | a :: c :: r, hh, hν, hok =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      simp only [Ok] at hok
      obtain ⟨h1, h2⟩ := hok
      simp at h1
      have hc : ν ≤ c := hν c (by simp)
      by_cases hcv : c = v + 1
      · right
        refine ⟨c :: r, ⟨by simp [hcv], fun m hm => hν m (List.mem_cons_of_mem _ hm), h2⟩, ?_⟩
        simp [hcv]
      · left
        refine ⟨v :: c :: r, ⟨rfl, ?_, ?_⟩, by simp⟩
        · intro m hm
          rcases List.mem_cons.1 hm with h | h
          · omega
          · exact hν m (List.mem_cons_of_mem _ h)
        · simp only [Ok]
          exact ⟨by simp; omega, h2⟩
  · rintro (⟨l', ⟨hh, hν, hok⟩, rfl⟩ | ⟨l', ⟨hh, hν, hok⟩, rfl⟩)
    · match l', hh, hν, hok with
      | [a], hh, hν, hok =>
        simp only [List.head?_cons, Option.some.injEq] at hh
        subst hh
        refine ⟨by simp, ?_, trivial⟩
        intro m hm; simp at hm; omega
      | a :: c :: r, hh, hν, hok =>
        simp only [List.head?_cons, Option.some.injEq] at hh
        subst hh
        simp only [Ok] at hok
        obtain ⟨h1, h2⟩ := hok
        simp at h1
        refine ⟨by simp, ?_, ?_⟩
        · intro m hm
          rcases List.mem_cons.1 hm with h | h
          · omega
          · exact hν m (List.mem_cons_of_mem _ h)
        · simp only [List.tail_cons, Ok]
          exact ⟨by simp; omega, h2⟩
    · match l', hh, hν, hok with
      | a :: r, hh, hν, hok =>
        simp only [List.head?_cons, Option.some.injEq] at hh
        subst hh
        refine ⟨by simp, ?_, ?_⟩
        · intro m hm
          rcases List.mem_cons.1 hm with h | h
          · omega
          · exact hν m h
        · simp only [Ok]
          exact ⟨by simp, hok⟩

lemma setB (ν v : ℕ) (hv : ν ≤ v) : B ν (v+1) =
    (fun l => (v+1) :: l.tail) '' B ν v ∪ (List.cons (v+1)) '' A ν v := by
  ext l
  constructor
  · rintro ⟨hh, hν, hok⟩
    match l, hh, hν, hok with
    | [a], hh, hν, hok =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      left
      refine ⟨[v], ⟨rfl, ?_, trivial⟩, rfl⟩
      intro m hm; simp at hm; omega
    | a :: c :: r, hh, hν, hok =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      simp only [Ok] at hok
      obtain ⟨h1, h2⟩ := hok
      simp at h1
      have hc : ν ≤ c := hν c (by simp)
      by_cases hcv : c = v
      · right
        subst hcv
        refine ⟨c :: r, ⟨by simp, fun m hm => hν m (List.mem_cons_of_mem _ hm), h2⟩, ?_⟩
        simp
      · left
        refine ⟨v :: c :: r, ⟨rfl, ?_, ?_⟩, by simp⟩
        · intro m hm
          rcases List.mem_cons.1 hm with h | h
          · omega
          · exact hν m (List.mem_cons_of_mem _ h)
        · simp only [Ok]
          exact ⟨by simp; omega, h2⟩
  · rintro (⟨l', ⟨hh, hν, hok⟩, rfl⟩ | ⟨l', ⟨hh, hν, hok⟩, rfl⟩)
    · match l', hh, hν, hok with
      | [a], hh, hν, hok =>
        simp only [List.head?_cons, Option.some.injEq] at hh
        subst hh
        refine ⟨by simp, ?_, trivial⟩
        intro m hm; simp at hm; omega
      | a :: c :: r, hh, hν, hok =>
        simp only [List.head?_cons, Option.some.injEq] at hh
        subst hh
        simp only [Ok] at hok
        obtain ⟨h1, h2⟩ := hok
        simp at h1
        refine ⟨by simp, ?_, ?_⟩
        · intro m hm
          rcases List.mem_cons.1 hm with h | h
          · omega
          · exact hν m (List.mem_cons_of_mem _ h)
        · simp only [List.tail_cons, Ok]
          exact ⟨by simp; omega, h2⟩
    · match l', hh, hν, hok with
      | a :: r, hh, hν, hok =>
        simp only [List.head?_cons, Option.some.injEq] at hh
        subst hh
        refine ⟨by simp, ?_, ?_⟩
        · intro m hm
          rcases List.mem_cons.1 hm with h | h
          · omega
          · exact hν m h
        · simp only [Ok]
          exact ⟨by simp, hok⟩

lemma card_union_step (S T : Set (List ℕ)) (v : ℕ) (hS : ∀ l ∈ S, l.head? = some v)
    (hSf : S.Finite) (hTf : T.Finite)
    (hdisj : ∀ l ∈ S, ∀ l' ∈ T, l.tail ≠ l') :
    ((fun l : List ℕ => (v+1) :: l.tail) '' S ∪ List.cons (v+1) '' T).ncard
      = S.ncard + T.ncard := by
  have hinj : Set.InjOn (fun l : List ℕ => (v+1) :: l.tail) S := by
    intro l1 h1 l2 h2 heq
    have e1 := hS l1 h1
    have e2 := hS l2 h2
    simp only [List.cons.injEq, true_and] at heq
    cases l1 with
    | nil => simp at e1
    | cons a t1 =>
      cases l2 with
      | nil => simp at e2
      | cons b t2 =>
        simp at e1 e2 heq
        simp [e1, e2, heq]
  have hd : Disjoint ((fun l : List ℕ => (v+1) :: l.tail) '' S) (List.cons (v+1) '' T) := by
    rw [Set.disjoint_left]
    rintro x ⟨l, hl, rfl⟩ ⟨l', hl', h⟩
    simp only [List.cons.injEq, true_and] at h
    exact hdisj l hl l' hl' h.symm
  rw [Set.ncard_union_eq hd (hSf.image _) (hTf.image _), hinj.ncard_image,
    Set.ncard_image_of_injective _ (List.cons_injective)]

lemma tail_A (ν v : ℕ) (l : List ℕ) (hl : l ∈ A ν v) (c : ℕ) (r : List ℕ) (h : l.tail = c :: r) : c ≤ v := by
  obtain ⟨hh, hν, hok⟩ := hl
  match l, hh, hok, h with
  | a :: c' :: r', hh, hok, h =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    simp only [Ok] at hok
    simp at h
    simp at hok
    omega

lemma tail_B (ν v : ℕ) (l : List ℕ) (hl : l ∈ B ν v) (c : ℕ) (r : List ℕ) (h : l.tail = c :: r) : c < v := by
  obtain ⟨hh, hν, hok⟩ := hl
  match l, hh, hok, h with
  | a :: c' :: r', hh, hok, h =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    simp only [Ok] at hok
    simp at h
    simp at hok
    omega

lemma head_A (ν v : ℕ) (l : List ℕ) (hl : l ∈ A ν v) : l.head? = some v := hl.1
lemma head_B (ν v : ℕ) (l : List ℕ) (hl : l ∈ B ν v) : l.head? = some v := hl.1

lemma A0 (ν : ℕ) : A ν ν = {[ν], [ν, ν]} := by
  ext l
  constructor
  · intro hl
    obtain ⟨hh, hν, hok⟩ := hl
    have hle := Ok_le l false ν hok hh
    have hlen := Ok_len ν l false ν hok hh hν
    match l, hh, hν, hok, hle, hlen with
    | [a], hh, hν, hok, hle, hlen => simp at hh; simp [hh]
    | [a, c], hh, hν, hok, hle, hlen =>
      simp at hh
      have := hν c (by simp)
      have := hle c (by simp)
      simp; omega
    | a :: c :: d :: r, hh, hν, hok, hle, hlen => simp at hlen
  · rintro (rfl | rfl)
    · exact ⟨rfl, by simp, trivial⟩
    · exact ⟨rfl, by simp, by simp [Ok]⟩

lemma B0 (ν : ℕ) : B ν ν = {[ν]} := by
  ext l
  constructor
  · intro hl
    obtain ⟨hh, hν, hok⟩ := hl
    have hle := Ok_le l true ν hok hh
    have hlen := Ok_len ν l true ν hok hh hν
    match l, hh, hν, hok, hle, hlen with
    | [a], hh, hν, hok, hle, hlen => simp at hh; simp [hh]
    | a :: c :: r, hh, hν, hok, hle, hlen => simp at hlen
  · rintro rfl
    exact ⟨rfl, by simp, trivial⟩

lemma count (ν : ℕ) : ∀ d, (A ν (ν+d)).Finite ∧ (B ν (ν+d)).Finite ∧
    (A ν (ν+d)).ncard = Nat.fib (2*d+3) ∧ (B ν (ν+d)).ncard = Nat.fib (2*d+2) := by
  intro d
  induction d with
  | zero =>
    simp only [Nat.add_zero, A0, B0]
    refine ⟨Set.toFinite _, Set.toFinite _, ?_, ?_⟩
    · rw [Set.ncard_pair (by simp)]; decide
    · rw [Set.ncard_singleton]; decide
  | succ d ih =>
    obtain ⟨hAf, hBf, hAc, hBc⟩ := ih
    have hv : ν ≤ ν + d := by omega
    have e : ν + (d+1) = ν + d + 1 := by omega
    rw [e]
    have hBset := setB ν (ν+d) hv
    have hAset := setA ν (ν+d) hv
    have hBn : (B ν (ν+d+1)).ncard = (B ν (ν+d)).ncard + (A ν (ν+d)).ncard := by
      rw [hBset]
      exact card_union_step _ _ _ (fun l hl => head_B ν _ l hl) hBf hAf (by
        intro l hl l' hl' h
        subst h
        cases hl2 : l.tail with
        | nil => rw [hl2] at hl'; simpa using head_A ν _ _ hl'
        | cons c r =>
          have h1 := tail_B ν _ l hl c r hl2
          have h2 := head_A ν _ _ hl'
          rw [hl2] at h2
          simp at h2
          omega)
    have hBfin : (B ν (ν+d+1)).Finite := by
      rw [hBset]; exact (hBf.image _).union (hAf.image _)
    have hAn : (A ν (ν+d+1)).ncard = (A ν (ν+d)).ncard + (B ν (ν+d+1)).ncard := by
      rw [hAset]
      exact card_union_step _ _ _ (fun l hl => head_A ν _ l hl) hAf hBfin (by
        intro l hl l' hl' h
        subst h
        cases hl2 : l.tail with
        | nil => rw [hl2] at hl'; simpa using head_B ν _ _ hl'
        | cons c r =>
          have h1 := tail_A ν _ l hl c r hl2
          have h2 := head_B ν _ _ hl'
          rw [hl2] at h2
          simp at h2
          omega)
    refine ⟨?_, hBfin, ?_, ?_⟩
    · rw [hAset]; exact (hAf.image _).union (hBfin.image _)
    · have h1 : Nat.fib (2*d+4) = Nat.fib (2*d+2) + Nat.fib (2*d+3) := Nat.fib_add_two (n := 2*d+2)
      have h2 : Nat.fib (2*d+5) = Nat.fib (2*d+3) + Nat.fib (2*d+4) := Nat.fib_add_two (n := 2*d+3)
      have e5 : 2 * (d+1) + 3 = 2*d+5 := by ring
      rw [hAn, hBn, hAc, hBc, e5, h2, h1]
    · have h1 : Nat.fib (2*d+4) = Nat.fib (2*d+2) + Nat.fib (2*d+3) := Nat.fib_add_two (n := 2*d+2)
      have e5 : 2 * (d+1) + 2 = 2*d+4 := by ring
      rw [hBn, hBc, hAc, e5, h1]

lemma F_eq (n ν μ η : ℕ) (hν : 1 ≤ ν) (h1 : ν ≤ μ) (h2 : μ ≤ n) :
    F n ν μ η = {l | l.head? = some μ ∧ (∀ m ∈ l, ν ≤ m) ∧ Ok (decide (Even η)) l} := by
  ext l
  simp only [F, Set.mem_setOf_eq, C_iff]
  constructor
  · rintro ⟨_, _, hh, hm, hok⟩
    exact ⟨hh, fun m hm' => (hm m hm').1, hok⟩
  · rintro ⟨hh, hν', hok⟩
    refine ⟨?_, ?_, hh, fun m hm => ⟨hν' m hm, Ok_le l _ μ hok hh m hm⟩, hok⟩
    · cases l with
      | nil => simp at hh
      | cons a r => simp
    · have := Ok_len ν l _ μ hok hh hν'
      cases hE : decide (Even η) <;> rw [hE] at this <;> simp at this <;> omega

theorem main_thm : ∀ n ν μ : ℕ, 1 ≤ ν → ν ≤ μ → μ ≤ n →
    (F n ν μ 1).ncard = Nat.fib (2 * (μ - ν) + 3) ∧
      (F n ν μ 2).ncard = Nat.fib (2 * (μ - ν) + 2) := by
  intro n ν μ hν h1 h2
  obtain ⟨d, rfl⟩ : ∃ d, μ = ν + d := ⟨μ - ν, by omega⟩
  have e : ν + d - ν = d := by omega
  rw [e]
  obtain ⟨_, _, hA, hB⟩ := count ν d
  rw [F_eq n ν (ν+d) 1 hν h1 h2, F_eq n ν (ν+d) 2 hν h1 h2]
  exact ⟨by simpa [A] using hA, by simpa [B] using hB⟩

end Son65

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_19804.main := by
  exact Son65.main_thm
