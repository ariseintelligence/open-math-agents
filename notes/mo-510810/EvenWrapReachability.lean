import OMAStatements.S_mo_510810

/-
Even-modulus wrap reachability for MO-510810.
This proves the even hypothesis of the reduction in pull request #150763.
The return-section induction follows the method described by Sergiu
Alexandru Bîsceanu. The even schedules are reconstructed from the rule
and verified in Lean.
-/

namespace CycleReturn

open Function OMA.S_mo_510810

abbrev NaturalTriple := ℕ × ℕ × ℕ
abbrev ResidueTriple (m : ℕ) := ZMod m × ZMod m × ZMod m

def residues (m : ℕ) (s : NaturalTriple) : ResidueTriple m :=
  (s.1, s.2.1, s.2.2)

def Reaches (m : ℕ) (x y : ResidueTriple m) : Prop :=
  ∃ k : ℕ, (step m)^[k] x = y

theorem Reaches.refl {m : ℕ} (x : ResidueTriple m) : Reaches m x x :=
  ⟨0, rfl⟩

theorem Reaches.trans {m : ℕ} {x y z : ResidueTriple m}
    (hxy : Reaches m x y) (hyz : Reaches m y z) : Reaches m x z := by
  obtain ⟨k, hk⟩ := hxy
  obtain ⟨l, hl⟩ := hyz
  exact ⟨l+k, by rw [iterate_add_apply, hk, hl]⟩

theorem marked_even (h b c : ℕ) :
    marked (2*h) b c ↔ (b < h ∧ h ≤ c ∧ c < 2*h) ∨
      (h < b ∧ b < 2*h ∧ c = 2*h-1-b) := by
  have hh : (2*h) / 2 = h := by omega
  simp [marked, hh]

/-- An exact feedback bit, with bounded representatives for the visible pair. -/
def Feedback (m b c bit : ℕ) : Prop :=
  b < m ∧ c < m ∧ bit ≤ 1 ∧ (marked m b c ↔ bit = 0)

theorem step_feedback {m : ℕ} [NeZero m] (a b c bit : ℕ)
    (h : Feedback m b c bit) :
    step m (residues m (a,b,c)) = residues m (b,c,a+bit) := by
  obtain ⟨hb, hc, hbit, hmark⟩ := h
  have bVal : (b : ZMod m).val = b := ZMod.val_natCast_of_lt hb
  have cVal : (c : ZMod m).val = c := ZMod.val_natCast_of_lt hc
  have bitCases : bit = 0 ∨ bit = 1 := by omega
  rcases bitCases with rfl | rfl
  · have hm := hmark.mpr rfl
    simp [step, residues, bVal, cVal, hm]
  · have hm : ¬ marked m b c := fun he => (by decide : (1 : ℕ) ≠ 0) (hmark.mp he)
    simp [step, residues, bVal, cVal, hm, Nat.cast_add]

/-- Three successive moves return the coordinates to their original order. -/
def BlockValid (m : ℕ) (s inc : NaturalTriple) : Prop :=
  Feedback m s.2.1 s.2.2 inc.1 ∧
  Feedback m s.2.2 (s.1+inc.1) inc.2.1 ∧
  Feedback m (s.1+inc.1) (s.2.1+inc.2.1) inc.2.2

def advance (s inc : NaturalTriple) (n : ℕ) : NaturalTriple :=
  (s.1+n*inc.1, s.2.1+n*inc.2.1, s.2.2+n*inc.2.2)

theorem run_block {m : ℕ} [NeZero m] (s inc : NaturalTriple)
    (h : BlockValid m s inc) : Reaches m (residues m s) (residues m (advance s inc 1)) := by
  rcases s with ⟨a,b,c⟩
  rcases inc with ⟨da,db,dc⟩
  obtain ⟨ha,hb,hc⟩ := h
  refine ⟨3, ?_⟩
  change step m (step m (step m (residues m (a,b,c)))) = _
  rw [step_feedback a b c da ha, step_feedback b c (a+da) db hb,
    step_feedback c (a+da) (b+db) dc hc]
  simp [advance]

theorem run_repeated_block {m : ℕ} [NeZero m] (s inc : NaturalTriple) (n : ℕ)
    (h : ∀ j < n, BlockValid m (advance s inc j) inc) :
    Reaches m (residues m s) (residues m (advance s inc n)) := by
  induction n with
  | zero =>
      simpa [advance] using Reaches.refl (residues m s)
  | succ n ih =>
      have pref := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
      have last := run_block (advance s inc n) inc (h n (Nat.lt_succ_self n))
      have eq : advance (advance s inc n) inc 1 = advance s inc (n+1) := by
        simp [advance, Nat.add_mul, Nat.add_assoc]
      rw [eq] at last
      exact pref.trans last

abbrev BlockRun := NaturalTriple × ℕ

def endOfRuns : NaturalTriple → List BlockRun → NaturalTriple
  | s, [] => s
  | s, r :: rs => endOfRuns (advance s r.1 r.2) rs

def RunsValid (m : ℕ) : NaturalTriple → List BlockRun → Prop
  | _, [] => True
  | s, r :: rs => (∀ j < r.2, BlockValid m (advance s r.1 j) r.1) ∧
      RunsValid m (advance s r.1 r.2) rs

theorem run_blocks {m : ℕ} [NeZero m] (s : NaturalTriple) (rs : List BlockRun)
    (h : RunsValid m s rs) :
    Reaches m (residues m s) (residues m (endOfRuns s rs)) := by
  induction rs generalizing s with
  | nil => exact Reaches.refl (residues m s)
  | cons r rs ih =>
      obtain ⟨hr, hRest⟩ := h
      exact (run_repeated_block s r.1 r.2 hr).trans (ih _ hRest)

theorem finish_at_wrap {m : ℕ} [NeZero m] (hm : 0 < m)
    (s : NaturalTriple) (rs : List BlockRun) (b c : ℕ)
    (h : RunsValid m s rs) (endpoint : endOfRuns s rs = (m-1,b,c))
    (dropping : Feedback m b c 1) :
    Reaches m (residues m s) (residues m (b,c,0)) := by
  have run := run_blocks s rs h
  rw [endpoint] at run
  apply run.trans
  refine ⟨1,?_⟩
  change step m (residues m (m-1,b,c)) = _
  rw [step_feedback _ _ _ _ dropping, show m-1+1 = m by omega]
  simp [residues]


end CycleReturn

namespace CycleReturn

open OMA.S_mo_510810

private def incrementAll : NaturalTriple := (1,1,1)
private def incrementFirstMiddle : NaturalTriple := (1,1,0)
private def incrementFirstLast : NaturalTriple := (1,0,1)
private def incrementMiddleLast : NaturalTriple := (0,1,1)
private def incrementFirst : NaturalTriple := (1,0,0)
private def incrementLast : NaturalTriple := (0,0,1)

structure ReturnSchedule where
  blocks : List BlockRun
  destination : ℕ × ℕ
  trailingWrap : Bool

/-- Schedules from the wrap section at modulus `2*h`. A schedule may end in a
single bump, or it may include the final bump in its last block. -/
def evenSchedule (h p q : ℕ) : ReturnSchedule :=
  let m := 2*h
  let t := m-1-p
  if h ≤ p then
    if q < t then
      ⟨[(incrementFirstLast,t-1-q),(incrementFirst,1),(incrementFirstLast,q)], (q,t-1), true⟩
    else if h < q ∧ p ≤ q then
      let s := m-1-q
      ⟨[(incrementFirstLast,s),(incrementLast,1),(incrementFirstLast,t-s)], (q,t+1), true⟩
    else
      ⟨[(incrementFirstLast,t)], (q,t), true⟩
  else if q < p then
    if p+1 = h then
      ⟨[(incrementFirstLast,h-1-q),(incrementFirst,1),(incrementFirstLast,q)], (q,h-1), true⟩
    else
      ⟨[(incrementAll,h-1-p),(incrementFirstLast,p-q),(incrementFirst,1),
        (incrementFirstLast,q+1),(incrementMiddleLast,p-q+1),(incrementAll,h-2-p)],
        (m-2-p,m-1-q), true⟩
  else if q = p then
    if p = 0 then
      ⟨[(incrementAll,h-1),(incrementFirstLast,1),(incrementMiddleLast,1),(incrementAll,h-1)],
        (m-1,m-1), false⟩
    else
      ⟨[(incrementAll,h-1-p),(incrementFirstLast,p+1),(incrementMiddleLast,1),(incrementAll,h-1-p)],
        (m-1-p,m-p), true⟩
  else if q = p+1 then
    ⟨[(incrementAll,h-1-q),(incrementFirstMiddle,1),(incrementFirstLast,p+2),(incrementAll,h-2-p)],
      (m-2-p,m-2-p), true⟩
  else
    ⟨[(incrementAll,h-1-q),(incrementFirstMiddle,q-p),(incrementFirstLast,p+1),
      (incrementLast,1),(incrementFirstLast,q-p-1),(incrementAll,h-q)], (m-1-p,m-q), true⟩

def EvenUnmarked (h p q : ℕ) : Prop :=
  p < 2*h ∧ q < 2*h ∧ ¬ marked (2*h) p q

def evenNext (h p q : ℕ) : ℕ × ℕ :=
  (evenSchedule h p q).destination

private def ScheduleEnds (m : ℕ) (s : NaturalTriple) (plan : ReturnSchedule) : Prop :=
  match plan.trailingWrap with
  | true =>
      endOfRuns s plan.blocks = (m-1,plan.destination.1,plan.destination.2) ∧
        Feedback m plan.destination.1 plan.destination.2 1
  | false => endOfRuns s plan.blocks = (plan.destination.1,plan.destination.2,m)

private def ScheduleValid (m : ℕ) (s : NaturalTriple) (plan : ReturnSchedule) : Prop :=
  RunsValid m s plan.blocks ∧ ScheduleEnds m s plan

set_option maxHeartbeats 6000000 in
private theorem even_schedule_valid (h p q : ℕ) (hMin : 1 ≤ h)
    (hu : EvenUnmarked h p q) : ScheduleValid (2*h) (p,q,0) (evenSchedule h p q) := by
  obtain ⟨hp,hq,hu⟩ := hu
  rw [marked_even] at hu
  simp only [ScheduleValid, evenSchedule]
  split_ifs
  all_goals
    constructor
    · simp [RunsValid, BlockValid, Feedback, advance, marked_even, incrementAll,
        incrementFirstMiddle, incrementFirstLast, incrementMiddleLast, incrementFirst, incrementLast]
      repeat' apply And.intro
      all_goals
        try intros
        omega
    · simp [ScheduleEnds, endOfRuns, advance, Feedback, marked_even, incrementAll, incrementFirstMiddle,
        incrementFirstLast, incrementMiddleLast, incrementFirst, incrementLast]
      all_goals omega

/-- The table computes a transition from each section point to the listed
next wrap point, for every positive even modulus. -/
theorem reaches_even_next (h p q : ℕ) (hMin : 1 ≤ h) (hu : EvenUnmarked h p q) :
    Reaches (2*h) (residues (2*h) (p,q,0))
      (residues (2*h) ((evenNext h p q).1,(evenNext h p q).2,0)) := by
  let : NeZero (2*h) := ⟨by omega⟩
  let plan := evenSchedule h p q
  have ⟨valid,ending⟩ := even_schedule_valid h p q hMin hu
  change RunsValid (2*h) (p,q,0) plan.blocks at valid
  change ScheduleEnds (2*h) (p,q,0) plan at ending
  change Reaches (2*h) (residues (2*h) (p,q,0))
    (residues (2*h) (plan.destination.1,plan.destination.2,0))
  cases wrapEq : plan.trailingWrap with
  | false =>
      simp only [ScheduleEnds, wrapEq] at ending
      have reached := run_blocks (p,q,0) plan.blocks valid
      rw [ending] at reached
      simpa [residues] using reached
  | true =>
      simp only [ScheduleEnds, wrapEq] at ending
      exact finish_at_wrap (by omega) (p,q,0) plan.blocks
        plan.destination.1 plan.destination.2 valid ending.1 ending.2


end CycleReturn

namespace CycleReturn

abbrev SectionPair := ℕ × ℕ

def SectionUnmarked (h : ℕ) (s : SectionPair) : Prop := EvenUnmarked h s.1 s.2

def sectionNext (h : ℕ) (s : SectionPair) : SectionPair := evenNext h s.1 s.2

def SectionEdge (h : ℕ) (s t : SectionPair) : Prop :=
  SectionUnmarked h s ∧ t = sectionNext h s

abbrev SectionPath (h : ℕ) : SectionPair → SectionPair → Prop :=
  Relation.ReflTransGen (SectionEdge h)

theorem section_step {h : ℕ} {s t : SectionPair}
    (hs : SectionUnmarked h s) (ht : t = sectionNext h s) : SectionPath h s t :=
  Relation.ReflTransGen.single ⟨hs, ht⟩

local macro "prove_section_edge" : tactic => `(tactic|
  (apply section_step
   · simp [SectionUnmarked, EvenUnmarked, marked_even] <;> omega
   · simp only [sectionNext, evenNext, evenSchedule]
     split_ifs <;> simp <;> omega))

private theorem start_to_top (h : ℕ) (hh : 2 ≤ h) :
    SectionPath h (1,1) (2*h-2,2*h-1) := by
  refine section_step ⟨by omega, by omega, ?_⟩ ?_
  · rw [marked_even]
    omega
  · have hn : ¬ h ≤ 1 := by omega
    simp [sectionNext, evenNext, evenSchedule, hn]
    all_goals omega

private theorem top_to_right (h p : ℕ) (hh : 2 ≤ h) (hp : h ≤ p) (hp' : p < 2*h-1) :
    SectionPath h (p,2*h-1) (2*h-1,2*h-p) := by prove_section_edge

private theorem right_to_left (h q : ℕ) (hh : 2 ≤ h) (hq : 1 ≤ q) (hq' : q ≤ 2*h-2) :
    SectionPath h (2*h-1,q) (q,0) := by prove_section_edge

private theorem start_to_right_two (h : ℕ) (hh : 2 ≤ h) :
    SectionPath h (1,1) (2*h-1,2) := by
  exact (start_to_top h hh).trans (by
    have next := top_to_right h (2*h-2) hh (by omega) (by omega)
    simpa only [show 2*h-(2*h-2) = 2 by omega] using next)

private theorem start_to_left_two (h : ℕ) (hh : 2 ≤ h) : SectionPath h (1,1) (2,0) :=
  (start_to_right_two h hh).trans (right_to_left h 2 hh (by omega) (by omega))

private theorem large_left_to_bottom (h k : ℕ) (hh : 2 ≤ h)
    (hk : h-1 ≤ k) (hk' : k ≤ 2*h-2) :
    SectionPath h (k,0) (0,2*h-2-k) := by prove_section_edge

private theorem small_left_to_top (h k : ℕ) (hh : 2 ≤ h)
    (hk : 1 ≤ k) (hk' : k+1 < h) :
    SectionPath h (k,0) (2*h-2-k,2*h-1) := by prove_section_edge

private theorem bottom_to_right (h q : ℕ) (hh : 2 ≤ h) (hq : 2 ≤ q) (hq' : q < h) :
    SectionPath h (0,q) (2*h-1,2*h-q) := by prove_section_edge

private theorem bottom_zero_to_corner (h : ℕ) (hh : 2 ≤ h) :
    SectionPath h (0,0) (2*h-1,2*h-1) := by prove_section_edge

private theorem corner_to_right_one (h : ℕ) (hh : 2 ≤ h) :
    SectionPath h (2*h-1,2*h-1) (2*h-1,1) := by prove_section_edge

private theorem zero_to_left_one (h : ℕ) (hh : 2 ≤ h) : SectionPath h (0,0) (1,0) :=
  (bottom_zero_to_corner h hh).trans ((corner_to_right_one h hh).trans
    (right_to_left h 1 hh (by omega) (by omega)))

private theorem left_end_to_zero (h : ℕ) (hh : 2 ≤ h) : SectionPath h (2*h-2,0) (0,0) := by
  have step := large_left_to_bottom h (2*h-2) hh (by omega) (by omega)
  simpa using step

private theorem bottom_one_to_exit (h : ℕ) (hh : 2 ≤ h) :
    SectionPath h (0,1) (2*h-2,2*h-2) := by
  refine section_step ⟨by omega, by omega, ?_⟩ ?_
  · rw [marked_even]
    omega
  · have hn : ¬ h ≤ 0 := by omega
    simp [sectionNext, evenNext, evenSchedule, hn]

private theorem left_odd_end_to_exit (h : ℕ) (hh : 2 ≤ h) :
    SectionPath h (2*h-3,0) (2*h-2,2*h-2) := by
  have step := large_left_to_bottom h (2*h-3) hh (by omega) (by omega)
  rw [show 2*h-2-(2*h-3) = 1 by omega] at step
  exact step.trans (bottom_one_to_exit h hh)

private theorem left_to_next_right (h k : ℕ) (hh : 2 ≤ h)
    (hk : 1 ≤ k) (hk' : k+2 ≤ 2*h-2) :
    SectionPath h (k,0) (2*h-1,k+2) := by
  by_cases low : k+1 < h
  · have first := small_left_to_top h k hh hk low
    have second := top_to_right h (2*h-2-k) hh (by omega) (by omega)
    rw [show 2*h-(2*h-2-k) = k+2 by omega] at second
    exact first.trans second
  · have first := large_left_to_bottom h k hh (by omega) (by omega)
    have second := bottom_to_right h (2*h-2-k) hh (by omega) (by omega)
    rw [show 2*h-(2*h-2-k) = k+2 by omega] at second
    exact first.trans second

private theorem left_add_two (h k : ℕ) (hh : 2 ≤ h) (hk : 1 ≤ k) (hk' : k+2 ≤ 2*h-2) :
    SectionPath h (k,0) (k+2,0) :=
  (left_to_next_right h k hh hk hk').trans (right_to_left h (k+2) hh (by omega) hk')

private theorem walk_left (h k j : ℕ) (hh : 2 ≤ h)
    (hk : 1 ≤ k) (hb : k+2*j ≤ 2*h-2) :
    SectionPath h (k,0) (k+2*j,0) := by
  induction j with
  | zero =>
      simpa using (Relation.ReflTransGen.refl : SectionPath h (k,0) (k,0))
  | succ j ih =>
      have pref := ih (by omega)
      have step := left_add_two h (k+2*j) hh (by omega) (by omega)
      simpa only [show k+2*j+2 = k+2*(j+1) by omega] using pref.trans step

private theorem start_to_even_end (h : ℕ) (hh : 2 ≤ h) :
    SectionPath h (1,1) (2*h-2,0) := by
  have rest := walk_left h 2 (h-2) hh (by omega) (by omega)
  rw [show 2+2*(h-2) = 2*h-2 by omega] at rest
  exact (start_to_left_two h hh).trans rest

private theorem start_to_left (h k : ℕ) (hh : 2 ≤ h) (hk : k ≤ 2*h-2) :
    SectionPath h (1,1) (k,0) := by
  by_cases zero : k = 0
  · subst k
    exact (start_to_even_end h hh).trans (left_end_to_zero h hh)
  by_cases even : k % 2 = 0
  · have rest := walk_left h 2 ((k-2)/2) hh (by omega) (by omega)
    rw [show 2+2*((k-2)/2) = k by omega] at rest
    exact (start_to_left_two h hh).trans rest
  · have pref := (start_to_even_end h hh).trans ((left_end_to_zero h hh).trans (zero_to_left_one h hh))
    have rest := walk_left h 1 ((k-1)/2) hh (by omega) (by omega)
    rw [show 1+2*((k-1)/2) = k by omega] at rest
    exact pref.trans rest

private theorem odd_left_to_exit (h k : ℕ) (hh : 2 ≤ h) (hk : k ≤ 2*h-2)
    (odd : k % 2 = 1) : SectionPath h (k,0) (2*h-2,2*h-2) := by
  have rest := walk_left h k ((2*h-3-k)/2) hh (by omega) (by omega)
  rw [show k+2*((2*h-3-k)/2) = 2*h-3 by omega] at rest
  exact rest.trans (left_odd_end_to_exit h hh)

private theorem left_to_exit (h k : ℕ) (hh : 2 ≤ h) (hk : k ≤ 2*h-2) :
    SectionPath h (k,0) (2*h-2,2*h-2) := by
  by_cases zero : k = 0
  · subst k
    exact (zero_to_left_one h hh).trans (odd_left_to_exit h 1 hh (by omega) (by omega))
  by_cases even : k % 2 = 0
  · have rest := walk_left h k ((2*h-2-k)/2) hh (by omega) (by omega)
    rw [show k+2*((2*h-2-k)/2) = 2*h-2 by omega] at rest
    exact rest.trans ((left_end_to_zero h hh).trans
      ((zero_to_left_one h hh).trans (odd_left_to_exit h 1 hh (by omega) (by omega))))
  · exact odd_left_to_exit h k hh hk (by omega)

private theorem start_to_right (h q : ℕ) (hh : 2 ≤ h) (hq : 1 ≤ q) (hq' : q < 2*h) :
    SectionPath h (1,1) (2*h-1,q) := by
  by_cases last : q = 2*h-1
  · subst q
    exact (start_to_left h 0 hh (by omega)).trans (bottom_zero_to_corner h hh)
  by_cases one : q = 1
  · subst q
    exact ((start_to_left h 0 hh (by omega)).trans (bottom_zero_to_corner h hh)).trans
      (corner_to_right_one h hh)
  by_cases two : q = 2
  · subst q
    exact start_to_right_two h hh
  · have jump := left_to_next_right h (q-2) hh (by omega) (by omega)
    rw [show q-2+2 = q by omega] at jump
    exact (start_to_left h (q-2) hh (by omega)).trans jump

private theorem right_to_exit (h q : ℕ) (hh : 2 ≤ h) (hq : 1 ≤ q) (hq' : q < 2*h) :
    SectionPath h (2*h-1,q) (2*h-2,2*h-2) := by
  by_cases last : q = 2*h-1
  · subst q
    exact (corner_to_right_one h hh).trans
      ((right_to_left h 1 hh (by omega) (by omega)).trans (left_to_exit h 1 hh (by omega)))
  · exact (right_to_left h q hh hq (by omega)).trans (left_to_exit h q hh (by omega))

private theorem start_to_bottom (h q : ℕ) (hh : 2 ≤ h) (hq : q < h) :
    SectionPath h (1,1) (0,q) := by
  have step := large_left_to_bottom h (2*h-2-q) hh (by omega) (by omega)
  rw [show 2*h-2-(2*h-2-q) = q by omega] at step
  exact (start_to_left h (2*h-2-q) hh (by omega)).trans step

private theorem bottom_to_exit (h q : ℕ) (hh : 2 ≤ h) (hq : q < h) :
    SectionPath h (0,q) (2*h-2,2*h-2) := by
  by_cases zero : q = 0
  · subst q
    exact left_to_exit h 0 hh (by omega)
  by_cases one : q = 1
  · subst q
    exact bottom_one_to_exit h hh
  · exact (bottom_to_right h q hh (by omega) hq).trans
      (right_to_exit h (2*h-q) hh (by omega) (by omega))

private theorem start_to_top_row (h p : ℕ) (hh : 2 ≤ h) (hp : h ≤ p) (hp' : p < 2*h) :
    SectionPath h (1,1) (p,2*h-1) := by
  by_cases last : p = 2*h-1
  · subst p
    exact start_to_right h (2*h-1) hh (by omega) (by omega)
  by_cases previous : p = 2*h-2
  · subst p
    exact start_to_top h hh
  · have step := small_left_to_top h (2*h-2-p) hh (by omega) (by omega)
    rw [show 2*h-2-(2*h-2-p) = p by omega] at step
    exact (start_to_left h (2*h-2-p) hh (by omega)).trans step

private theorem top_to_exit (h p : ℕ) (hh : 2 ≤ h) (hp : h ≤ p) (hp' : p < 2*h) :
    SectionPath h (p,2*h-1) (2*h-2,2*h-2) := by
  by_cases last : p = 2*h-1
  · subst p
    exact right_to_exit h (2*h-1) hh (by omega) (by omega)
  · exact (top_to_right h p hh hp (by omega)).trans
      (right_to_exit h (2*h-p) hh (by omega) (by omega))

/-- Subdividing the interior arrow from `(1,1)` visits every available boundary
position before returning to `(2*h-2,2*h-2)`. -/
theorem even_boundary_paths (h p q : ℕ) (hh : 2 ≤ h) (hs : SectionUnmarked h (p,q))
    (outer : p = 0 ∨ q = 0 ∨ p = 2*h-1 ∨ q = 2*h-1) :
    SectionPath h (1,1) (p,q) ∧ SectionPath h (p,q) (2*h-2,2*h-2) := by
  change EvenUnmarked h p q at hs
  obtain ⟨hp,hq,hn⟩ := hs
  rw [marked_even] at hn
  rcases outer with he | he | he | he
  · subst p
    have hLow : q < h := by omega
    exact ⟨start_to_bottom h q hh hLow,bottom_to_exit h q hh hLow⟩
  · subst q
    have hp' : p ≤ 2*h-2 := by omega
    exact ⟨start_to_left h p hh hp',left_to_exit h p hh hp'⟩
  · subst p
    have hq' : 1 ≤ q := by omega
    exact ⟨start_to_right h q hh hq' hq,right_to_exit h q hh hq' hq⟩
  · subst q
    have hp' : h ≤ p := by omega
    exact ⟨start_to_top_row h p hh hp' hp,top_to_exit h p hh hp' hp⟩

theorem even_detour (h : ℕ) (hh : 2 ≤ h) : SectionPath h (1,1) (2*h-2,2*h-2) :=
  (start_to_even_end h hh).trans (left_to_exit h (2*h-2) hh (by omega))


end CycleReturn

namespace CycleReturn

open OMA.S_mo_510810

def shiftPair (s : SectionPair) : SectionPair := (s.1+1,s.2+1)

theorem unmarked_shift (h : ℕ) (s : SectionPair)
    (pInside : s.1 < 2*h) (qInside : s.2 < 2*h) :
    SectionUnmarked (h+1) (shiftPair s) ↔ SectionUnmarked h s := by
  rcases s with ⟨p,q⟩
  change (p+1 < 2*(h+1) ∧ q+1 < 2*(h+1) ∧ ¬ marked (2*(h+1)) (p+1) (q+1)) ↔
    p < 2*h ∧ q < 2*h ∧ ¬ marked (2*h) p q
  rw [marked_even (h+1), marked_even h]
  constructor <;> rintro ⟨hp,hq,hn⟩
  all_goals
    refine ⟨by omega,by omega,?_⟩
    intro markedCell
    apply hn
    rcases markedCell with ⟨hl,hu,hc⟩ | ⟨hu,hb,diagonal⟩
    · exact Or.inl ⟨by omega, by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega, by omega⟩

private theorem zero_unmarked (h : ℕ) (hh : 1 ≤ h) : SectionUnmarked h (0,0) := by
  simp [SectionUnmarked, EvenUnmarked, marked_even]
  all_goals omega

private theorem corner_unmarked (h : ℕ) (hh : 1 ≤ h) :
    SectionUnmarked h (2*h-1,2*h-1) := by
  simp [SectionUnmarked, EvenUnmarked, marked_even]
  all_goals omega

private theorem zero_next (h : ℕ) (hh : 1 ≤ h) : sectionNext h (0,0) = (2*h-1,2*h-1) := by
  simp [sectionNext, evenNext, evenSchedule, show ¬ h ≤ 0 by omega]

set_option maxHeartbeats 4500000 in
private theorem shift_next (h : ℕ) (hh : 1 ≤ h) (s : SectionPair)
    (hs : SectionUnmarked h s) (different : s ≠ (0,0)) :
    sectionNext (h+1) (shiftPair s) = shiftPair (sectionNext h s) := by
  rcases s with ⟨p,q⟩
  change EvenUnmarked h p q at hs
  obtain ⟨hp,hq,hu⟩ := hs
  have nonzero : ¬ (p = 0 ∧ q = 0) := by
    rintro ⟨rfl,rfl⟩
    exact different rfl
  have high : (h+1 ≤ p+1) ↔ h ≤ p := by omega
  have below : (q+1 < 2*(h+1)-1-(p+1)) ↔ q < 2*h-1-p := by omega
  have upper : (h+1 < q+1 ∧ p+1 ≤ q+1) ↔ h < q ∧ p ≤ q := by omega
  have left : (q+1 < p+1) ↔ q < p := by omega
  have lastLow : (p+1+1 = h+1) ↔ p+1 = h := by omega
  have equal : (q+1 = p+1) ↔ q = p := by omega
  have next : (q+1 = p+1+1) ↔ q = p+1 := by omega
  have shiftedNonzero : p+1 ≠ 0 := by omega
  simp only [sectionNext, evenNext, shiftPair, evenSchedule, high, below, upper, left,
    lastLow, equal, next, shiftedNonzero, if_false]
  split_ifs <;> simp <;> omega

private theorem shift_edge (h : ℕ) (hh : 1 ≤ h) {s t : SectionPair}
    (edge : SectionEdge h s t) : SectionPath (h+1) (shiftPair s) (shiftPair t) := by
  obtain ⟨hs, ht⟩ := edge
  by_cases root : s = (0,0)
  · subst s
    rw [zero_next h hh] at ht
    subst t
    have hEnd : 2*(h+1)-2 = 2*h-1+1 := by omega
    simpa only [shiftPair, Nat.zero_add, hEnd] using even_detour (h+1) (by omega)
  · apply section_step ((unmarked_shift h s hs.1 hs.2.1).mpr hs)
    rw [ht, shift_next h hh s hs root]

theorem shift_path (h : ℕ) (hh : 1 ≤ h) {s t : SectionPair}
    (path : SectionPath h s t) : SectionPath (h+1) (shiftPair s) (shiftPair t) := by
  induction path with
  | refl => exact .refl
  | tail _ edge ih => exact ih.trans (shift_edge h hh edge)

private def Boundary (h : ℕ) (s : SectionPair) : Prop :=
  s.1 = 0 ∨ s.2 = 0 ∨ s.1 = 2*h-1 ∨ s.2 = 2*h-1

private theorem interior_or_boundary (h : ℕ) (s : SectionPair)
    (hs : SectionUnmarked (h+1) s) :
    (∃ t, SectionUnmarked h t ∧ s = shiftPair t) ∨ Boundary (h+1) s := by
  by_cases outer : Boundary (h+1) s
  · exact Or.inr outer
  · left
    rcases s with ⟨p,q⟩
    let t := (p-1,q-1)
    have hp : p ≠ 0 := fun he => outer (Or.inl he)
    have hq : q ≠ 0 := fun he => outer (Or.inr (Or.inl he))
    have eq : shiftPair t = (p,q) := by
      simp [shiftPair,t]
      all_goals omega
    have pBound : p < 2*(h+1) := hs.1
    have qBound : q < 2*(h+1) := hs.2.1
    have pNotLast : p ≠ 2*(h+1)-1 := fun he => outer (Or.inr (Or.inr (Or.inl he)))
    have qNotLast : q ≠ 2*(h+1)-1 := fun he => outer (Or.inr (Or.inr (Or.inr he)))
    have tp : t.1 < 2*h := by
      dsimp [t]
      omega
    have tq : t.2 < 2*h := by
      dsimp [t]
      omega
    exact ⟨t,(unmarked_shift h t tp tq).mp (eq.symm ▸ hs),eq.symm⟩

private theorem base_cycle (s : SectionPair) (hs : SectionUnmarked 1 s) :
    SectionPath 1 (0,0) s ∧ SectionPath 1 s (0,0) := by
  have next₁ : SectionPath 1 (0,0) (1,1) :=
    section_step (zero_unmarked 1 (by decide)) (by rfl)
  have next₂ : SectionPath 1 (1,1) (1,0) :=
    section_step (corner_unmarked 1 (by decide)) (by rfl)
  have next₃ : SectionPath 1 (1,0) (0,0) := by
    apply section_step
    · simp [SectionUnmarked, EvenUnmarked, marked]
    · rfl
  have choose : s = (0,0) ∨ s = (1,0) ∨ s = (1,1) := by
    rcases s with ⟨p,q⟩
    change EvenUnmarked 1 p q at hs
    obtain ⟨hp,hq,hu⟩ := hs
    interval_cases p <;> interval_cases q <;> simp_all [marked]
  rcases choose with rfl | rfl | rfl
  · exact ⟨.refl,.refl⟩
  · exact ⟨next₁.trans next₂,next₃⟩
  · exact ⟨next₁,next₂.trans next₃⟩

/-- The even return table gives a path between any two points of the wrap section. -/
theorem even_section_connected (h : ℕ) (hh : 1 ≤ h) (s t : SectionPair)
    (hs : SectionUnmarked h s) (ht : SectionUnmarked h t) : SectionPath h s t := by
  induction h generalizing s t with
  | zero => omega
  | succ h ih =>
      by_cases zero : h = 0
      · subst h
        exact (base_cycle s hs).2.trans (base_cycle t ht).1
      have pos : 1 ≤ h := by omega
      let enter : SectionPair := (1,1)
      let leave : SectionPair := (2*(h+1)-2,2*(h+1)-2)
      let corner : SectionPair := (2*h-1,2*h-1)
      have hEnter : shiftPair (0,0) = enter := rfl
      have hLeave : shiftPair corner = leave := by
        simp [shiftPair,corner,leave]
        all_goals omega
      have hRoot := zero_unmarked h pos
      have hCorner := corner_unmarked h pos
      have cycleBack : SectionPath (h+1) leave enter := by
        have path := shift_path h pos (ih pos corner (0,0) hCorner hRoot)
        rwa [hEnter,hLeave] at path
      have visits (a : SectionPair) (ha : SectionUnmarked (h+1) a) :
          SectionPath (h+1) enter a ∧ SectionPath (h+1) a leave := by
        rcases interior_or_boundary h a ha with ⟨x,hx,eq⟩ | external
        · subst a
          have incoming := shift_path h pos (ih pos (0,0) x hRoot hx)
          have outgoing := shift_path h pos (ih pos x corner hx hCorner)
          rw [hEnter] at incoming
          rw [hLeave] at outgoing
          exact ⟨incoming,outgoing⟩
        · exact even_boundary_paths (h+1) a.1 a.2 (by omega) ha external
      exact (visits s hs).2.trans (cycleBack.trans (visits t ht).1)

private theorem realizes_path {h : ℕ} (hh : 1 ≤ h) {s t : SectionPair}
    (path : SectionPath h s t) :
    Reaches (2*h) (residues (2*h) (s.1,s.2,0)) (residues (2*h) (t.1,t.2,0)) := by
  induction path with
  | refl => exact Reaches.refl _
  | @tail u v _ edge ih =>
      obtain ⟨hu, eq⟩ := edge
      subst v
      exact ih.trans (reaches_even_next h u.1 u.2 hh hu)

/-- The even-modulus hypothesis of the submitted MO-510810 reduction. -/
theorem all_even_wrap_states :
    ∀ (m : ℕ), 1 < m → m % 2 = 0 → ∀ b c : ZMod m, ¬ marked m b.val c.val →
      ∃ k : ℕ, (step m)^[k] (0,0,0) = (b,c,0) := by
  intro m hm even b c hu
  obtain ⟨h, rfl⟩ := (Nat.dvd_iff_mod_eq_zero.mpr even : 2 ∣ m)
  have hh : 1 ≤ h := by omega
  let : NeZero (2*h) := ⟨by omega⟩
  have dst : SectionUnmarked h (b.val,c.val) := ⟨ZMod.val_lt b, ZMod.val_lt c, hu⟩
  have route := even_section_connected h hh (0,0) (b.val,c.val) (zero_unmarked h hh) dst
  simpa [Reaches, residues] using realizes_path hh route


end CycleReturn
