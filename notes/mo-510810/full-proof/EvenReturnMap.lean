import EvenReturnWords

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

#print axioms reaches_even_next

end CycleReturn
