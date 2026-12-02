import EvenReturnWords

namespace CycleReturn

open OMA.S_mo_510810

theorem marked_odd (h b c : ℕ) :
    marked (2*h+1) b c ↔ ¬ (b = 0 ∧ c = h) ∧
      ((b = 2*h ∧ c = h) ∨ (b < h ∧ h ≤ c ∧ c < 2*h+1) ∨
        (h < b ∧ b < 2*h+1 ∧ c = 2*h-b)) := by
  have half : (2*h+1) / 2 = h := by omega
  have last : 2*h+1-1 = 2*h := by omega
  by_cases ho : b = 0 ∧ c = h
  · simp [marked, half, last, ho]
  by_cases hf : b = 2*h ∧ c = h
  · simp [marked, half, last, ho, hf]
  · simp [marked, half, last, ho, hf]

private def incrementAll : NaturalTriple := (1,1,1)
private def incrementFirstMiddle : NaturalTriple := (1,1,0)
private def incrementFirstLast : NaturalTriple := (1,0,1)
private def incrementMiddleLast : NaturalTriple := (0,1,1)
private def incrementFirst : NaturalTriple := (1,0,0)
private def incrementMiddle : NaturalTriple := (0,1,0)
private def incrementLast : NaturalTriple := (0,0,1)

private def moveOnce (s : NaturalTriple) (bit : ℕ) : NaturalTriple :=
  (s.2.1,s.2.2,s.1+bit)

private def MovesValid (m : ℕ) : NaturalTriple → List ℕ → Prop
  | _, [] => True
  | s, bit :: tail => Feedback m s.2.1 s.2.2 bit ∧ MovesValid m (moveOnce s bit) tail

private def endOfMoves : NaturalTriple → List ℕ → NaturalTriple
  | s, [] => s
  | s, bit :: tail => endOfMoves (moveOnce s bit) tail

private theorem run_moves {m : ℕ} [NeZero m] (s : NaturalTriple) (bits : List ℕ)
    (valid : MovesValid m s bits) :
    Reaches m (residues m s) (residues m (endOfMoves s bits)) := by
  induction bits generalizing s with
  | nil => exact Reaches.refl _
  | cons bit tail ih =>
      obtain ⟨first,rest⟩ := valid
      have jump : Reaches m (residues m s) (residues m (moveOnce s bit)) := by
        rcases s with ⟨a,b,c⟩
        exact ⟨1,step_feedback a b c bit first⟩
      exact jump.trans (ih _ rest)

structure OddReturnSchedule where
  blocks : List BlockRun
  finalMoves : List ℕ
  destination : ℕ × ℕ

/-- Return schedules for modulus `2*h+1`, including the two shifted marks. -/
def oddSchedule (h p q : ℕ) : OddReturnSchedule :=
  let m := 2*h+1
  let t := m-1-p
  if h ≤ p then
    if p = h ∧ q = m-1 then ⟨[], [0,1], (0,h)⟩
    else if p = h ∧ h < q then
      let s := m-1-q
      ⟨[(incrementFirstLast,s),(incrementLast,1),(incrementFirstLast,h-1-s),(incrementAll,1)],
        [1], (q+1,h+1)⟩
    else if q = h then
      ⟨[(incrementFirstLast,t-1),(incrementFirst,1)], [1], (h,t-1)⟩
    else if q < t then
      ⟨[(incrementFirstLast,t-1-q),(incrementFirst,1),(incrementFirstLast,q)], [1], (q,t-1)⟩
    else if p = h+1 ∧ q = m-1 then
      ⟨[(incrementLast,1),(incrementFirstLast,h-1)], [0,1], (h,m-1)⟩
    else if h < q ∧ p ≤ q then
      let s := m-1-q
      ⟨[(incrementFirstLast,s),(incrementLast,1),(incrementFirstLast,t-s)], [1], (q,t+1)⟩
    else
      ⟨[(incrementFirstLast,t)], [1], (q,t)⟩
  else if p = 0 ∧ q = 0 then
    ⟨[(incrementAll,h-1),(incrementFirstLast,1),(incrementMiddleLast,1),(incrementAll,h)],
      [], (m-1,m-1)⟩
  else if p+1 = h then
    if q+1 = h then
      ⟨[(incrementAll,1),(incrementFirstLast,h-1),(incrementAll,1)], [1], (h+1,h+1)⟩
    else
      ⟨[(incrementAll,1),(incrementFirstLast,h-2-q),(incrementFirst,1),
        (incrementFirstLast,q+1),(incrementMiddleLast,h-2-q),(incrementMiddle,1)],
        [1], (h,m-3-q)⟩
  else if p = 0 ∧ q = h then
    ⟨[(incrementFirstMiddle,h-1),(incrementAll,1),(incrementFirstLast,h-1)], [0,1], (h,m-2)⟩
  else if p = 0 ∧ q+1 = h then
    ⟨[(incrementFirstMiddle,h-1),(incrementAll,1),(incrementLast,1),
      (incrementFirstLast,h-2),(incrementAll,1)], [1,1], (h+1,m-1)⟩
  else if q = 0 then
    ⟨[(incrementAll,h-1-p),(incrementFirstLast,p+1),(incrementMiddle,1),
      (incrementMiddleLast,p),(incrementAll,h-p)], [1], (m-1-p,m-1)⟩
  else if q ≤ p then
    ⟨[(incrementAll,h-1-p),(incrementFirstLast,p-q+1),(incrementFirst,1),
      (incrementFirstLast,q),(incrementMiddleLast,p-q+1),(incrementAll,h-1-p)],
      [1], (m-2-p,m-1-q)⟩
  else if q+1 = h then
    ⟨[(incrementFirstMiddle,q-p),(incrementAll,1),(incrementFirstLast,p),(incrementLast,1),
      (incrementFirstLast,q-p-1),(incrementAll,h-q+1)], [1], (m-p,m-q)⟩
  else if q = p+1 then
    ⟨[(incrementAll,h-1-q),(incrementFirstMiddle,1),(incrementFirstLast,p+2),(incrementAll,h-1-p)],
      [1], (m-2-p,m-2-p)⟩
  else
    ⟨[(incrementAll,h-1-q),(incrementFirstMiddle,q-p),(incrementFirstLast,p+2),
      (incrementLast,1),(incrementFirstLast,q-p-2),(incrementAll,h-q+1)], [1], (m-1-p,m-q)⟩

def OddUnmarked (h p q : ℕ) : Prop :=
  p < 2*h+1 ∧ q < 2*h+1 ∧ ¬ marked (2*h+1) p q

def oddNext (h p q : ℕ) : ℕ × ℕ :=
  (oddSchedule h p q).destination

private def OddScheduleValid (m : ℕ) (s : NaturalTriple) (plan : OddReturnSchedule) : Prop :=
  RunsValid m s plan.blocks ∧
    MovesValid m (endOfRuns s plan.blocks) plan.finalMoves ∧
    endOfMoves (endOfRuns s plan.blocks) plan.finalMoves =
      (plan.destination.1,plan.destination.2,m)

set_option maxHeartbeats 12000000 in
private theorem odd_schedule_valid (h p q : ℕ) (hMin : 2 ≤ h)
    (hu : OddUnmarked h p q) : OddScheduleValid (2*h+1) (p,q,0) (oddSchedule h p q) := by
  obtain ⟨hp,hq,hu⟩ := hu
  rw [marked_odd] at hu
  simp only [OddScheduleValid,oddSchedule]
  split_ifs
  all_goals
    constructor
    · simp [RunsValid, BlockValid, Feedback, advance, marked_odd, incrementAll,
        incrementFirstMiddle, incrementFirstLast, incrementMiddleLast, incrementFirst,
        incrementMiddle, incrementLast]
      repeat' apply And.intro
      all_goals
        try intros
        omega
    · simp [MovesValid,endOfMoves,moveOnce,endOfRuns,advance,Feedback,marked_odd,incrementAll,
        incrementFirstMiddle,incrementFirstLast,incrementMiddleLast,incrementFirst,
        incrementMiddle,incrementLast]
      all_goals omega

/-- Each entry in the odd return table is an exact transition between wrap
points for every odd modulus of at least five. -/
theorem reaches_odd_next (h p q : ℕ) (hMin : 2 ≤ h) (hu : OddUnmarked h p q) :
    Reaches (2*h+1) (residues (2*h+1) (p,q,0))
      (residues (2*h+1) ((oddNext h p q).1,(oddNext h p q).2,0)) := by
  let : NeZero (2*h+1) := ⟨by omega⟩
  let plan := oddSchedule h p q
  have ⟨blocks,moves,ending⟩ := odd_schedule_valid h p q hMin hu
  change RunsValid (2*h+1) (p,q,0) plan.blocks at blocks
  change MovesValid (2*h+1) (endOfRuns (p,q,0) plan.blocks) plan.finalMoves at moves
  change endOfMoves (endOfRuns (p,q,0) plan.blocks) plan.finalMoves =
    (plan.destination.1,plan.destination.2,2*h+1) at ending
  have reached := (run_blocks _ _ blocks).trans (run_moves _ _ moves)
  rw [ending] at reached
  simpa [residues,oddNext,plan] using reached

#print axioms reaches_odd_next

end CycleReturn
