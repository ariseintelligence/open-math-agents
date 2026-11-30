import OMAStatements.S_oeis_a101312

/-!
# The 28-year rotation in OEIS A101312

The count for any weekday and any date from 1 through 28, in any
28-year Gregorian block without a skipped leap day at a century, is
a rotation of the Friday-the-13th count for the block starting in 1901.
The proof uses the calendar definitions from the project's statement.
-/

namespace OMA.A101312Rotation

open OMA.S_oeis_a101312

private theorem nextJanuary {year : ℕ} (hy : 1 ≤ year) :
    daysBeforeYear (year + 1) =
      daysBeforeYear year + 365 + (if isLeap year then 1 else 0) := by
  by_cases h4 : year % 4 = 0 <;> by_cases h100 : year % 100 = 0 <;>
    by_cases h400 : year % 400 = 0 <;>
    simp [daysBeforeYear, isLeap, h4, h100, h400] <;> omega

private theorem ordinaryLeap {year : ℕ} (clean : year % 100 = 0 → year % 400 = 0) :
    isLeap year = (year % 4 == 0) := by
  by_cases h4 : year % 4 = 0
  · by_cases h100 : year % 100 = 0
    · simp [isLeap, h4, h100, clean h100]
    · simp [isLeap, h4, h100]
  · have h400 : year % 400 ≠ 0 := by omega
    rw [isLeap, beq_eq_false_iff_ne.mpr h4, beq_eq_false_iff_ne.mpr h400]
    rfl

private theorem januaryFormula {start : ℕ} (hs : 1 ≤ start)
    (clean : ∀ i < 28, (start + i) % 100 = 0 → (start + i) % 400 = 0)
    (i : ℕ) (hi : i < 28) :
    daysBeforeYear (start + i) =
      daysBeforeYear start + 365 * i + ((start - 1) % 4 + i) / 4 := by
  induction i with
  | zero =>
    have hz : (start - 1) % 4 / 4 = 0 := Nat.div_eq_of_lt (Nat.mod_lt _ (by decide))
    simp [hz]
  | succ i ih =>
    rw [← Nat.add_assoc, nextJanuary (by omega),
      ih (by omega), ordinaryLeap (clean i (by omega))]
    by_cases h4 : (start + i) % 4 = 0
    · rw [beq_iff_eq.mpr h4]
      simp
      omega
    · rw [beq_eq_false_iff_ne.mpr h4]
      simp
      omega

private def phase (start : ℕ) : Fin 4 :=
  ⟨(start - 1) % 4, Nat.mod_lt _ (by decide)⟩

private def offset (start day weekday : ℕ) : Fin 7 :=
  ⟨(daysBeforeYear start + (day - 1) + 7 - weekday) % 7, Nat.mod_lt _ (by decide)⟩

private def model (p : Fin 4) (o : Fin 7) (i : Fin 28) : Bool × ℕ :=
  ((p.val + i.val + 1) % 4 == 0, (o.val + 365 * i.val + (p.val + i.val) / 4) % 7)

private def calendar (start day weekday : ℕ) (i : Fin 28) : Bool × ℕ :=
  (isLeap (start + i.val), (offset (start + i.val) day weekday).val)

private theorem calendar_eq_model {start day w : ℕ} (hs : 1 ≤ start) (hw : w < 7)
    (clean : ∀ i < 28, (start + i) % 100 = 0 → (start + i) % 400 = 0) (i : Fin 28) :
    calendar start day w i = model (phase start) (offset start day w) i := by
  unfold calendar model phase offset
  simp only
  rw [ordinaryLeap (clean i.val i.isLt), januaryFormula hs clean i.val i.isLt]
  apply Prod.ext
  · have hPhase : (start + i.val) % 4 = ((start - 1) % 4 + i.val + 1) % 4 := by omega
    change ((start + i.val) % 4 == 0) = (((start - 1) % 4 + i.val + 1) % 4 == 0)
    rw [hPhase]
  · omega

/-- Four years preserve leap phase and advance the weekday by five modulo seven. -/
private def shiftBy (p : Fin 4) (o : Fin 7) : Fin 28 :=
  let r := (3 * (o.val + 12 - p.val)) % 7
  ⟨p.val + 4 * r, by have hr : r < 7 := Nat.mod_lt _ (by decide); omega⟩

/-- The rotation identity involves only four leap phases and seven weekday offsets. -/
private theorem model_rotation : ∀ (p : Fin 4) (o : Fin 7) (i : Fin 28),
    model p o i = model 0 2 (i + shiftBy p o) := by
  decide +kernel

private theorem count_eq {y z d e w v : ℕ} (hw : w < 7) (hv : v < 7)
    (hLeap : isLeap y = isLeap z) (hOffset : offset y d w = offset z e v) :
    count y d w = count z e v := by
  have hOff := congrArg Fin.val hOffset
  change (daysBeforeYear y + (d - 1) + 7 - w) % 7 =
    (daysBeforeYear z + (e - 1) + 7 - v) % 7 at hOff
  have hMonth (m : ℕ) : daysBeforeMonth y m = daysBeforeMonth z m := by
    unfold daysBeforeMonth
    simp [monthLength, hLeap]
  have modTest (a d w b : ℕ) (hw : w < 7) :
      (a + b + (d - 1)) % 7 = w ↔
        ((a + (d - 1) + 7 - w) % 7 + b) % 7 = 0 := by omega
  have hPred :
      (fun i => weekday y (i + 1) d == w) = (fun i => weekday z (i + 1) e == v) := by
    funext i
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, weekday]
    rw [modTest _ _ _ _ hw, modTest _ _ _ _ hv, hOff, hMonth]
  simp only [count, hPred]

theorem rotation (start : ℕ) (hs : 1 ≤ start)
    (clean : ∀ i : Fin 28, (start + i.val) % 100 = 0 → (start + i.val) % 400 = 0)
    (day w : ℕ) (_hd : 1 ≤ day) (_hd' : day ≤ 28) (hw : w < 7) :
    ∃ shift : Fin 28, ∀ i : Fin 28,
      count (start + i.val) day w = count (1901 + (i + shift).val) 13 4 := by
  have baseClean : ∀ i < 28, (1901 + i) % 100 = 0 → (1901 + i) % 400 = 0 := by
    intro i hi h
    omega
  have basePhase : phase 1901 = 0 := by decide
  have baseOffset : offset 1901 13 4 = 2 := by decide
  let shift := shiftBy (phase start) (offset start day w)
  refine ⟨shift, fun i => ?_⟩
  have lhs := calendar_eq_model (day := day) hs hw (fun j hj => clean ⟨j, hj⟩) i
  have rhs := calendar_eq_model (start := 1901) (day := 13) (w := 4)
    (by decide) (by decide) baseClean (i + shift)
  rw [basePhase, baseOffset] at rhs
  have matchState := lhs.trans ((model_rotation (phase start) (offset start day w) i).trans rhs.symm)
  apply count_eq hw (by decide) (congrArg Prod.fst matchState)
  exact Fin.ext (congrArg Prod.snd matchState)

end OMA.A101312Rotation
