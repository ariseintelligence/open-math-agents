import OMAStatements.S_mo_510810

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

#print axioms run_blocks
#print axioms finish_at_wrap

end CycleReturn
