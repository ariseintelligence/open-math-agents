import OddReturnMap

namespace CycleReturn

abbrev OddPair := ℕ × ℕ

def OddSectionEdge (h : ℕ) (s t : OddPair) : Prop :=
  OddUnmarked h s.1 s.2 ∧ t = oddNext h s.1 s.2

abbrev OddSectionPath (h : ℕ) : OddPair → OddPair → Prop :=
  Relation.ReflTransGen (OddSectionEdge h)

def lowEntry (h : ℕ) : OddPair := (1,h-1)
def upperEntry (h : ℕ) : OddPair := (h,2*h-1)
def twistedEntry (h : ℕ) : OddPair := (2*h-1,h)
def lowExit (h : ℕ) : OddPair := (h,2*h-2)
def upperExit (h : ℕ) : OddPair := (2*h-1,2*h-1)

theorem odd_section_step {h : ℕ} {s t : OddPair}
    (hs : OddUnmarked h s.1 s.2) (ht : t = oddNext h s.1 s.2) : OddSectionPath h s t :=
  Relation.ReflTransGen.single ⟨hs,ht⟩

local macro "odd_edge_by_arithmetic" : tactic => `(tactic|
  (apply odd_section_step
   · simp [OddUnmarked, marked_odd] <;> omega
   · simp only [oddNext, oddSchedule]
     split_ifs <;> simp at * <;> omega))

private theorem right_to_left (h q : ℕ) (hh : 3 ≤ h) (hq : 1 ≤ q)
    (hq' : q ≤ 2*h-1) (different : q ≠ h) :
    OddSectionPath h (2*h,q) (q,0) := by odd_edge_by_arithmetic

private theorem high_left_to_bottom (h k : ℕ) (hh : 3 ≤ h) (hk : h ≤ k) (hk' : k ≤ 2*h-1) :
    OddSectionPath h (k,0) (0,2*h-1-k) := by odd_edge_by_arithmetic

private theorem bottom_to_high_right (h q : ℕ) (hh : 3 ≤ h) (hq : 2 ≤ q) (hq' : q ≤ h-2) :
    OddSectionPath h (0,q) (2*h,2*h+1-q) := by odd_edge_by_arithmetic

private theorem low_left_to_top (h k : ℕ) (hh : 3 ≤ h) (hk : 1 ≤ k) (hk' : k ≤ h-2) :
    OddSectionPath h (k,0) (2*h-k,2*h) := by odd_edge_by_arithmetic

private theorem top_to_low_right (h p : ℕ) (hh : 3 ≤ h) (hp : h+2 ≤ p) (hp' : p ≤ 2*h-1) :
    OddSectionPath h (p,2*h) (2*h,2*h+1-p) := by odd_edge_by_arithmetic

private theorem corner_start (h : ℕ) (hh : 3 ≤ h) :
    OddSectionPath h (0,0) (2*h,2*h) := by odd_edge_by_arithmetic

private theorem corner_next (h : ℕ) (hh : 3 ≤ h) :
    OddSectionPath h (2*h,2*h) (2*h,1) := by odd_edge_by_arithmetic

private theorem low_left_finish (h : ℕ) (hh : 3 ≤ h) :
    OddSectionPath h (h-1,0) (lowExit h) := by
  unfold lowExit
  odd_edge_by_arithmetic

private theorem bottom_one_finish (h : ℕ) (hh : 3 ≤ h) :
    OddSectionPath h (0,1) (upperExit h) := by
  unfold upperExit
  odd_edge_by_arithmetic

private theorem low_entry_right (h : ℕ) (hh : 3 ≤ h) :
    OddSectionPath h (lowEntry h) (2*h,h+2) := by
  unfold lowEntry
  odd_edge_by_arithmetic

private theorem upper_entry_right (h : ℕ) (hh : 3 ≤ h) :
    OddSectionPath h (upperEntry h) (2*h,h+1) := by
  unfold upperEntry
  odd_edge_by_arithmetic

private theorem twisted_entry_left (h : ℕ) (hh : 3 ≤ h) :
    OddSectionPath h (twistedEntry h) (h,0) := by
  unfold twistedEntry
  odd_edge_by_arithmetic

private theorem bottom_last_to_top (h : ℕ) (hh : 3 ≤ h) :
    OddSectionPath h (0,h-1) (h+1,2*h) := by odd_edge_by_arithmetic

private theorem top_last_to_top (h : ℕ) (hh : 3 ≤ h) :
    OddSectionPath h (h+1,2*h) (h,2*h) := by odd_edge_by_arithmetic

private theorem top_last_to_bottom (h : ℕ) (hh : 3 ≤ h) :
    OddSectionPath h (h,2*h) (0,h) := by odd_edge_by_arithmetic

private theorem bottom_last_to_entry (h : ℕ) (hh : 3 ≤ h) :
    OddSectionPath h (0,h) (upperEntry h) := by
  unfold upperEntry
  odd_edge_by_arithmetic

private theorem twisted_entry_bottom (h : ℕ) (hh : 3 ≤ h) :
    OddSectionPath h (twistedEntry h) (0,h-1) := by
  have route := high_left_to_bottom h h hh le_rfl (by omega)
  rw [show 2*h-1-h = h-1 by omega] at route
  exact (twisted_entry_left h hh).trans route

private theorem twisted_entry_top (h : ℕ) (hh : 3 ≤ h) :
    OddSectionPath h (twistedEntry h) (h+1,2*h) :=
  (twisted_entry_bottom h hh).trans (bottom_last_to_top h hh)

theorem odd_short_boundary_route (h : ℕ) (hh : 3 ≤ h) :
    OddSectionPath h (twistedEntry h) (upperEntry h) :=
  (twisted_entry_top h hh).trans ((top_last_to_top h hh).trans
    ((top_last_to_bottom h hh).trans (bottom_last_to_entry h hh)))

private theorem low_left_right_next (h k : ℕ) (hh : 3 ≤ h) (hk : 1 ≤ k) (hk' : k ≤ h-2) :
    OddSectionPath h (k,0) (2*h,k+1) := by
  have route := top_to_low_right h (2*h-k) hh (by omega) (by omega)
  rw [show 2*h+1-(2*h-k) = k+1 by omega] at route
  exact (low_left_to_top h k hh hk hk').trans route

private theorem high_left_right_next (h k : ℕ) (hh : 3 ≤ h)
    (hk : h+1 ≤ k) (hk' : k+2 ≤ 2*h-1) : OddSectionPath h (k,0) (2*h,k+2) := by
  have route := bottom_to_high_right h (2*h-1-k) hh (by omega) (by omega)
  rw [show 2*h+1-(2*h-1-k) = k+2 by omega] at route
  exact (high_left_to_bottom h k hh (by omega) (by omega)).trans route

private theorem walk_low_left (h j : ℕ) (hh : 3 ≤ h) (hj : 1+j ≤ h-1) :
    OddSectionPath h (1,0) (1+j,0) := by
  induction j with
  | zero => exact .refl
  | succ j ih =>
      have entry := low_left_right_next h (1+j) hh (by omega) (by omega)
      have leave := right_to_left h (1+j+1) hh (by omega) (by omega) (by omega)
      exact (ih (by omega)).trans (entry.trans leave)

private theorem walk_high_left (h k j : ℕ) (hh : 3 ≤ h)
    (hk : h+1 ≤ k) (hj : k+2*j ≤ 2*h-1) :
    OddSectionPath h (k,0) (k+2*j,0) := by
  induction j with
  | zero =>
      simpa using (Relation.ReflTransGen.refl : OddSectionPath h (k,0) (k,0))
  | succ j ih =>
      have entry := high_left_right_next h (k+2*j) hh (by omega) (by omega)
      have leave := right_to_left h (k+2*j+2) hh (by omega) (by omega) (by omega)
      simpa only [show k+2*j+2 = k+2*(j+1) by omega] using
        (ih (by omega)).trans (entry.trans leave)

private theorem last_high_left_to_corner (h : ℕ) (hh : 3 ≤ h) :
    OddSectionPath h (2*h-1,0) (2*h,2*h) := by
  have route := high_left_to_bottom h (2*h-1) hh (by omega) (by omega)
  rw [Nat.sub_self] at route
  exact route.trans (corner_start h hh)

private theorem from_corner_to_low (h : ℕ) (hh : 3 ≤ h) :
    OddSectionPath h (2*h,2*h) (1,0) :=
  (corner_next h hh).trans (right_to_left h 1 hh (by omega) (by omega) (by omega))

private theorem last_high_left_to_low_exit (h : ℕ) (hh : 3 ≤ h) :
    OddSectionPath h (2*h-1,0) (lowExit h) := by
  have route := walk_low_left h (h-2) hh (by omega)
  rw [show 1+(h-2) = h-1 by omega] at route
  exact (last_high_left_to_corner h hh).trans ((from_corner_to_low h hh).trans
    (route.trans (low_left_finish h hh)))

private theorem even_high_left_exit (h k : ℕ) (hh : 3 ≤ h)
    (hk : h+1 ≤ k) (hk' : k ≤ 2*h-1) (even : k % 2 = 0) :
    OddSectionPath h (k,0) (upperExit h) := by
  have route := walk_high_left h k ((2*h-2-k)/2) hh hk (by omega)
  rw [show k+2*((2*h-2-k)/2) = 2*h-2 by omega] at route
  have finish := high_left_to_bottom h (2*h-2) hh (by omega) (by omega)
  rw [show 2*h-1-(2*h-2) = 1 by omega] at finish
  exact route.trans (finish.trans (bottom_one_finish h hh))

private theorem odd_high_left_exit (h k : ℕ) (hh : 3 ≤ h)
    (hk : h+1 ≤ k) (hk' : k ≤ 2*h-1) (odd : k % 2 = 1) :
    OddSectionPath h (k,0) (lowExit h) := by
  have route := walk_high_left h k ((2*h-1-k)/2) hh hk (by omega)
  rw [show k+2*((2*h-1-k)/2) = 2*h-1 by omega] at route
  exact route.trans (last_high_left_to_low_exit h hh)

private theorem low_entry_left (h : ℕ) (hh : 3 ≤ h) : OddSectionPath h (lowEntry h) (h+2,0) :=
  (low_entry_right h hh).trans (right_to_left h (h+2) hh (by omega) (by omega) (by omega))

private theorem upper_entry_left (h : ℕ) (hh : 3 ≤ h) : OddSectionPath h (upperEntry h) (h+1,0) :=
  (upper_entry_right h hh).trans (right_to_left h (h+1) hh (by omega) (by omega) (by omega))

/-- The two long boundary routes exchange their endpoints when the
half-modulus changes parity. -/
theorem odd_long_boundary_routes (h : ℕ) (hh : 3 ≤ h) :
    if h % 2 = 0 then
      OddSectionPath h (lowEntry h) (upperExit h) ∧ OddSectionPath h (upperEntry h) (lowExit h)
    else OddSectionPath h (lowEntry h) (lowExit h) ∧ OddSectionPath h (upperEntry h) (upperExit h) := by
  by_cases even : h % 2 = 0
  · rw [if_pos even]
    exact ⟨(low_entry_left h hh).trans (even_high_left_exit h (h+2) hh (by omega) (by omega) (by omega)),
      (upper_entry_left h hh).trans (odd_high_left_exit h (h+1) hh (by omega) (by omega) (by omega))⟩
  · rw [if_neg even]
    exact ⟨(low_entry_left h hh).trans (odd_high_left_exit h (h+2) hh (by omega) (by omega) (by omega)),
      (upper_entry_left h hh).trans (even_high_left_exit h (h+1) hh (by omega) (by omega) (by omega))⟩

def ReachedFromBoundaryEntry (h : ℕ) (s : OddPair) : Prop :=
  OddSectionPath h (lowEntry h) s ∨ OddSectionPath h (upperEntry h) s ∨
    OddSectionPath h (twistedEntry h) s

private theorem ReachedFromBoundaryEntry.trans {h : ℕ} {s t : OddPair}
    (start : ReachedFromBoundaryEntry h s) (route : OddSectionPath h s t) :
    ReachedFromBoundaryEntry h t := by
  rcases start with path | path | path
  · exact Or.inl (path.trans route)
  · exact Or.inr (Or.inl (path.trans route))
  · exact Or.inr (Or.inr (path.trans route))

private theorem reached_left_high (h k : ℕ) (hh : 3 ≤ h)
    (hk : h+1 ≤ k) (hk' : k ≤ 2*h-1) : ReachedFromBoundaryEntry h (k,0) := by
  by_cases same : k % 2 = (h+1) % 2
  · have route := walk_high_left h (h+1) ((k-(h+1))/2) hh (by omega) (by omega)
    rw [show h+1+2*((k-(h+1))/2) = k by omega] at route
    exact Or.inr (Or.inl ((upper_entry_left h hh).trans route))
  · have route := walk_high_left h (h+2) ((k-(h+2))/2) hh (by omega) (by omega)
    rw [show h+2+2*((k-(h+2))/2) = k by omega] at route
    exact Or.inl ((low_entry_left h hh).trans route)

private theorem reached_corner (h : ℕ) (hh : 3 ≤ h) : ReachedFromBoundaryEntry h (2*h,2*h) :=
  (reached_left_high h (2*h-1) hh (by omega) (by omega)).trans (last_high_left_to_corner h hh)

private theorem reached_low_left (h k : ℕ) (hh : 3 ≤ h) (hk : 1 ≤ k) (hk' : k ≤ h-1) :
    ReachedFromBoundaryEntry h (k,0) := by
  have route := walk_low_left h (k-1) hh (by omega)
  rw [show 1+(k-1) = k by omega] at route
  exact (reached_corner h hh).trans ((from_corner_to_low h hh).trans route)

/-- Every unmarked boundary cell lies on a route from one of the three
distinguished interior entries. -/
theorem odd_boundary_covered (h p q : ℕ) (hh : 3 ≤ h) (hu : OddUnmarked h p q)
    (outer : p = 0 ∨ q = 0 ∨ p = 2*h ∨ q = 2*h) : ReachedFromBoundaryEntry h (p,q) := by
  obtain ⟨hp,hq,hu⟩ := hu
  rw [marked_odd] at hu
  rcases outer with atBottom | atLeft | atRight | atTop
  · subst p
    have bound : q ≤ h := by omega
    by_cases last : q = h
    · subst q
      exact Or.inr (Or.inr ((twisted_entry_top h hh).trans
        ((top_last_to_top h hh).trans (top_last_to_bottom h hh))))
    by_cases near : q = h-1
    · subst q
      exact Or.inr (Or.inr (twisted_entry_bottom h hh))
    have route := high_left_to_bottom h (2*h-1-q) hh (by omega) (by omega)
    rw [show 2*h-1-(2*h-1-q) = q by omega] at route
    exact (reached_left_high h (2*h-1-q) hh (by omega) (by omega)).trans route
  · subst q
    have pBound : p ≤ 2*h-1 := by omega
    by_cases zero : p = 0
    · subst p
      have route := high_left_to_bottom h (2*h-1) hh (by omega) (by omega)
      rw [Nat.sub_self] at route
      exact (reached_left_high h (2*h-1) hh (by omega) (by omega)).trans route
    by_cases low : p < h
    · exact reached_low_left h p hh (by omega) (by omega)
    by_cases middle : p = h
    · subst p
      exact Or.inr (Or.inr (twisted_entry_left h hh))
    exact reached_left_high h p hh (by omega) pBound
  · subst p
    have qPos : 1 ≤ q := by omega
    have noMiddle : q ≠ h := by omega
    by_cases last : q = 2*h
    · subst q
      exact reached_corner h hh
    by_cases one : q = 1
    · subst q
      exact (reached_corner h hh).trans (corner_next h hh)
    by_cases low : q < h
    · have route := low_left_right_next h (q-1) hh (by omega) (by omega)
      rw [show q-1+1 = q by omega] at route
      exact (reached_low_left h (q-1) hh (by omega) (by omega)).trans route
    by_cases first : q = h+1
    · subst q
      exact Or.inr (Or.inl (upper_entry_right h hh))
    by_cases second : q = h+2
    · subst q
      exact Or.inl (low_entry_right h hh)
    have route := high_left_right_next h (q-2) hh (by omega) (by omega)
    rw [show q-2+2 = q by omega] at route
    exact (reached_left_high h (q-2) hh (by omega) (by omega)).trans route
  · subst q
    have pHigh : h ≤ p := by omega
    by_cases last : p = 2*h
    · subst p
      exact reached_corner h hh
    by_cases first : p = h
    · subst p
      exact Or.inr (Or.inr ((twisted_entry_top h hh).trans (top_last_to_top h hh)))
    by_cases second : p = h+1
    · subst p
      exact Or.inr (Or.inr (twisted_entry_top h hh))
    have route := low_left_to_top h (2*h-p) hh (by omega) (by omega)
    rw [show 2*h-(2*h-p) = p by omega] at route
    exact (reached_low_left h (2*h-p) hh (by omega) (by omega)).trans route

#print axioms odd_short_boundary_route
#print axioms odd_long_boundary_routes
#print axioms odd_boundary_covered

end CycleReturn
