import Mathlib

/-!
# Adjacent transpositions on the local grid paths

An even interval is paired by successive transpositions. In an even cycle,
removing vertices at opposite parity leaves two such intervals.
-/

namespace NonorthogonalSums

/-- Pair consecutive points of an interval starting at `first`. -/
def intervalMate (first i : ℕ) : ℕ :=
  if (i - first) % 2 = 0 then i + 1 else i - 1

theorem intervalMate_spec {first len i : ℕ}
    (hEven : len % 2 = 0) (hlo : first ≤ i) (hhi : i < first + len) :
    first ≤ intervalMate first i ∧ intervalMate first i < first + len ∧
    (intervalMate first i = i + 1 ∨ i = intervalMate first i + 1) ∧
    intervalMate first (intervalMate first i) = i := by
  unfold intervalMate
  by_cases hOdd : (i - first) % 2 = 0
  · rw [if_pos hOdd]
    have hNext : (i + 1 - first) % 2 ≠ 0 := by omega
    rw [if_neg hNext]
    omega
  · rw [if_neg hOdd]
    have hPrev : (i - 1 - first) % 2 = 0 := by omega
    rw [if_pos hPrev]
    omega

/-- The matching after rotating the first hole to zero. The second hole
has odd index because the two holes came from opposite parity classes. -/
def twoHoleMate (hole i : ℕ) : ℕ :=
  if i < hole then intervalMate 1 i else intervalMate (hole + 1) i

theorem twoHoleMate_spec {len hole i : ℕ}
    (hEven : len % 2 = 0) (hOdd : hole % 2 = 1) (hHole : hole < len)
    (hi : i < len) (hi0 : i ≠ 0) (hiHole : i ≠ hole) :
    twoHoleMate hole i < len ∧ twoHoleMate hole i ≠ 0 ∧
    twoHoleMate hole i ≠ hole ∧
    (twoHoleMate hole i = i + 1 ∨ i = twoHoleMate hole i + 1) ∧
    twoHoleMate hole (twoHoleMate hole i) = i := by
  by_cases h : i < hole
  · have ⟨hLo, hHi, hStep, hInv⟩ := intervalMate_spec
        (first := 1) (len := hole - 1) (i := i) (by omega) (by omega) (by omega)
    have hLeft : intervalMate 1 i < hole := by omega
    simp only [twoHoleMate, if_pos h, if_pos hLeft]
    exact ⟨hLeft.trans hHole, by omega, hLeft.ne, hStep, hInv⟩
  · have ⟨hLo, hHi, hStep, hInv⟩ := intervalMate_spec
        (first := hole + 1) (len := len - (hole + 1)) (i := i)
        (by omega) (by omega) (by omega)
    have hRight : ¬ intervalMate (hole + 1) i < hole := by omega
    simp only [twoHoleMate, if_neg h, if_neg hRight]
    exact ⟨by omega, by omega, by omega, hStep, hInv⟩

/-- Removing one vertex from an odd cyclic row or column leaves an even
path. This pairs its vertices by adjacent moves modulo the length. -/
theorem cyclic_path_matching {d : ℕ} [NeZero d] (hOdd : d % 2 = 1)
    (hole : ZMod d) :
    ∃ f : ZMod d → ZMod d, ∀ z ≠ hole,
      f z ≠ hole ∧ (f z = z + 1 ∨ f z = z - 1) ∧ f (f z) = z := by
  let f (z : ZMod d) : ZMod d := (intervalMate 1 (z - hole).val : ZMod d) + hole
  refine ⟨f, ?_⟩
  intro z hz
  let t := (z - hole).val
  have ht : t < d := ZMod.val_lt _
  have ht0 : t ≠ 0 := by
    intro h
    exact hz (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h))
  have hVal : (t : ZMod d) = z - hole := ZMod.natCast_zmod_val _
  have ⟨hPos, hLt, hNext, hInv⟩ := intervalMate_spec (first := 1)
    (len := d - 1) (i := t) (by omega) (by omega) (by omega)
  have hvMove : (f z - hole).val = intervalMate 1 t := by
    change ((intervalMate 1 t : ZMod d) + hole - hole).val = intervalMate 1 t
    rw [add_sub_cancel_right, ZMod.val_natCast_of_lt (by omega : intervalMate 1 t < d)]
  refine ⟨?_, ?_, ?_⟩
  · intro hEq
    rw [hEq, sub_self, ZMod.val_zero] at hvMove
    omega
  · rcases hNext with hNext | hPrev
    · left
      change (intervalMate 1 t : ZMod d) + hole = z + 1
      rw [hNext, Nat.cast_add, Nat.cast_one, hVal]
      abel
    · right
      have hCast := congrArg (fun k : ℕ => (k : ZMod d)) hPrev
      push_cast at hCast
      rw [hVal] at hCast
      have hMate : (intervalMate 1 t : ZMod d) = z - hole - 1 := by
        rw [hCast]
        abel
      change (intervalMate 1 t : ZMod d) + hole = z - 1
      rw [hMate]
      abel
  · change (intervalMate 1 (f z - hole).val : ZMod d) + hole = z
    rw [hvMove, hInv, hVal, sub_add_cancel]

end NonorthogonalSums

#print axioms NonorthogonalSums.twoHoleMate_spec

#print axioms NonorthogonalSums.cyclic_path_matching
