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

end NonorthogonalSums

#print axioms NonorthogonalSums.twoHoleMate_spec
