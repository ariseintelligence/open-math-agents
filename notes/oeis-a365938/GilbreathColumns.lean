import OMAStatements.S_oeis_a365938

namespace A365938

open OMA.S_oeis_a365938

theorem even_from_third_column (k j : ℕ) (hj : 2 ≤ j) : Even (G k j) := by
  induction k generalizing j with
  | zero => exact Nat.totient_even (by omega)
  | succ k ih =>
    have ha := Nat.even_iff.mp (ih (j + 1) (by omega))
    have hb := Nat.even_iff.mp (ih j hj)
    rw [G, Nat.even_iff]
    by_cases h : G k j ≤ G k (j + 1)
    · rw [Int.natAbs_natCast_sub_natCast_of_ge h]
      omega
    · rw [Int.natAbs_natCast_sub_natCast_of_le (le_of_not_ge h)]
      omega

theorem first_column_of_second (h : ∀ k : ℕ, G k 1 = 1) :
    ∀ k : ℕ, G k 0 = if Even k then 1 else 0 := by
  intro k
  induction k with
  | zero => decide
  | succ k ih =>
    have hp : Even (k + 1) ↔ ¬ Even k := by
      rw [Nat.even_iff, Nat.even_iff]
      omega
    by_cases hk : Even k <;> simp [G, h k, ih, hp, hk]

theorem second_column_of_bounded_third (h : ∀ k : ℕ, G k 2 ≤ 2) :
    ∀ k : ℕ, G k 1 = 1 := by
  intro k
  induction k with
  | zero => decide
  | succ k ih =>
    have hm := Nat.even_iff.mp (even_from_third_column k 2 (by decide))
    have hc : G k 2 = 0 ∨ G k 2 = 2 := by have := h k; omega
    rcases hc with he | he <;> simp [G, ih, he]

theorem bounded_third_of_second (h : ∀ k : ℕ, G k 1 = 1) : ∀ k : ℕ, G k 2 ≤ 2 := by
  intro k
  have hh : Int.natAbs ((G k 2 : ℤ) - ((1 : ℕ) : ℤ)) = 1 := by
    simpa only [G, h k] using h (k + 1)
  by_cases hc : 1 ≤ G k 2
  · rw [Int.natAbs_natCast_sub_natCast_of_ge hc] at hh
    omega
  · omega

/-- The two conjectured columns are equivalent to a bound on the third column. -/
theorem conjecture_iff_third_column_le_two :
    (type_of% @OMA.S_oeis_a365938.main) ↔ ∀ k : ℕ, G k 2 ≤ 2 := by
  constructor
  · exact fun h => bounded_third_of_second h.2
  · intro h
    have hs := second_column_of_bounded_third h
    exact ⟨first_column_of_second hs, hs⟩

end A365938

#print axioms A365938.conjecture_iff_third_column_le_two
