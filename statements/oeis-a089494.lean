import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Set.Finite.Basic

/-!
# A089494: Finitely many palindromes in reverse-and-add trajectories

Source: https://oeis.org/A089494
The representatives are defined by https://oeis.org/A070788.

Klaus Brockhaus conjectured that the trajectory of every term of A070788
contains only finitely many palindromes. A term of A070788 is a positive
integer whose trajectory does not meet the trajectory of a smaller positive
integer. A trajectory includes its starting value. Trajectories join when
they share a value, possibly at different steps. The criterion defines
membership directly without using conjectural table entries. A positive
trajectory strictly increases, so each palindrome value occurs once.
-/

namespace OMA.S_oeis_a089494

def reverseDigits (n : ℕ) : ℕ :=
  Nat.ofDigits 10 (Nat.digits 10 n).reverse

def trajectory (n : ℕ) : ℕ → ℕ :=
  Nat.rec n (fun _ m => m + reverseDigits m)

def joins (n m : ℕ) : Prop :=
  ∃ i j : ℕ, trajectory n i = trajectory m j

theorem main : ∀ n : ℕ, 0 < n →
    (∀ m : ℕ, 0 < m → m < n → ¬ joins n m) →
    (Set.range (trajectory n) ∩ {m : ℕ | reverseDigits m = m}).Finite := by
  sorry

end OMA.S_oeis_a089494
