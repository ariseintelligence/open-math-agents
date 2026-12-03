import OMAReductions.R_oeis_a376118_R1

-- Credit: @ariseintelligence

namespace OMA.R_oeis_a376118_R1_H1_R1

open OMA.S_oeis_a376118

private theorem split_count (lo hi : Nat) (h : lo ≤ hi) :
    Set.ncard {p : Nat | IsTerm p ∧ p < hi} =
      Set.ncard {p : Nat | IsTerm p ∧ p < lo} +
        Set.ncard {p : Nat | IsTerm p ∧ lo ≤ p ∧ p < hi} := by
  let lower : Set Nat := {p | IsTerm p ∧ p < lo}
  let band : Set Nat := {p | IsTerm p ∧ lo ≤ p ∧ p < hi}
  have hpartition : {p : Nat | IsTerm p ∧ p < hi} = lower ∪ band := by
    ext p
    constructor
    · rintro ⟨hp, hhi⟩
      rcases lt_or_ge p lo with hlow | hband
      · exact Or.inl ⟨hp, hlow⟩
      · exact Or.inr ⟨hp, hband, hhi⟩
    · rintro (⟨hp, hlow⟩ | ⟨hp, _, hhi⟩)
      · exact ⟨hp, lt_of_lt_of_le hlow h⟩
      · exact ⟨hp, hhi⟩
  have hdisjoint : Disjoint lower band := by
    refine Set.disjoint_left.mpr fun p hlo hband => ?_
    exact (not_lt_of_ge hband.2.1) hlo.2
  have hlfin : lower.Finite := (Set.finite_lt_nat lo).subset (fun _ hp => hp.2)
  have hbfin : band.Finite := (Set.finite_lt_nat hi).subset (fun _ hp => hp.2.2)
  rw [hpartition, Set.ncard_union_eq hdisjoint hlfin hbfin]

/-- Count the terms below `10^14`. -/
def H1 : Prop :=
  Set.ncard {p : Nat | IsTerm p ∧ p < 100 ^ 7} = 16

/-- Count the terms in the fifteen- and sixteen-digit interval. -/
def H2 : Prop :=
  Set.ncard {p : Nat | IsTerm p ∧ 100 ^ 7 ≤ p ∧ p < 100 ^ 8} = 3

/-- Count the terms in the seventeen- and eighteen-digit interval. -/
def H3 : Prop :=
  Set.ncard {p : Nat | IsTerm p ∧ 100 ^ 8 ≤ p ∧ p < 100 ^ 9} = 73

theorem main : H1 → H2 → H3 → OMA.R_oeis_a376118_R1.H1 := by
  intro h1 h2 h3
  change Set.ncard {p : Nat | IsTerm p ∧ p < 100 ^ 9} = 92
  rw [split_count (100 ^ 8) (100 ^ 9) (by decide), split_count (100 ^ 7) (100 ^ 8) (by decide)]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) h1 h2) h3

end OMA.R_oeis_a376118_R1_H1_R1
