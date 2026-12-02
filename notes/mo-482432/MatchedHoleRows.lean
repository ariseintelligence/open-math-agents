import LeafRowsReserved

namespace NonorthogonalSums

/-- Both outer rows may omit the same column when the middle is absent
or omits precisely that column as well. -/
theorem cover_leaf_rows_with_matching_holes {p : ℕ} [NeZero p] (pOdd : p % 2 = 1)
    {X : Type*} (R : X → X → Prop) (symm : ∀ ⦃x y⦄, R x y → R y x)
    (mid low high : ZMod p → X) (hmid : Function.Injective mid)
    (hlow : Function.Injective low) (hhigh : Function.Injective high)
    (sepML : Disjoint (mid '' Set.univ) (low '' Set.univ))
    (sepMH : Disjoint (mid '' Set.univ) (high '' Set.univ))
    (sepLH : Disjoint (low '' Set.univ) (high '' Set.univ))
    (stepL : ∀ x y, unitCycleStep x y → R (low x) (low y))
    (stepH : ∀ x y, unitCycleStep x y → R (high x) (high y))
    (a : ZMod p) (kept : Set (ZMod p))
    (hKept : kept = ∅ ∨ kept = {x | x ≠ a})
    (joinL : ∀ x ∈ kept, R (mid x) (low x)) :
    HasCover R (mid '' kept ∪ low '' {x | x ≠ a} ∪ high '' {x | x ≠ a}) := by
  let A : Set (ZMod p) := {x | x ≠ a}
  have subset (f : ZMod p → X) : f '' A ⊆ f '' Set.univ :=
    Set.image_mono (Set.subset_univ _)
  have hL := (unit_cycle_single_hole pOdd a).image low hlow stepL
  have hH := (unit_cycle_single_hole pOdd a).image high hhigh stepH
  have outerDisjoint := sepLH.mono (subset low) (subset high)
  rcases hKept with h | h
  · subst kept
    simpa only [Set.image_empty, Set.empty_union] using hL.union hH outerDisjoint
  · subst kept
    have hc := HasCover.of_swap_images R A mid low hmid hlow.injOn
      (sepML.mono (subset mid) (subset low)) joinL (fun x hx => symm (joinL x hx))
    exact hc.union hH (Set.disjoint_union_left.mpr
      ⟨sepMH.mono (subset mid) (subset high), outerDisjoint⟩)

end NonorthogonalSums

#print axioms NonorthogonalSums.cover_leaf_rows_with_matching_holes
