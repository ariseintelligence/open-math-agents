import PureLeafRows

namespace NonorthogonalSums

/-- If the upper row has a reserved point, the same three rows still
have a cover when the middle row is absent, complete, or missing the
same column. This also applies when the first prime is three. -/
theorem cover_leaf_rows_with_upper_hole {p : ℕ} [NeZero p] (pOdd : p % 2 = 1)
    {X : Type*} (R : X → X → Prop) (symm : ∀ ⦃x y⦄,R x y → R y x)
    (mid low high : ZMod p → X) (hmid : Function.Injective mid)
    (hlow : Function.Injective low) (hhigh : Function.Injective high)
    (sepML : Disjoint (mid '' Set.univ) (low '' Set.univ))
    (sepMH : Disjoint (mid '' Set.univ) (high '' Set.univ))
    (sepLH : Disjoint (low '' Set.univ) (high '' Set.univ))
    (stepL : ∀ x y,unitCycleStep x y → R (low x) (low y))
    (stepH : ∀ x y,unitCycleStep x y → R (high x) (high y))
    (a : ZMod p) (kept : Set (ZMod p))
    (hKept : kept = ∅ ∨ kept = Set.univ ∨ kept = {x | x ≠ a})
    (joinL : ∀ x ∈ kept,R (mid x) (low x)) (joinH : ∀ x ∈ kept,R (mid x) (high x)) :
    HasCover R (mid '' kept ∪ low '' Set.univ ∪ high '' {x | x ≠ a}) := by
  let A : Set (ZMod p) := {x | x ≠ a}
  have subset (f : ZMod p → X) : f '' A ⊆ f '' Set.univ :=
    Set.image_mono (Set.subset_univ _)
  have hL := cover_unit_cycle.image low hlow stepL
  have hH := (unit_cycle_single_hole pOdd a).image high hhigh stepH
  rcases hKept with h | h | h
  · subst kept
    simpa only [Set.image_empty,Set.empty_union] using hL.union hH (sepLH.mono_right (subset high))
  · subst kept
    have hC := HasCover.of_swap_images R Set.univ mid low hmid hlow.injOn sepML joinL
      (fun x hx => symm (joinL x hx))
    exact hC.union hH (Set.disjoint_union_left.mpr ⟨sepMH.mono_right (subset high),
      sepLH.mono_right (subset high)⟩)
  · subst kept
    have hC := HasCover.of_swap_images R A mid high hmid hhigh.injOn
      (sepMH.mono (subset mid) (subset high)) joinH (fun x hx => symm (joinH x hx))
    have hDis : Disjoint (mid '' A ∪ high '' A) (low '' Set.univ) :=
      Set.disjoint_union_left.mpr ⟨sepML.mono_left (subset mid),sepLH.symm.mono_left (subset high)⟩
    change HasCover R (mid '' A ∪ low '' Set.univ ∪ high '' A)
    rw [show mid '' A ∪ low '' Set.univ ∪ high '' A =
      (mid '' A ∪ high '' A) ∪ low '' Set.univ by ac_rfl]
    exact hC.union hL hDis

end NonorthogonalSums

#print axioms NonorthogonalSums.cover_leaf_rows_with_upper_hole
