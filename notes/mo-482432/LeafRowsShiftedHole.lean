import LeafRowsReserved

namespace NonorthogonalSums

theorem cover_leaf_rows_with_lower_root {p : ℕ} [NeZero p] (pOdd : p % 2 = 1)
    {X : Type*} (R : X → X → Prop) (symm : ∀ ⦃x y⦄, R x y → R y x)
    (mid low high : ZMod p → X) (hmid : Function.Injective mid)
    (hlow : Function.Injective low) (hhigh : Function.Injective high)
    (sepML : Disjoint (mid '' Set.univ) (low '' Set.univ))
    (sepMH : Disjoint (mid '' Set.univ) (high '' Set.univ))
    (sepLH : Disjoint (low '' Set.univ) (high '' Set.univ))
    (stepH : ∀ x y, unitCycleStep x y → R (high x) (high y))
    (a b : ZMod p) (joinL : ∀ x ≠ a, R (mid x) (low x)) :
    HasCover R (mid '' {x | x ≠ a} ∪ low '' {x | x ≠ a} ∪ high '' {x | x ≠ b}) := by
  let A : Set (ZMod p) := {x | x ≠ a}
  let C : Set (ZMod p) := {x | x ≠ b}
  have subset (f : ZMod p → X) (S : Set (ZMod p)) : f '' S ⊆ f '' Set.univ :=
    Set.image_mono (Set.subset_univ _)
  have hML := HasCover.of_swap_images R A mid low hmid hlow.injOn
    (sepML.mono (subset mid A) (subset low A)) joinL (fun x hx => symm (joinL x hx))
  have hH := (unit_cycle_single_hole pOdd b).image high hhigh stepH
  exact hML.union hH (Set.disjoint_union_left.mpr
    ⟨sepMH.mono (subset mid A) (subset high C), sepLH.mono (subset low A) (subset high C)⟩)

theorem cover_leaf_rows_with_upper_root {p : ℕ} [NeZero p] (pOdd : p % 2 = 1)
    {X : Type*} (R : X → X → Prop) (symm : ∀ ⦃x y⦄, R x y → R y x)
    (mid low high : ZMod p → X) (hmid : Function.Injective mid)
    (hlow : Function.Injective low) (hhigh : Function.Injective high)
    (sepML : Disjoint (mid '' Set.univ) (low '' Set.univ))
    (sepMH : Disjoint (mid '' Set.univ) (high '' Set.univ))
    (sepLH : Disjoint (low '' Set.univ) (high '' Set.univ))
    (stepL : ∀ x y, unitCycleStep x y → R (low x) (low y))
    (a b : ZMod p) (hb : b ≠ a) (joinL : R (mid b) (low b))
    (joinH : ∀ x ≠ a, R (mid x) (high x)) :
    HasCover R (mid '' {x | x ≠ a} ∪ low '' Set.univ ∪ high '' {x | x ≠ a ∧ x ≠ b}) := by
  let A : Set (ZMod p) := {x | x ≠ a}
  let C : Set (ZMod p) := {x | x ≠ a ∧ x ≠ b}
  let B : Set (ZMod p) := {x | x ≠ b}
  have subset (f : ZMod p → X) (S : Set (ZMod p)) : f '' S ⊆ f '' Set.univ :=
    Set.image_mono (Set.subset_univ _)
  have hbC : Disjoint ({b} : Set (ZMod p)) C := by
    apply Set.disjoint_left.mpr
    intro x hx hc
    exact hc.2 (Set.mem_singleton_iff.mp hx)
  have hML := HasCover.of_swap_images R ({b} : Set (ZMod p)) mid low hmid hlow.injOn
    (sepML.mono (subset mid _) (subset low _))
    (fun x hx => (Set.mem_singleton_iff.mp hx).symm ▸ joinL)
    (fun x hx => (Set.mem_singleton_iff.mp hx).symm ▸ symm joinL)
  have hMH := HasCover.of_swap_images R C mid high hmid hhigh.injOn
    (sepMH.mono (subset mid _) (subset high _)) (fun x hx => joinH x hx.1)
    (fun x hx => symm (joinH x hx.1))
  have hL := (unit_cycle_single_hole pOdd b).image low hlow stepL
  have hSep1 : Disjoint (mid '' {b} ∪ low '' {b}) (mid '' C ∪ high '' C) :=
    Set.disjoint_union_left.mpr
      ⟨Set.disjoint_union_right.mpr
          ⟨Set.disjoint_image_of_injective hmid hbC, sepMH.mono (subset mid _) (subset high _)⟩,
        Set.disjoint_union_right.mpr
          ⟨sepML.symm.mono (subset low _) (subset mid _), sepLH.mono (subset low _) (subset high _)⟩⟩
  have hSep2 : Disjoint ((mid '' {b} ∪ low '' {b}) ∪ (mid '' C ∪ high '' C)) (low '' B) :=
    Set.disjoint_union_left.mpr
      ⟨Set.disjoint_union_left.mpr
          ⟨sepML.mono (subset mid _) (subset low _), Set.disjoint_image_of_injective hlow
            (Set.disjoint_left.mpr (fun x hx hy => hy (Set.mem_singleton_iff.mp hx)))⟩,
        Set.disjoint_union_left.mpr
          ⟨sepML.mono (subset mid _) (subset low _), sepLH.symm.mono (subset high _) (subset low _)⟩⟩
  have hA : ({b} : Set (ZMod p)) ∪ C = A := by
    ext x
    constructor
    · rintro (hx | hx)
      · exact (Set.mem_singleton_iff.mp hx).symm ▸ hb
      · exact hx.1
    · intro hx
      by_cases he : x = b
      · exact Or.inl he
      · exact Or.inr ⟨hx,he⟩
  have hB : ({b} : Set (ZMod p)) ∪ B = Set.univ := by
    ext x
    simp [B, em]
  have hResult := (hML.union hMH hSep1).union hL hSep2
  change HasCover R (((mid '' {b} ∪ low '' {b}) ∪ (mid '' C ∪ high '' C)) ∪ low '' B) at hResult
  change HasCover R (mid '' A ∪ low '' Set.univ ∪ high '' C)
  rw [show ((mid '' {b} ∪ low '' {b}) ∪ (mid '' C ∪ high '' C)) ∪ low '' B =
      (mid '' {b} ∪ mid '' C) ∪ (low '' {b} ∪ low '' B) ∪ high '' C by ac_rfl,
    ← Set.image_union, ← Set.image_union, hA, hB] at hResult
  exact hResult

end NonorthogonalSums

#print axioms NonorthogonalSums.cover_leaf_rows_with_lower_root
#print axioms NonorthogonalSums.cover_leaf_rows_with_upper_root
