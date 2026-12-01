import CoupledPlaneTools

namespace NonorthogonalSums

private theorem cover_unit_cycle {p : ℕ} : HasCover (unitCycleStep (n := p)) Set.univ :=
  ⟨fun x => x+1,fun _ _ => Set.mem_univ _,fun _ _ _ _ h => add_right_cancel h,fun _ _ => Or.inl rfl⟩

set_option maxHeartbeats 1300000 in
/-- The middle row may be absent, complete, or missing one point. In
the last case its two neighboring rows absorb all other middle points,
leaving one punctured cycle and one adjacent pair. -/
theorem cover_leaf_rows {p : ℕ} [NeZero p] (pOdd : p % 2 = 1) (pLarge : 2 < p)
    {X : Type*} (R : X → X → Prop) (symm : ∀ ⦃x y⦄,R x y → R y x)
    (mid low high : ZMod p → X) (hmid : Function.Injective mid)
    (hlow : Function.Injective low) (hhigh : Function.Injective high)
    (sepML : Disjoint (mid '' Set.univ) (low '' Set.univ))
    (sepMH : Disjoint (mid '' Set.univ) (high '' Set.univ))
    (sepLH : Disjoint (low '' Set.univ) (high '' Set.univ))
    (stepL : ∀ x y,unitCycleStep x y → R (low x) (low y))
    (stepH : ∀ x y,unitCycleStep x y → R (high x) (high y))
    (kept : Set (ZMod p))
    (hKept : kept = ∅ ∨ kept = Set.univ ∨ ∃ a,kept = {x | x ≠ a})
    (joinL : ∀ x ∈ kept,R (mid x) (low x)) (joinH : ∀ x ∈ kept,R (mid x) (high x)) :
    HasCover R (mid '' kept ∪ low '' Set.univ ∪ high '' Set.univ) := by
  classical
  have fullL := cover_unit_cycle.image low hlow stepL
  have fullH := cover_unit_cycle.image high hhigh stepH
  have hMono (f : ZMod p → X) (U : Set (ZMod p)) : f '' U ⊆ f '' Set.univ :=
    Set.image_mono (Set.subset_univ _)
  rcases hKept with h | h | ⟨a,h⟩
  · subst kept
    simpa only [Set.image_empty,Set.empty_union] using fullL.union fullH sepLH
  · subst kept
    have hC := HasCover.of_swap_images R Set.univ mid high hmid hhigh.injOn sepMH
      joinH (fun x hx => symm (joinH x hx))
    have hDis : Disjoint (mid '' Set.univ ∪ high '' Set.univ) (low '' Set.univ) :=
      Set.disjoint_union_left.mpr ⟨sepML,sepLH.symm⟩
    rw [show mid '' Set.univ ∪ low '' Set.univ ∪ high '' Set.univ =
      (mid '' Set.univ ∪ high '' Set.univ) ∪ low '' Set.univ by ac_rfl]
    exact hC.union fullL hDis
  subst kept
  let b := a+1
  let : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr (by omega)
  have hba : b ≠ a := by
    intro he
    exact (one_ne_zero : (1 : ZMod p) ≠ 0) (add_left_cancel (he.trans (add_zero a).symm))
  let S : Set (ZMod p) := {x | x ≠ a ∧ x ≠ b}
  let B : Set (ZMod p) := {b}
  let L : Set (ZMod p) := {x | x ≠ b}
  let H : Set (ZMod p) := {a,b}
  have hSB : Disjoint S B := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hx.2 (Set.mem_singleton_iff.mp hy)
  have hSH : Disjoint S H := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases hy with he | he
    · exact hx.1 he
    · exact hx.2 he
  have hBL : Disjoint B L := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hy (Set.mem_singleton_iff.mp hx)
  have hSplitC : S ∪ B = {x | x ≠ a} := by
    ext x
    simp only [S,B,Set.mem_union,Set.mem_ofPred_eq,Set.mem_singleton_iff]
    constructor
    · rintro (h | rfl)
      · exact h.1
      · exact hba
    · intro hx
      by_cases he : x = b
      · exact Or.inr he
      · exact Or.inl ⟨hx,he⟩
  have hSplitL : B ∪ L = Set.univ := by
    ext x
    simp only [B,L,Set.mem_union,Set.mem_ofPred_eq,Set.mem_singleton_iff,Set.mem_univ]
    exact ⟨fun _ => trivial,fun _ => em _⟩
  have hSplitH : S ∪ H = Set.univ := by
    ext x
    simp only [S,H,Set.mem_union,Set.mem_ofPred_eq,Set.mem_insert_iff,
      Set.mem_singleton_iff,Set.mem_univ]
    tauto
  have hCS := HasCover.of_swap_images R S mid high hmid hhigh.injOn
    (sepMH.mono (hMono _ _) (hMono _ _))
    (fun x hx => joinH x hx.1) (fun x hx => symm (joinH x hx.1))
  have hCB := HasCover.of_swap_images R B mid low hmid hlow.injOn
    (sepML.mono (hMono _ _) (hMono _ _))
    (fun x hx => joinL x fun he => hba ((Set.mem_singleton_iff.mp hx).symm.trans he))
    (fun x hx => symm (joinL x fun he => hba ((Set.mem_singleton_iff.mp hx).symm.trans he)))
  have hL := (unit_cycle_single_hole pOdd b).image low hlow stepL
  have hAdjacent : unitCycleStep a b := Or.inl rfl
  have hReverse : unitCycleStep b a := Or.inr (by simp [b])
  have hH : HasCover R (high '' H) := by
    change HasCover R (high '' ({a,b} : Set (ZMod p)))
    rw [Set.image_insert_eq,Set.image_singleton]
    exact HasCover.swap (stepH _ _ hAdjacent) (stepH _ _ hReverse)
  have hOuter : HasCover R (low '' L ∪ high '' H) :=
    hL.union hH (sepLH.mono (hMono _ _) (hMono _ _))
  have hSep1 : Disjoint (mid '' S ∪ high '' S) (mid '' B ∪ low '' B) :=
    Set.disjoint_union_left.mpr ⟨
      Set.disjoint_union_right.mpr ⟨Set.disjoint_image_of_injective hmid hSB,
        sepML.mono (hMono _ _) (hMono _ _)⟩,
      Set.disjoint_union_right.mpr ⟨sepMH.symm.mono (hMono _ _) (hMono _ _),
        sepLH.symm.mono (hMono _ _) (hMono _ _)⟩⟩
  have hSep2 : Disjoint (mid '' S ∪ high '' S) (low '' L ∪ high '' H) :=
    Set.disjoint_union_left.mpr ⟨
      Set.disjoint_union_right.mpr ⟨sepML.mono (hMono _ _) (hMono _ _),
        sepMH.mono (hMono _ _) (hMono _ _)⟩,
      Set.disjoint_union_right.mpr ⟨sepLH.symm.mono (hMono _ _) (hMono _ _),
        Set.disjoint_image_of_injective hhigh hSH⟩⟩
  have hSep3 : Disjoint (mid '' B ∪ low '' B) (low '' L ∪ high '' H) :=
    Set.disjoint_union_left.mpr ⟨
      Set.disjoint_union_right.mpr ⟨sepML.mono (hMono _ _) (hMono _ _),
        sepMH.mono (hMono _ _) (hMono _ _)⟩,
      Set.disjoint_union_right.mpr ⟨Set.disjoint_image_of_injective hlow hBL,
        sepLH.mono (hMono _ _) (hMono _ _)⟩⟩
  have hSet :
      ((mid '' S ∪ high '' S) ∪ (mid '' B ∪ low '' B)) ∪ (low '' L ∪ high '' H) =
        mid '' {x | x ≠ a} ∪ low '' Set.univ ∪ high '' Set.univ := by
    calc
      _ = ((mid '' S ∪ mid '' B) ∪ (low '' B ∪ low '' L)) ∪ (high '' S ∪ high '' H) := by ac_rfl
      _ = _ := by simp only [← Set.image_union,hSplitC,hSplitL,hSplitH]
  rw [← hSet]
  exact (hCS.union hCB hSep1).union hOuter (Set.disjoint_union_left.mpr ⟨hSep2,hSep3⟩)

end NonorthogonalSums

#print axioms NonorthogonalSums.cover_leaf_rows
