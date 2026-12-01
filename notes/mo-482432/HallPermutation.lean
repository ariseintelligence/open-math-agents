import Mathlib.Combinatorics.Hall.Basic

namespace NonorthogonalSums

/-- The inductive hypothesis gives a permitted permutation of the active
points, by applying Hall's theorem on that finite subtype. -/
theorem exists_permitted_permutation {V : Type*} [Fintype V]
    (permitted : V → V → Prop) [DecidableRel permitted]
    (hall : ∀ P : Finset V,
      P.card ≤ (Finset.univ.filter (fun y => ∃ x ∈ P, permitted x y)).card) :
    ∃ f : Equiv.Perm V, ∀ x, permitted x (f x) := by
  obtain ⟨g, hg, hPermitted⟩ :=
    (Fintype.all_card_le_filter_rel_iff_exists_injective permitted).mp hall
  let f := Equiv.ofBijective g ⟨hg, Finite.injective_iff_surjective.mp hg⟩
  exact ⟨f, hPermitted⟩

end NonorthogonalSums

#print axioms NonorthogonalSums.exists_permitted_permutation
