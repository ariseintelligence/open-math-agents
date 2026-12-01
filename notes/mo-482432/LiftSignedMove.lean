import Mathlib

/-!
# Lifting an injective move through a quotient

All points in a fiber use the same chosen translation. Disjoint projected
images separate different fibers, and translation is injective inside each
fiber. The eligibility hypothesis for the nonorthogonal sums application
is inherited when the quotient kernel lies in the pairing radical.
-/

namespace NonorthogonalSums

theorem lift_signed_move {G H : Type*} [AddGroup G] [AddGroup H]
    (project : G →+ H) (S : Set G) (step : H → G)
    (hinj : Set.InjOn (fun y => y + project (step y)) (project '' S)) :
    Set.InjOn (fun x => x + step (project x)) S := by
  intro x hx y hy h
  have himage : project x + project (step (project x)) =
      project y + project (step (project y)) := by
    simpa only [map_add] using congrArg project h
  have hxy : project x = project y :=
    hinj ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ himage
  change x + step (project x) = y + step (project y) at h
  rw [hxy] at h
  exact add_right_cancel h

end NonorthogonalSums

#print axioms NonorthogonalSums.lift_signed_move
