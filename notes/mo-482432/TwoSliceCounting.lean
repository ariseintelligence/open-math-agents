import Mathlib

/-!
# Combining two-slice local matchings

Each index occurs in one outgoing and one incoming edge of a permutation.
The neighborhood comparisons on the unions of the corresponding slices
therefore give a global neighborhood comparison by double counting. A fixed
index uses its own one-slice comparison twice.
-/

namespace NonorthogonalSums

/-- A neighborhood bound on the union of each pair of slices indexed by
a permutation implies the global bound. -/
theorem card_le_of_two_slice_bounds {V Y : Type*} [DecidableEq V]
    [Fintype Y] [DecidableEq Y] (slice : V → Y) (f : Equiv.Perm Y)
    (P N : Finset V)
    (localBound : ∀ y,
      (P.filter (fun v => slice v = y ∨ slice v = f y)).card ≤
        (N.filter (fun v => slice v = y ∨ slice v = f y)).card) :
    P.card ≤ N.card := by
  let count (A : Finset V) (i : Y) := (A.filter (fun v => slice v = i)).card
  have separate (A : Finset V) {i j : Y} (hne : i ≠ j) :
      (A.filter (fun v => slice v = i ∨ slice v = j)).card = count A i + count A j := by
    have hD : Disjoint (A.filter (fun v => slice v = i))
        (A.filter (fun v => slice v = j)) := by
      refine Finset.disjoint_left.mpr ?_
      intro v hi hj
      exact hne ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)
    rw [← Finset.card_union_of_disjoint hD]
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_union, and_or_left]
  have steps (i : Y) : count P i + count P (f i) ≤ count N i + count N (f i) := by
    have hi := localBound i
    by_cases h : i = f i
    · rw [← h] at hi ⊢
      simp only [or_self] at hi
      change count P i ≤ count N i at hi
      omega
    · rwa [separate P h, separate N h] at hi
  have partition (A : Finset V) : (∑ i, count A i) = A.card := by
    exact (Finset.card_eq_sum_card_fiberwise (f := slice)
      (t := Finset.univ) fun v _ => Finset.mem_univ (slice v)).symm
  have double (A : Finset V) : (∑ i, (count A i + count A (f i))) = A.card + A.card := by
    rw [Finset.sum_add_distrib, Equiv.sum_comp f (count A), partition]
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset Y)) fun i _ => steps i
  rw [double P, double N] at h
  omega

/-- An injective permitted map on each local block is sufficient. This
form lets a two-plane permutation be restricted to the proposed input set. -/
theorem card_le_of_two_slice_maps {V Y : Type*} [DecidableEq V]
    [Fintype Y] [DecidableEq Y] (slice : V → Y) (f : Equiv.Perm Y)
    (P N : Finset V) (g : Y → V → V)
    (inj : ∀ y, Set.InjOn (g y) {v | slice v = y ∨ slice v = f y})
    (maps : ∀ y v, v ∈ P → slice v = y ∨ slice v = f y →
      g y v ∈ N ∧ (slice (g y v) = y ∨ slice (g y v) = f y)) :
    P.card ≤ N.card := by
  refine card_le_of_two_slice_bounds slice f P N fun y =>
    Finset.card_le_card_of_injOn (g y) ?_ ?_
  · intro v hv
    obtain ⟨hvP, hvSlice⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr (maps y v hvP hvSlice)
  · intro v hv w hw he
    exact inj y (Finset.mem_filter.mp hv).2 (Finset.mem_filter.mp hw).2 he

end NonorthogonalSums

#print axioms NonorthogonalSums.card_le_of_two_slice_maps
