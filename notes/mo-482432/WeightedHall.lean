import PureLeafRows

namespace NonorthogonalSums
namespace HasCover

/-- Positive, symmetric integer edge weights of a fixed row sum give a
permutation following the edges by Hall's theorem. -/
theorem of_symmetric_weights {X : Type*} [Fintype X] (R : X → X → Prop) (A : Set X)
    (w : X → X → ℕ) (d : ℕ) (hd : 0 < d)
    (symm : ∀ x y, w x y = w y x)
    (support : ∀ x y, w x y ≠ 0 → x ∈ A ∧ y ∈ A ∧ R x y)
    (total : ∀ x ∈ A, ∑ y : X, w x y = d) : HasCover R A := by
  classical
  let E (x y : X) : Prop := w x y ≠ 0
  have hCover : HasCover E A := by
    apply HasCover.of_hall
    · exact fun x _ y he => (support x y he).2.1
    · intro s hs
      let N := neighbors E s
      have hMem (y : X) (hy : y ∈ N) : y ∈ A := by
        have hex : ∃ x ∈ s, E x y := by simpa [N,neighbors] using hy
        obtain ⟨x,hx,he⟩ := hex
        exact (support x y he).2.1
      have hRow (x : X) (hx : x ∈ s) : ∑ y ∈ N, w x y = d := by
        rw [← total x (hs hx)]
        apply Finset.sum_subset (Finset.subset_univ N)
        intro y _ hny
        by_contra hn
        apply hny
        simpa [N,neighbors] using (show ∃ x ∈ s, E x y from ⟨x,hx,hn⟩)
      have hColumn (y : X) (hy : y ∈ N) : ∑ x ∈ s, w x y ≤ d := by
        calc
          _ ≤ ∑ x : X, w x y := Finset.sum_le_sum_of_subset (Finset.subset_univ s)
          _ = ∑ x : X, w y x := Finset.sum_congr rfl (fun x _ => symm x y)
          _ = d := total y (hMem y hy)
      have h : s.card * d ≤ N.card * d := by
        calc
          s.card * d = ∑ _ ∈ s, d := by simp
          _ = ∑ x ∈ s, ∑ y ∈ N, w x y := Finset.sum_congr rfl (fun x hx => (hRow x hx).symm)
          _ = ∑ y ∈ N, ∑ x ∈ s, w x y := Finset.sum_comm
          _ ≤ ∑ _ ∈ N, d := Finset.sum_le_sum hColumn
          _ = N.card * d := by simp
      exact Nat.le_of_mul_le_mul_right h hd
  obtain ⟨f,hm,hi,he⟩ := hCover
  exact ⟨f,hm,hi,fun x hx => (support x (f x) (he x hx)).2.2⟩

end HasCover
end NonorthogonalSums

#print axioms NonorthogonalSums.HasCover.of_symmetric_weights
