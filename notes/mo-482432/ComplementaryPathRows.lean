import ComplementaryPathGrid

namespace NonorthogonalSums

variable {p r : ℕ}

theorem cover_diagonal_flip {A : Set (ZMod r × ZMod p)} (h : HasCover diagonalStep A) :
    HasCover (@diagonalStep p r) {x | (x.2,x.1) ∈ A} := by
  let e := Equiv.prodComm (ZMod r) (ZMod p)
  have he : e '' A = {x : ZMod p × ZMod r | (x.2,x.1) ∈ A} := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy
    · intro hx
      exact ⟨(x.2,x.1),hx,rfl⟩
  rw [← he]
  apply h.image e e.injective
  rintro x y (rfl | rfl)
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- For a fixed right-coordinate slice, a translated nonzero residual
reserves a whole first-prime level. The original center instead reserves
one of the two CRT sets of signed slots. -/
theorem cover_path_slot_slice [NeZero p] [NeZero r] [NeZero (r*p)] [Nontrivial (ZMod r)]
    (cop : r.Coprime p) (hr : 2 < r) (hp : 0 < p)
    (hro : r % 2 = 1) (hpo : p % 2 = 1) (hCast : (p : ZMod r) ≠ 0)
    (isCenter eligible : Prop) (tag : ZMod r) (target : ZMod p) :
    HasCover (@diagonalStep p r)
      {x | ¬ (eligible ∧
        ((isCenter ∧ x.1 = 0 ∧ x.2 ≠ 0 ∧ tag = slotSide p x.2) ∨
          (¬ isCenter ∧ x.1 = target ∧ tag = 1)))} := by
  classical
  by_cases he : eligible
  · by_cases hc : isCenter
    · simpa only [he,hc,true_and,not_true_eq_false,false_and,or_false,Set.mem_ofPred_eq] using
        cover_diagonal_flip (crt_row_cover cop hr hp hro hpo hCast tag (0 : ZMod p))
    · by_cases ht : tag = 1
      · simpa [he,hc,ht] using (diagonal_cover_except_first (b := r) hpo target)
      · simpa [he,hc,ht] using (@diagonal_full_cover p r)
  · simpa [he] using (@diagonal_full_cover p r)

theorem cover_path_right_row {c : Grid p → Grid p} (t : CrossedSide p r)
    (v : CrossedSide p r) (keep : CrossedSide p r → Prop)
    (hf : ∀ x y,signedShift v x y → pathStep c (t,x) (t,y))
    (hCov : HasCover (signedShift v) {x | keep x}) :
    HasCover (pathStep c) {x | x.1 = t ∧ keep x.2} := by
  have hEq : (fun x : CrossedSide p r => (t,x)) '' {x | keep x} =
      {x | x.1 = t ∧ keep x.2} := by
    ext x
    constructor
    · rintro ⟨s,hs,rfl⟩
      exact ⟨rfl,hs⟩
    · rintro ⟨ht,hs⟩
      exact ⟨x.2,hs,Prod.ext ht.symm rfl⟩
  rw [← hEq]
  exact hCov.image _ (fun _ _ h => congrArg (fun x : CrossedGrid p r => x.2) h) hf

theorem outer_path_move_first {c : Grid p → Grid p} {t : CrossedSide p r}
    (h : (pathR t).2 ≠ 0) (x y : CrossedSide p r) (he : signedShift crossAxis₁ x y) :
    pathStep c (t,x) (t,y) := by
  refine Or.inr (Or.inr (Or.inl ⟨Or.inr h,?_⟩))
  rcases he with rfl | rfl
  · exact Or.inl (Prod.ext (add_zero t).symm rfl)
  · exact Or.inr (Prod.ext (sub_zero t).symm rfl)

theorem outer_path_move_second {c : Grid p → Grid p} {t : CrossedSide p r}
    (h : (pathR t).1 ≠ 0) (x y : CrossedSide p r) (he : signedShift crossAxis₂ x y) :
    pathStep c (t,x) (t,y) := by
  refine Or.inr (Or.inr (Or.inr ⟨Or.inr h,?_⟩))
  rcases he with rfl | rfl
  · exact Or.inl (Prod.ext (add_zero t).symm rfl)
  · exact Or.inr (Prod.ext (sub_zero t).symm rfl)

theorem cover_path_shift_first (keep : CrossedPair p r → CrossedPair p r → Prop)
    (h : ∀ y,HasCover (@diagonalStep p r) {x | keep x y}) :
    HasCover (signedShift (crossAxis₁ : CrossedSide p r)) {s | keep s.1 s.2} := by
  let A (y : CrossedPair p r) := (fun x => (x,y)) '' {x | keep x y}
  have hSet : (⋃ y, A y) = {s : CrossedSide p r | keep s.1 s.2} := by
    ext s
    constructor
    · intro hs
      obtain ⟨y,x,hx,rfl⟩ := Set.mem_iUnion.mp hs
      exact hx
    · intro hs
      exact Set.mem_iUnion.mpr ⟨s.2,s.1,hs,rfl⟩
  rw [← hSet]
  apply HasCover.iUnion_of_disjoint (S := A)
  · intro y
    apply (h y).image (fun x => (x,y))
    · intro x x' he
      exact congrArg (fun s : CrossedSide p r => s.1) he
    · intro x x' he
      rcases he with rfl | rfl
      · exact Or.inl (Prod.ext rfl (add_zero y).symm)
      · exact Or.inr (Prod.ext rfl (sub_zero y).symm)
  · intro i j hn
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,_,rfl⟩ ⟨y,_,he⟩
    exact hn (congrArg (fun z : CrossedSide p r => z.2) he).symm

theorem cover_path_shift_second (keep : CrossedPair p r → CrossedPair p r → Prop)
    (h : ∀ x,HasCover (@diagonalStep p r) {y | keep x y}) :
    HasCover (signedShift (crossAxis₂ : CrossedSide p r)) {s | keep s.1 s.2} := by
  let e := Equiv.prodComm (CrossedPair p r) (CrossedPair p r)
  have hEq : e '' {s : CrossedSide p r | keep s.2 s.1} = {s | keep s.1 s.2} := by
    ext s
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ht
    · intro hs
      exact ⟨(s.2,s.1),hs,rfl⟩
  rw [← hEq]
  apply (cover_path_shift_first (fun x y => keep y x) h).image e e.injective
  rintro x y (rfl | rfl)
  · exact Or.inl rfl
  · exact Or.inr rfl

end NonorthogonalSums

#print axioms NonorthogonalSums.cover_path_slot_slice
#print axioms NonorthogonalSums.cover_path_shift_second
