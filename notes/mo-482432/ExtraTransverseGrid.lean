import PureLeafGrid

namespace NonorthogonalSums

set_option maxHeartbeats 1800000 in
/-- A second transverse direction can absorb the missing middle-row
points. Its translated partners occupy at most one position per row,
and the original grid cover can avoid them when their transverse
coordinate is outside the two neighboring rows. -/
theorem cover_grid_with_extra_transverse_direction {p : ℕ} [NeZero p]
    (pOdd : p % 2 = 1) (pLarge : 2 < p)
    {H C : Type*} [AddCommGroup H] [AddCommGroup C]
    (B : Pairing (Grid p × H) C) (alt : ∀ x,B x x = 0)
    (D : Pairing H C) (k : H) (T : Set (Grid p × H))
    (negT : ∀ q ∈ T,-q ∈ T)
    (lane : ∀ q ∈ T,q.1.2 = 0)
    (tailTest : ∀ x h q,q ∈ T → B ((x,0),h) q = D h q.2)
    (zeroU : ∀ x h,B ((x,0),h) ((1,0),0) = 0)
    (testU : ∀ x y h,y ≠ 0 → B ((x,y),h) ((1,0),0) ≠ 0)
    (testV : ∀ h,(∀ x,B ((x,0),h) ((0,1),k) ≠ 0) ∨
      ∃ a,∀ x,B ((x,0),h) ((0,1),k) = 0 ↔ x = a)
    (tailCover : HasCover (directionStep D (Prod.snd '' T)) (active D (Prod.snd '' T)))
    (w : Grid p × H) (hwo : w.1.2 ≠ 0) (hwl : w.1.2 ≠ -1) (hwh : w.1.2 ≠ 1) :
    HasCover (directionStep B (adjoinSigned w (adjoinSigned ((1,0),0) (adjoinSigned ((0,1),k) T))))
      (active B (adjoinSigned w (adjoinSigned ((1,0),0) (adjoinSigned ((0,1),k) T)))) := by
  classical
  let U : Grid p × H := ((1,0),0)
  let V : Grid p × H := ((0,1),k)
  let Q := adjoinSigned U (adjoinSigned V T)
  let Q' := adjoinSigned w Q
  let R := directionStep B Q'
  let A : Set (Grid p × H) := {x | x ∉ active B Q ∧ B x w ≠ 0}
  let shift (x : Grid p × H) := x + w
  let holes := shift '' A
  have uQ : U ∈ Q := Or.inr (Or.inl rfl)
  have vQ : V ∈ Q := Or.inl (Or.inr (Or.inl rfl))
  have wQ : w ∈ Q' := Or.inr (Or.inl rfl)
  have negQ' : ∀ q ∈ Q',-q ∈ Q' := adjoinSigned_neg _ _
    (adjoinSigned_neg _ _ (adjoinSigned_neg _ _ negT))
  have atZero (x : Grid p × H) (hx : x ∈ A) : x.1.2 = 0 := by
    by_contra h
    exact hx.1 ⟨U,uQ,testU _ _ _ h⟩
  have atRoot (x : Grid p × H) (hx : x ∈ A) : B x V = 0 := by
    by_contra h
    exact hx.1 ⟨V,vQ,h⟩
  have sameRoot (x : Grid p × H) (hx : x ∈ A) (y : Grid p × H) (hy : y ∈ A)
      (hxy : x.2 = y.2) : x = y := by
    have hx0 : x = ((x.1.1,0),x.2) := Prod.ext (Prod.ext rfl (atZero _ hx)) rfl
    have hy0 : y = ((y.1.1,0),x.2) := Prod.ext (Prod.ext rfl (atZero _ hy)) hxy.symm
    have hxV : B ((x.1.1,0),x.2) V = 0 := by rw [← hx0]; exact atRoot _ hx
    have hyV : B ((y.1.1,0),x.2) V = 0 := by rw [← hy0]; exact atRoot _ hy
    rcases testV x.2 with h | ⟨a,ha⟩
    · exact (h x.1.1 hxV).elim
    · have hf : x.1.1 = y.1.1 := ((ha x.1.1).mp hxV).trans ((ha y.1.1).mp hyV).symm
      exact Prod.ext (Prod.ext hf ((atZero _ hx).trans (atZero _ hy).symm)) hxy
  have holeRows (x : Grid p × H) (hx : x ∈ holes) :
      x.1.2 ≠ 0 ∧ x.1.2 ≠ -1 ∧ x.1.2 ≠ 1 := by
    obtain ⟨y,hy,rfl⟩ := hx
    simpa only [shift,Prod.fst_add,Prod.snd_add,atZero y hy,zero_add] using ⟨hwo,hwl,hwh⟩
  have oneHole (x : Grid p × H) (hx : x ∈ holes) (y : Grid p × H) (hy : y ∈ holes)
      (_ : x.1.2 = y.1.2) (he : x.2 = y.2) : x = y := by
    obtain ⟨a,ha,rfl⟩ := hx
    obtain ⟨b,hb,rfl⟩ := hy
    exact congrArg shift (sameRoot _ ha _ hb (add_right_cancel he))
  have old := cover_pure_leaf_grid_avoiding pOdd pLarge B alt D k T negT lane tailTest zeroU
    testU testV tailCover holes holeRows oneHole
  have old' : HasCover R (active B Q \ holes) := old.mono_rel (by
    rintro x y ⟨q,hq,hn,he⟩
    exact ⟨q,Or.inl hq,hn,he⟩)
  have hSep : Disjoint A holes :=
    Set.disjoint_left.mpr (fun x hx hy => (holeRows x hy).1 (atZero x hx))
  have new : HasCover R (A ∪ holes) := by
    have hJoin (x : Grid p × H) (hx : x ∈ A) : R x (shift x) :=
      ⟨w,wQ,hx.2,rfl⟩
    have hs : Disjoint (id '' A) (shift '' A) := by simpa only [Set.image_id] using hSep
    simpa only [Set.image_id] using HasCover.of_swap_images R A id shift Function.injective_id
      (fun x _ y _ he => add_right_cancel he) hs hJoin
      (fun x hx => directionStep_symm alt negQ' (hJoin x hx))
  have activeHoles (x : Grid p × H) (hx : x ∈ holes) : x ∈ active B Q :=
    ⟨U,uQ,testU _ _ _ (holeRows x hx).1⟩
  have hAll : active B Q' = (active B Q \ holes) ∪ (A ∪ holes) := by
    ext x
    constructor
    · intro hx
      by_cases h : x ∈ active B Q
      · by_cases hh : x ∈ holes
        · exact Or.inr (Or.inr hh)
        · exact Or.inl ⟨h,hh⟩
      obtain ⟨q,hq,hn⟩ := hx
      rcases hq with hq | he | he
      · exact (h ⟨q,hq,hn⟩).elim
      · exact Or.inr (Or.inl ⟨h,by rwa [he] at hn⟩)
      · exact Or.inr (Or.inl ⟨h,by rwa [he,map_neg,neg_ne_zero] at hn⟩)
    · rintro (⟨⟨q,hq,hn⟩,_⟩ | hx | hx)
      · exact ⟨q,Or.inl hq,hn⟩
      · exact ⟨w,wQ,hx.2⟩
      · obtain ⟨q,hq,hn⟩ := activeHoles x hx
        exact ⟨q,Or.inl hq,hn⟩
  have hDis : Disjoint (active B Q \ holes) (A ∪ holes) := by
    apply Set.disjoint_left.mpr
    rintro _ hx (h | h)
    · exact h.1 hx.1
    · exact hx.2 h
  change HasCover R (active B Q')
  rw [hAll]
  exact old'.union new hDis

end NonorthogonalSums

#print axioms NonorthogonalSums.cover_grid_with_extra_transverse_direction
