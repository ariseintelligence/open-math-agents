import PureLeafGrid

namespace NonorthogonalSums

set_option maxHeartbeats 1800000 in
/-- A translated middle point can be matched directly to its upper-row
partner when that partner's middle row is fully detected by the old
transverse direction. -/
theorem cover_ternary_grid_with_moving_neighbor {H C : Type*}
    [AddCommGroup H] [AddCommGroup C]
    (B : Pairing (Grid 3 × H) C) (alt : ∀ x, B x x = 0)
    (D : Pairing H C) (k l : H) (b : ZMod 3)
    (T : Set (Grid 3 × H)) (negT : ∀ q ∈ T, -q ∈ T)
    (lane : ∀ q ∈ T, q.1.2 = 0)
    (tailTest : ∀ x h q, q ∈ T → B ((x,0),h) q = D h q.2)
    (zeroU : ∀ x h, B ((x,0),h) ((1,0),0) = 0)
    (testU : ∀ x y h, y ≠ 0 → B ((x,y),h) ((1,0),0) ≠ 0)
    (testV : ∀ h, (∀ x, B ((x,0),h) ((0,1),k) ≠ 0) ∨
      (∀ x, B ((x,0),h) ((0,1),k) = 0 ↔ x = 0))
    (shiftFull : ∀ h, B ((0,0),h) ((0,1),k) = 0 →
      ∀ x, B ((x,0),h+l-k) ((0,1),k) ≠ 0)
    (tailCover : HasCover (directionStep D (Prod.snd '' T)) (active D (Prod.snd '' T))) :
    HasCover (directionStep B (adjoinSigned ((b,1),l) (adjoinSigned ((1,0),0) (adjoinSigned ((0,1),k) T))))
      (active B (adjoinSigned ((b,1),l) (adjoinSigned ((1,0),0) (adjoinSigned ((0,1),k) T)))) := by
  classical
  let U : Grid 3 × H := ((1,0),0)
  let V : Grid 3 × H := ((0,1),k)
  let W : Grid 3 × H := ((b,1),l)
  let Q := adjoinSigned U (adjoinSigned V T)
  let Q' := adjoinSigned W Q
  let R := directionStep B Q'
  let A : Set (Grid 3 × H) := {x | x ∉ active B Q ∧ B x W ≠ 0}
  let shift (x : Grid 3 × H) := x+W
  let holes := shift '' A
  have uQ : U ∈ Q := Or.inr (Or.inl rfl)
  have vQ : V ∈ Q := Or.inl (Or.inr (Or.inl rfl))
  have wQ : W ∈ Q' := Or.inr (Or.inl rfl)
  have negQ' : ∀ q ∈ Q', -q ∈ Q' :=
    adjoinSigned_neg _ _ (adjoinSigned_neg _ _ (adjoinSigned_neg _ _ negT))
  have atZero (x : Grid 3 × H) (hx : x ∈ A) : x.1.2 = 0 := by
    by_contra h
    exact hx.1 ⟨U,uQ,testU _ _ _ h⟩
  have rootTest (x : Grid 3 × H) (hx : x ∈ A) : B x V = 0 := by
    by_contra h
    exact hx.1 ⟨V,vQ,h⟩
  have source (x : Grid 3 × H) (hx : x ∈ A) : ((0,0),x.2) = x := by
    have he : ((x.1.1,0),x.2) = x := Prod.ext (Prod.ext rfl (atZero _ hx).symm) rfl
    have hz : B ((x.1.1,0),x.2) V = 0 := he.symm ▸ rootTest x hx
    obtain hh | hh := testV x.2
    · exact (hh _ hz).elim
    · have hc := (hh _).mp hz
      rwa [hc] at he
  have hRows (x : Grid 3 × H) (hx : x ∈ holes) : x.1.2 ≠ 0 ∧ x.1.2 ≠ -1 := by
    obtain ⟨y,hy,rfl⟩ := hx
    have he : (shift y).1.2 = 1 := by simp [shift,W,atZero _ hy]
    rw [he]
    decide
  have hUnique (x : Grid 3 × H) (hx : x ∈ holes) (y : Grid 3 × H) (hy : y ∈ holes)
      (_ : x.1.2 = y.1.2) (hs : x.2 = y.2) : x = y := by
    obtain ⟨a,ha,rfl⟩ := hx
    obtain ⟨s,hs',rfl⟩ := hy
    have hh : a.2 = s.2 := add_right_cancel hs
    exact congrArg shift ((source _ ha).symm.trans ((congrArg (fun z : H => ((0,0),z)) hh).trans
      (source _ hs')))
  have compatible (h : H) (a : ZMod 3) (ha : ((a,1),h+k) ∈ holes) :
      (∀ x, B ((x,0),h) V ≠ 0) ∨ (∀ x, B ((x,0),h) V = 0 ↔ x = a) := by
    obtain ⟨x,hx,he⟩ := ha
    have hSpectator : x.2+l = h+k := congrArg Prod.snd he
    have hh : x.2+l-k = h := by rw [hSpectator,add_sub_cancel_right]
    have ht : B ((0,0),x.2) V = 0 := (source _ hx).symm ▸ rootTest x hx
    exact Or.inl (by simpa only [hh] using shiftFull x.2 ht)
  have testV' (h : H) : (∀ x, B ((x,0),h) V ≠ 0) ∨ ∃ a, ∀ x, B ((x,0),h) V = 0 ↔ x = a :=
    (testV h).imp_right (fun hp => ⟨0,hp⟩)
  have old := cover_pure_leaf_grid_with_upper_holes (by decide) (by decide) B alt D k T negT lane
    tailTest zeroU testU testV' tailCover holes hRows compatible hUnique
  have old' : HasCover R (active B Q \ holes) := old.mono_rel (by
    rintro x y ⟨q,hq,hn,he⟩
    exact ⟨q,Or.inl hq,hn,he⟩)
  have hSep : Disjoint A holes :=
    Set.disjoint_left.mpr (fun x hx hy => (hRows x hy).1 (atZero x hx))
  have new : HasCover R (A ∪ holes) := by
    have hJoin (x : Grid 3 × H) (hx : x ∈ A) : R x (shift x) := ⟨W,wQ,hx.2,rfl⟩
    have hs : Disjoint (id '' A) (shift '' A) := by simpa only [Set.image_id] using hSep
    simpa only [Set.image_id] using HasCover.of_swap_images R A id shift Function.injective_id
      (fun _ _ _ _ he => add_right_cancel he) hs hJoin
      (fun x hx => directionStep_symm alt negQ' (hJoin x hx))
  have activeHoles (x : Grid 3 × H) (hx : x ∈ holes) : x ∈ active B Q :=
    ⟨U,uQ,testU _ _ _ (hRows x hx).1⟩
  have hAll : active B Q' = (active B Q \ holes) ∪ (A ∪ holes) := by
    ext x
    constructor
    · intro hx
      by_cases h : x ∈ active B Q
      · by_cases hh : x ∈ holes
        · exact Or.inr (Or.inr hh)
        · exact Or.inl ⟨h,hh⟩
      obtain ⟨q,hq,hn⟩ := hx
      rcases hq with hq | rfl | rfl
      · exact (h ⟨q,hq,hn⟩).elim
      · exact Or.inr (Or.inl ⟨h,hn⟩)
      · exact Or.inr (Or.inl ⟨h,by simpa only [map_neg,neg_ne_zero] using hn⟩)
    · rintro (⟨⟨q,hq,hn⟩,_⟩ | hx | hx)
      · exact ⟨q,Or.inl hq,hn⟩
      · exact ⟨W,wQ,hx.2⟩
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

#print axioms NonorthogonalSums.cover_ternary_grid_with_moving_neighbor
