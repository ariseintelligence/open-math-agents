import PureLeafGrid

namespace NonorthogonalSums

/-- Add both signs of each direction in the extra family. -/
def adjoinSignedFamily {X : Type*} [AddCommGroup X] (W Q : Set X) : Set X :=
  Q ∪ (W ∪ Neg.neg '' W)

theorem mem_adjoinSignedFamily {H : Type*} [AddCommGroup H] {z : H} {W T : Set H} :
    z ∈ adjoinSignedFamily W T ↔ z ∈ T ∨ z ∈ W ∨ -z ∈ W := by
  change (z ∈ T ∨ z ∈ W ∨ ∃ a, a ∈ W ∧ -a = z) ↔ _
  constructor
  · rintro (hz | hz | ⟨a, ha, rfl⟩)
    · exact Or.inl hz
    · exact Or.inr (Or.inl hz)
    · exact Or.inr (Or.inr (by simpa only [neg_neg] using ha))
  · rintro (hz | hz | hz)
    · exact Or.inl hz
    · exact Or.inr (Or.inl hz)
    · exact Or.inr (Or.inr ⟨-z, hz, neg_neg z⟩)

theorem adjoinSignedFamily_singleton {X : Type*} [AddCommGroup X] (w : X) (Q : Set X) :
    adjoinSignedFamily {w} Q = adjoinSigned w Q := by
  ext x
  simp [adjoinSignedFamily,adjoinSigned,Set.mem_ofPred_eq,Set.image_singleton]
  tauto
set_option maxHeartbeats 1800000 in
/-- Transverse directions absorb new middle points using distinct levels.
Partners in the adjacent rows may omit the same inactive middle column. -/
theorem cover_grid_with_transverse_family_both_sides {p : ℕ} [NeZero p]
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
    (W : Set (Grid p × H))
    (outer : ∀ w ∈ W,w.1.2 ≠ 0)
    (upperCompatible : ∀ w ∈ W, w.1.2 = 1 → ∀ x h, B ((x,0),h) ((0,1),k) = 0 →
      (∀ z, B ((z,0),h+w.2-k) ((0,1),k) ≠ 0) ∨
      (∀ z, B ((z,0),h+w.2-k) ((0,1),k) = 0 ↔ z = x+w.1.1))
    (lowerCompatible : ∀ w ∈ W, w.1.2 = -1 → ∀ x h, B ((x,0),h) ((0,1),k) = 0 →
      (∀ z, B ((z,0),h+w.2+k) ((0,1),k) ≠ 0) ∨
      (∀ z, B ((z,0),h+w.2+k) ((0,1),k) = 0 ↔ z = x+w.1.1))
    (coincident : ∀ a ∈ W, ∀ b ∈ W, a.1.2 = 1 → b.1.2 = -1 →
      ∀ x g y h, B ((x,0),g) ((0,1),k) = 0 → B ((y,0),h) ((0,1),k) = 0 →
      g+a.2-k = h+b.2+k →
      x+a.1.1 = y+b.1.1 ∧ (∀ z, B ((z,0),g+a.2-k) ((0,1),k) = 0 ↔ z = x+a.1.1))
    (distinct : Set.InjOn (fun w : Grid p × H => w.1.2) W) :
    HasCover (directionStep B (adjoinSignedFamily W (adjoinSigned ((1,0),0) (adjoinSigned ((0,1),k) T))))
      (active B (adjoinSignedFamily W (adjoinSigned ((1,0),0) (adjoinSigned ((0,1),k) T)))) := by
  classical
  let U : Grid p × H := ((1,0),0)
  let V : Grid p × H := ((0,1),k)
  let Q := adjoinSigned U (adjoinSigned V T)
  let Q' := adjoinSignedFamily W Q
  let R := directionStep B Q'
  let A : Set (Grid p × H) := {x | x ∉ active B Q ∧ ∃ w ∈ W,B x w ≠ 0}
  let move (x : Grid p × H) : Grid p × H :=
    if h : x ∈ A then Classical.choose h.2 else 0
  have hMove (x : Grid p × H) (hx : x ∈ A) : move x ∈ W ∧ B x (move x) ≠ 0 := by
    simpa only [move,dif_pos hx] using Classical.choose_spec hx.2
  let shift (x : Grid p × H) := x + move x
  let holes := shift '' A
  have uQ : U ∈ Q := Or.inr (Or.inl rfl)
  have vQ : V ∈ Q := Or.inl (Or.inr (Or.inl rfl))
  have negQ : ∀ q ∈ Q,-q ∈ Q := adjoinSigned_neg _ _ (adjoinSigned_neg _ _ negT)
  have negQ' : ∀ q ∈ Q',-q ∈ Q' := by
    rintro q (hq | hq | ⟨w,hw,rfl⟩)
    · exact Or.inl (negQ _ hq)
    · exact Or.inr (Or.inr ⟨q,hq,rfl⟩)
    · exact Or.inr (Or.inl (by simpa only [neg_neg] using hw))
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
  have shiftY (x : Grid p × H) (hx : x ∈ A) : (shift x).1.2 = (move x).1.2 := by
    simp only [shift,Prod.fst_add,Prod.snd_add,atZero x hx,zero_add]
  have holeRows (x : Grid p × H) (hx : x ∈ holes) :
      x.1.2 ≠ 0 := by
    obtain ⟨y,hy,rfl⟩ := hx
    rw [shiftY y hy]
    exact outer _ (hMove y hy).1
  have source_eq (x : Grid p × H) (hx : x ∈ A) (y : Grid p × H) (hy : y ∈ A)
      (hyCoord : (shift x).1.2 = (shift y).1.2) (hs : (shift x).2 = (shift y).2) : x = y := by
    have hSame := distinct (hMove x hx).1 (hMove y hy).1
      ((shiftY x hx).symm.trans (hyCoord.trans (shiftY y hy)))
    change x.2+(move x).2 = y.2+(move y).2 at hs
    rw [hSame] at hs
    exact sameRoot x hx y hy (add_right_cancel hs)
  have oneHole (x : Grid p × H) (hx : x ∈ holes) (y : Grid p × H) (hy : y ∈ holes)
      (hyCoord : x.1.2 = y.1.2) (he : x.2 = y.2) : x = y := by
    obtain ⟨a,ha,rfl⟩ := hx
    obtain ⟨b,hb,rfl⟩ := hy
    exact congrArg shift (source_eq a ha b hb hyCoord he)
  have source (e a : ZMod p) (g : H) (hz : ((a,e),g) ∈ holes) :
      ∃ w ∈ W, w.1.2 = e ∧ ∃ x h, B ((x,0),h) V = 0 ∧ h+w.2 = g ∧ x+w.1.1 = a := by
    obtain ⟨s,hs,he⟩ := hz
    have hy : (move s).1.2 = e := (shiftY _ hs).symm.trans
      (congrArg (fun x : Grid p × H => x.1.2) he)
    have hs0 : s = ((s.1.1,0),s.2) := Prod.ext (Prod.ext rfl (atZero _ hs)) rfl
    exact ⟨move s,(hMove _ hs).1,hy,s.1.1,s.2,hs0 ▸ atRoot _ hs,
      congrArg Prod.snd he,congrArg (fun x : Grid p × H => x.1.1) he⟩
  have upperFits (h : H) (a : ZMod p) (ha : ((a,1),h+k) ∈ holes) :
      (∀ x, B ((x,0),h) V ≠ 0) ∨ (∀ x, B ((x,0),h) V = 0 ↔ x = a) := by
    obtain ⟨w,hw,hy,x,g,hRoot,hSpec,hCol⟩ := source 1 a (h+k) ha
    have he : g+w.2-k = h := by rw [hSpec, add_sub_cancel_right]
    simpa only [he,hCol] using upperCompatible w hw hy x g hRoot
  have lowerFits (h : H) (a : ZMod p) (ha : ((a,-1),h-k) ∈ holes) :
      (∀ x, B ((x,0),h) V ≠ 0) ∨ (∀ x, B ((x,0),h) V = 0 ↔ x = a) := by
    obtain ⟨w,hw,hy,x,g,hRoot,hSpec,hCol⟩ := source (-1) a (h-k) ha
    have he : g+w.2+k = h := by rw [hSpec, sub_add_cancel]
    simpa only [he,hCol] using lowerCompatible w hw hy x g hRoot
  have sameHole (h : H) (a b : ZMod p)
      (ha : ((a,1),h+k) ∈ holes) (hb : ((b,-1),h-k) ∈ holes) :
      b = a ∧ (∀ x, B ((x,0),h) V = 0 ↔ x = a) := by
    obtain ⟨A,hA,hAy,x,g,hx,hAeq,hColA⟩ := source 1 a (h+k) ha
    obtain ⟨B',hB,hBy,y,t,hy,hBeq,hColB⟩ := source (-1) b (h-k) hb
    have upperAnchor : g+A.2-k = h := by rw [hAeq, add_sub_cancel_right]
    have lowerAnchor : t+B'.2+k = h := by rw [hBeq, sub_add_cancel]
    obtain ⟨same, root⟩ := coincident A hA B' hB hAy hBy x g y t hx hy (upperAnchor.trans lowerAnchor.symm)
    exact ⟨hColB.symm.trans (same.symm.trans hColA), by simpa only [upperAnchor,hColA] using root⟩
  have old := cover_pure_leaf_grid_with_compatible_side_holes pOdd pLarge B alt D k T negT lane tailTest
    zeroU testU testV tailCover holes holeRows upperFits lowerFits sameHole oneHole
  have old' : HasCover R (active B Q \ holes) := old.mono_rel (by
    rintro x y ⟨q,hq,hn,he⟩
    exact ⟨q,Or.inl hq,hn,he⟩)
  have hSep : Disjoint A holes :=
    Set.disjoint_left.mpr (fun x hx hy => holeRows x hy (atZero x hx))
  have new : HasCover R (A ∪ holes) := by
    have hJoin (x : Grid p × H) (hx : x ∈ A) : R x (shift x) :=
      ⟨move x,Or.inr (Or.inl (hMove x hx).1),(hMove x hx).2,rfl⟩
    have hs : Disjoint (id '' A) (shift '' A) := by simpa only [Set.image_id] using hSep
    simpa only [Set.image_id] using HasCover.of_swap_images R A id shift Function.injective_id
      (fun x hx y hy he => source_eq x hx y hy
        (congrArg (fun v : Grid p × H => v.1.2) he) (congrArg Prod.snd he)) hs hJoin
      (fun x hx => directionStep_symm alt negQ' (hJoin x hx))
  have activeHoles (x : Grid p × H) (hx : x ∈ holes) : x ∈ active B Q :=
    ⟨U,uQ,testU _ _ _ (holeRows x hx)⟩
  have hAll : active B Q' = (active B Q \ holes) ∪ (A ∪ holes) := by
    ext x
    constructor
    · intro hx
      by_cases h : x ∈ active B Q
      · by_cases hh : x ∈ holes
        · exact Or.inr (Or.inr hh)
        · exact Or.inl ⟨h,hh⟩
      obtain ⟨q,hq,hn⟩ := hx
      rcases hq with hq | hq | ⟨w,hw,rfl⟩
      · exact (h ⟨q,hq,hn⟩).elim
      · exact Or.inr (Or.inl ⟨h,q,hq,hn⟩)
      · exact Or.inr (Or.inl ⟨h,w,hw,by simpa only [map_neg,neg_ne_zero] using hn⟩)
    · rintro (⟨⟨q,hq,hn⟩,_⟩ | hx | hx)
      · exact ⟨q,Or.inl hq,hn⟩
      · obtain ⟨w,hw,hn⟩ := hx.2
        exact ⟨w,Or.inr (Or.inl hw),hn⟩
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

set_option maxHeartbeats 1800000 in
/-- A second transverse direction can absorb the missing middle-row
points. Its translated partners occupy at most one position per row,
and the original grid cover can avoid them when their transverse
coordinate is outside the two neighboring rows. -/
theorem cover_grid_with_compatible_transverse_family {p : ℕ} [NeZero p]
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
    (W : Set (Grid p × H))
    (outer : ∀ w ∈ W,w.1.2 ≠ 0 ∧ w.1.2 ≠ -1)
    (compatible : ∀ w ∈ W, w.1.2 = 1 → ∀ x h, B ((x,0),h) ((0,1),k) = 0 →
      (∀ z, B ((z,0),h+w.2-k) ((0,1),k) ≠ 0) ∨
      (∀ z, B ((z,0),h+w.2-k) ((0,1),k) = 0 ↔ z = x+w.1.1))
    (distinct : Set.InjOn (fun w : Grid p × H => w.1.2) W) :
    HasCover (directionStep B (adjoinSignedFamily W (adjoinSigned ((1,0),0) (adjoinSigned ((0,1),k) T))))
      (active B (adjoinSignedFamily W (adjoinSigned ((1,0),0) (adjoinSigned ((0,1),k) T)))) :=
  cover_grid_with_transverse_family_both_sides pOdd pLarge B alt D k T negT lane tailTest
    zeroU testU testV tailCover W (fun w hw => (outer w hw).1) compatible
    (fun w hw he => ((outer w hw).2 he).elim)
    (fun _ _ b hb _ he => ((outer b hb).2 he).elim) distinct

set_option maxHeartbeats 800000 in
theorem cover_grid_with_aligned_transverse_family {p : ℕ} [NeZero p]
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
    (W : Set (Grid p × H))
    (outer : ∀ w ∈ W,w.1.2 ≠ 0 ∧ w.1.2 ≠ -1)
    (aligned : ∀ w ∈ W,w.1.2 = 1 → w.1.1 = 0 ∧
      ∀ x h,B ((x,0),h) ((0,1),k) = 0 → x = 0)
    (distinct : Set.InjOn (fun w : Grid p × H => w.1.2) W) :
    HasCover (directionStep B (adjoinSignedFamily W (adjoinSigned ((1,0),0) (adjoinSigned ((0,1),k) T))))
      (active B (adjoinSignedFamily W (adjoinSigned ((1,0),0) (adjoinSigned ((0,1),k) T)))) := by
  apply cover_grid_with_compatible_transverse_family pOdd pLarge B alt D k T negT lane tailTest
    zeroU testU testV tailCover W outer ?_ distinct
  intro w hw hy x h hx
  obtain ⟨hColumn,hRoot⟩ := aligned w hw hy
  have hx0 := hRoot x h hx
  rcases testV (h+w.2-k) with full | ⟨a,ha⟩
  · exact Or.inl full
  · have ha0 : a = 0 := hRoot _ _ ((ha a).mpr rfl)
    exact Or.inr (fun z => by rw [ha z,ha0,hx0,hColumn,zero_add])

set_option maxHeartbeats 1000000 in
theorem cover_grid_with_extra_transverse_family {p : ℕ} [NeZero p]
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
    (W : Set (Grid p × H))
    (outer : ∀ w ∈ W,w.1.2 ≠ 0 ∧ w.1.2 ≠ -1 ∧ w.1.2 ≠ 1)
    (distinct : Set.InjOn (fun w : Grid p × H => w.1.2) W) :
    HasCover (directionStep B (adjoinSignedFamily W (adjoinSigned ((1,0),0) (adjoinSigned ((0,1),k) T))))
      (active B (adjoinSignedFamily W (adjoinSigned ((1,0),0) (adjoinSigned ((0,1),k) T)))) := by
  exact cover_grid_with_aligned_transverse_family pOdd pLarge B alt D k T negT lane tailTest
    zeroU testU testV tailCover W (fun w hw => ⟨(outer w hw).1,(outer w hw).2.1⟩)
    (fun w hw hy => ((outer w hw).2.2 hy).elim) distinct
set_option maxHeartbeats 1000000 in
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
  have hOuter : ∀ q ∈ ({w} : Set (Grid p × H)),q.1.2 ≠ 0 ∧ q.1.2 ≠ -1 ∧ q.1.2 ≠ 1 := by
    intro q hq
    rw [Set.mem_singleton_iff.mp hq]
    exact ⟨hwo,hwl,hwh⟩
  have hDis : Set.InjOn (fun q : Grid p × H => q.1.2) ({w} : Set (Grid p × H)) := by
    intro a ha c hc _
    exact (Set.mem_singleton_iff.mp ha).trans (Set.mem_singleton_iff.mp hc).symm
  simpa only [adjoinSignedFamily_singleton] using cover_grid_with_extra_transverse_family
    pOdd pLarge B alt D k T negT lane tailTest zeroU testU testV tailCover {w} hOuter hDis
end NonorthogonalSums

#print axioms NonorthogonalSums.cover_grid_with_aligned_transverse_family
#print axioms NonorthogonalSums.cover_grid_with_extra_transverse_family
#print axioms NonorthogonalSums.cover_grid_with_extra_transverse_direction
#print axioms NonorthogonalSums.cover_grid_with_compatible_transverse_family

#print axioms NonorthogonalSums.cover_grid_with_transverse_family_both_sides
