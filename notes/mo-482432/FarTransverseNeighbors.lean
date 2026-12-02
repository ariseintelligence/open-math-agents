import TwinTransverseGrid
import ExtraTransverseGrid

namespace NonorthogonalSums

set_option maxHeartbeats 1600000 in
/-- A new neighbor is chosen for each newly active point. If the chosen
neighbors have distinct levels, the translated partners use at most one
reserved point per horizontal row. -/
theorem cover_by_avoiding_reservations {p : ℕ} {H C : Type*} [AddCommGroup H] [AddCommGroup C]
    (B : Pairing (Grid p × H) C) (alt : ∀ x, B x x = 0)
    (Q W : Set (Grid p × H)) (negQ : ∀ q ∈ Q, -q ∈ Q)
    (axis : ∀ x : Grid p × H, x.1.2 ≠ 0 → x ∈ active B Q)
    (sameRoot : ∀ x ∉ active B Q, ∀ y ∉ active B Q, x.2 = y.2 → x = y)
    (allowed : Grid p × H → Prop) (allowedNonzero : ∀ x, allowed x → x.1.2 ≠ 0)
    (outward : ∀ x ∉ active B Q, ∀ w ∈ W, allowed (x+w))
    (distinct : Set.InjOn (fun w : Grid p × H => w.1.2) W)
    (coverAvoiding : ∀ holes : Set (Grid p × H),
      (∀ x ∈ holes, allowed x) →
      (∀ x ∈ holes, ∀ y ∈ holes, x.1.2 = y.1.2 → x.2 = y.2 → x = y) →
      HasCover (directionStep B Q) (active B Q \ holes)) :
    HasCover (directionStep B (adjoinSignedFamily W Q)) (active B (adjoinSignedFamily W Q)) := by
  classical
  let Q' := adjoinSignedFamily W Q
  let R := directionStep B Q'
  let A : Set (Grid p × H) := {x | x ∉ active B Q ∧ ∃ w ∈ W, B x w ≠ 0}
  let move (x : Grid p × H) : Grid p × H := if hx : x ∈ A then Classical.choose hx.2 else 0
  have hMove (x : Grid p × H) (hx : x ∈ A) : move x ∈ W ∧ B x (move x) ≠ 0 := by
    simpa only [move,dif_pos hx] using Classical.choose_spec hx.2
  let shift (x : Grid p × H) := x+move x
  let holes := shift '' A
  have negQ' : ∀ q ∈ Q', -q ∈ Q' := by
    rintro q (hq | hq | ⟨w,hw,rfl⟩)
    · exact Or.inl (negQ _ hq)
    · exact Or.inr (Or.inr ⟨q,hq,rfl⟩)
    · exact Or.inr (Or.inl (by simpa only [neg_neg] using hw))
  have atZero (x : Grid p × H) (hx : x ∈ A) : x.1.2 = 0 := by
    by_contra h
    exact hx.1 (axis x h)
  have shiftY (x : Grid p × H) (hx : x ∈ A) : (shift x).1.2 = (move x).1.2 := by
    simp only [shift,Prod.fst_add,Prod.snd_add,atZero x hx,zero_add]
  have holeRows (x : Grid p × H) (hx : x ∈ holes) : allowed x := by
    obtain ⟨y,hy,rfl⟩ := hx
    exact outward y hy.1 _ (hMove y hy).1
  have source_eq (x : Grid p × H) (hx : x ∈ A) (y : Grid p × H) (hy : y ∈ A)
      (hyCoord : (shift x).1.2 = (shift y).1.2) (hs : (shift x).2 = (shift y).2) : x = y := by
    have hSame := distinct (hMove x hx).1 (hMove y hy).1
      ((shiftY x hx).symm.trans (hyCoord.trans (shiftY y hy)))
    change x.2+(move x).2 = y.2+(move y).2 at hs
    rw [hSame] at hs
    exact sameRoot x hx.1 y hy.1 (add_right_cancel hs)
  have oneHole (x : Grid p × H) (hx : x ∈ holes) (y : Grid p × H) (hy : y ∈ holes)
      (hyCoord : x.1.2 = y.1.2) (he : x.2 = y.2) : x = y := by
    obtain ⟨a,ha,rfl⟩ := hx
    obtain ⟨b,hb,rfl⟩ := hy
    exact congrArg shift (source_eq a ha b hb hyCoord he)
  have old : HasCover R (active B Q \ holes) :=
    (coverAvoiding holes holeRows oneHole).mono_rel (by
      rintro x y ⟨q,hq,hn,he⟩
      exact ⟨q,Or.inl hq,hn,he⟩)
  have hSep : Disjoint A holes := Set.disjoint_left.mpr
    (fun x hx hy => allowedNonzero x (holeRows x hy) (atZero x hx))
  have new : HasCover R (A ∪ holes) := by
    have hJoin (x : Grid p × H) (hx : x ∈ A) : R x (shift x) :=
      ⟨move x,Or.inr (Or.inl (hMove x hx).1),(hMove x hx).2,rfl⟩
    have hs : Disjoint (id '' A) (shift '' A) := by simpa only [Set.image_id] using hSep
    simpa only [Set.image_id] using HasCover.of_swap_images R A id shift Function.injective_id
      (fun x hx y hy he => source_eq x hx y hy
        (congrArg (fun v : Grid p × H => v.1.2) he) (congrArg Prod.snd he)) hs hJoin
      (fun x hx => directionStep_symm alt negQ' (hJoin x hx))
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
      · obtain ⟨q,hq,hn⟩ := axis x (allowedNonzero _ (holeRows x hx))
        exact ⟨q,Or.inl hq,hn⟩
  change HasCover R (active B Q')
  rw [hAll]
  apply old.union new
  apply Set.disjoint_left.mpr
  rintro _ hx (h | h)
  · exact h.1 hx.1
  · exact hx.2 h

theorem cover_by_avoiding_reserved_rows {p : ℕ} {H C : Type*} [AddCommGroup H] [AddCommGroup C]
    (B : Pairing (Grid p × H) C) (alt : ∀ x, B x x = 0)
    (Q W : Set (Grid p × H)) (negQ : ∀ q ∈ Q, -q ∈ Q)
    (axis : ∀ x : Grid p × H, x.1.2 ≠ 0 → x ∈ active B Q)
    (sameRoot : ∀ x ∉ active B Q, ∀ y ∉ active B Q, x.2 = y.2 → x = y)
    (allowed : ZMod p → Prop) (allowedNonzero : ∀ y, allowed y → y ≠ 0)
    (outward : ∀ w ∈ W, allowed w.1.2)
    (distinct : Set.InjOn (fun w : Grid p × H => w.1.2) W)
    (coverAvoiding : ∀ holes : Set (Grid p × H),
      (∀ x ∈ holes, allowed x.1.2) →
      (∀ x ∈ holes, ∀ y ∈ holes, x.1.2 = y.1.2 → x.2 = y.2 → x = y) →
      HasCover (directionStep B Q) (active B Q \ holes)) :
    HasCover (directionStep B (adjoinSignedFamily W Q)) (active B (adjoinSignedFamily W Q)) := by
  have allowedShift (x : Grid p × H) (hx : x ∉ active B Q) (w : Grid p × H) (hw : w ∈ W) :
      allowed (x+w).1.2 := by
    have rowZero : x.1.2 = 0 := by
      by_contra hn
      exact hx (axis _ hn)
    simpa only [Prod.fst_add,Prod.snd_add,rowZero,zero_add] using outward w hw
  exact cover_by_avoiding_reservations B alt Q W negQ axis sameRoot (fun x => allowed x.1.2)
    (fun x hx => allowedNonzero x.1.2 hx) allowedShift distinct coverAvoiding
/-- A shifted neighbor in the first transverse row and any collection
of distinct neighbors outside the five reserved levels can be removed
together. -/
theorem cover_grid_with_shifted_and_available_neighbors {p : ℕ} [NeZero p]
    (pOdd : p % 2 = 1) (pLarge : 3 < p)
    {H C : Type*} [AddCommGroup H] [AddCommGroup C]
    (B : Pairing (Grid p × H) C) (alt : ∀ x, B x x = 0)
    (D : Pairing H C) (k l : H) (b : ZMod p) (hb : b ≠ 0)
    (T : Set (Grid p × H)) (negT : ∀ q ∈ T, -q ∈ T)
    (lane : ∀ q ∈ T, q.1.2 = 0)
    (tailTest : ∀ x h q, q ∈ T → B ((x,0),h) q = D h q.2)
    (zeroU : ∀ x h, B ((x,0),h) ((1,0),0) = 0)
    (testU : ∀ x y h, y ≠ 0 → B ((x,y),h) ((1,0),0) ≠ 0)
    (testV : ∀ h, (∀ x, B ((x,0),h) ((0,1),k) ≠ 0) ∨
      (∀ x, B ((x,0),h) ((0,1),k) = 0 ↔ x = 0))
    (testW : ∀ h, B ((0,-1),h-k) ((b,1),l) ≠ 0 ∨ B ((0,1),h+k) ((b,1),l) ≠ 0)
    (tailCover : HasCover (directionStep D (Prod.snd '' T)) (active D (Prod.snd '' T)))
    (W : Set (Grid p × H))
    (ready : ∀ x : Grid p × H, x.1.2 = 0 → B x ((0,1),k) = 0 → B x ((b,1),l) = 0 →
      ∀ w ∈ W, shiftedReservationAvailable B k l b (x+w))
    (distinct : Set.InjOn (fun x : Grid p × H => x.1.2) W) :
    HasCover (directionStep B (adjoinSignedFamily W
        (adjoinSigned ((b,1),l) (adjoinSigned ((1,0),0) (adjoinSigned ((0,1),k) T)))))
      (active B (adjoinSignedFamily W
        (adjoinSigned ((b,1),l) (adjoinSigned ((1,0),0) (adjoinSigned ((0,1),k) T))))) := by
  let U : Grid p × H := ((1,0),0)
  let V : Grid p × H := ((0,1),k)
  let Q := adjoinSigned ((b,1),l) (adjoinSigned U (adjoinSigned V T))
  have negQ : ∀ z ∈ Q, -z ∈ Q :=
    adjoinSigned_neg _ _ (adjoinSigned_neg _ _ (adjoinSigned_neg _ _ negT))
  have uQ : U ∈ Q := Or.inl (Or.inr (Or.inl rfl))
  have vQ : V ∈ Q := Or.inl (Or.inl (Or.inr (Or.inl rfl)))
  have axis (x : Grid p × H) (hx : x.1.2 ≠ 0) : x ∈ active B Q := ⟨U,uQ,testU _ _ _ hx⟩
  have inactive (x : Grid p × H) (hx : x ∉ active B Q) : x = ((0,0),x.2) := by
    have hy : x.1.2 = 0 := by
      by_contra h
      exact hx (axis x h)
    have he : x = ((x.1.1,0),x.2) := Prod.ext (Prod.ext rfl hy) rfl
    have hv : B ((x.1.1,0),x.2) V = 0 := by
      by_contra hn
      exact hx ⟨V,vQ,he.symm ▸ hn⟩
    obtain h | h := testV x.2
    · exact (h _ hv).elim
    · exact Prod.ext (Prod.ext ((h _).mp hv) hy) rfl
  have same (x : Grid p × H) (hx : x ∉ active B Q) (y : Grid p × H) (hy : y ∉ active B Q)
      (he : x.2 = y.2) : x = y :=
    (inactive x hx).trans ((congrArg (fun h : H => ((0,0),h)) he).trans (inactive y hy).symm)
  have allowedShift (x : Grid p × H) (hx : x ∉ active B Q) (w : Grid p × H) (hw : w ∈ W) :
      shiftedReservationAvailable B k l b (x+w) := by
    have hv : B x V = 0 := by
      by_contra hn
      exact hx ⟨V,vQ,hn⟩
    have hw0 : B x ((b,1),l) = 0 := by
      by_contra hn
      exact hx ⟨((b,1),l),Or.inr (Or.inl rfl),hn⟩
    exact ready x (congrArg (fun z : Grid p × H => z.1.2) (inactive x hx)) hv hw0 w hw
  exact cover_by_avoiding_reservations B alt Q W negQ axis same
    (shiftedReservationAvailable B k l b) (fun _ h => h.1) allowedShift distinct
    (cover_grid_with_shifted_neighbor_avoiding_available pOdd pLarge B alt D k l b hb T negT
      lane tailTest zeroU testU testV testW tailCover)

theorem cover_grid_with_shifted_and_far_neighbors {p : ℕ} [NeZero p]
    (pOdd : p % 2 = 1) (pLarge : 3 < p)
    {H C : Type*} [AddCommGroup H] [AddCommGroup C]
    (B : Pairing (Grid p × H) C) (alt : ∀ x, B x x = 0)
    (D : Pairing H C) (k l : H) (b : ZMod p) (hb : b ≠ 0)
    (T : Set (Grid p × H)) (negT : ∀ q ∈ T, -q ∈ T)
    (lane : ∀ q ∈ T, q.1.2 = 0)
    (tailTest : ∀ x h q, q ∈ T → B ((x,0),h) q = D h q.2)
    (zeroU : ∀ x h, B ((x,0),h) ((1,0),0) = 0)
    (testU : ∀ x y h, y ≠ 0 → B ((x,y),h) ((1,0),0) ≠ 0)
    (testV : ∀ h, (∀ x, B ((x,0),h) ((0,1),k) ≠ 0) ∨
      (∀ x, B ((x,0),h) ((0,1),k) = 0 ↔ x = 0))
    (testW : ∀ h, B ((0,-1),h-k) ((b,1),l) ≠ 0 ∨ B ((0,1),h+k) ((b,1),l) ≠ 0)
    (tailCover : HasCover (directionStep D (Prod.snd '' T)) (active D (Prod.snd '' T)))
    (W : Set (Grid p × H))
    (outward : ∀ x ∈ W, x.1.2 ≠ 0 ∧ x.1.2 ≠ -1 ∧ x.1.2 ≠ 1 ∧ x.1.2 ≠ -2 ∧ x.1.2 ≠ 2)
    (distinct : Set.InjOn (fun x : Grid p × H => x.1.2) W) :
    HasCover (directionStep B (adjoinSignedFamily W
        (adjoinSigned ((b,1),l) (adjoinSigned ((1,0),0) (adjoinSigned ((0,1),k) T)))))
      (active B (adjoinSignedFamily W
        (adjoinSigned ((b,1),l) (adjoinSigned ((1,0),0) (adjoinSigned ((0,1),k) T))))) := by
  apply cover_grid_with_shifted_and_available_neighbors pOdd pLarge B alt D k l b hb T negT lane
    tailTest zeroU testU testV testW tailCover W ?_ distinct
  intro x h0 _ _ w hw
  have level : (x+w).1.2 = w.1.2 := by
    simp only [Prod.fst_add,Prod.snd_add,h0,zero_add]
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := outward w hw
  exact ⟨fun h => h₁ (level.symm.trans h),fun h => h₂ (level.symm.trans h),
    fun h => h₃ (level.symm.trans h),fun h => (h₄ (level.symm.trans h)).elim,
    fun h => (h₅ (level.symm.trans h)).elim⟩

set_option maxHeartbeats 1300000 in
/-- At level minus two a nonzero second-component V test separates the
reservation from borrowed points. At level two a nonzero W test also
suffices, since the slot would borrow at level minus two instead. -/
theorem cover_grid_with_shifted_probe_separation {p : ℕ} [NeZero p]
    (pOdd : p % 2 = 1) (pLarge : 3 < p)
    {H C C' : Type*} [AddCommGroup H] [AddCommGroup C] [AddCommGroup C']
    (B : Pairing (Grid p × H) (C × C')) (alt : ∀ x, B x x = 0)
    (D : Pairing H (C × C')) (k l : H) (b : ZMod p) (hb : b ≠ 0)
    (T : Set (Grid p × H)) (negT : ∀ q ∈ T, -q ∈ T)
    (lane : ∀ q ∈ T, q.1.2 = 0)
    (tailTest : ∀ x h q, q ∈ T → B ((x,0),h) q = D h q.2)
    (zeroU : ∀ x h, B ((x,0),h) ((1,0),0) = 0)
    (testU : ∀ x y h, y ≠ 0 → B ((x,y),h) ((1,0),0) ≠ 0)
    (testV : ∀ h, (∀ x, B ((x,0),h) ((0,1),k) ≠ 0) ∨
      (∀ x, B ((x,0),h) ((0,1),k) = 0 ↔ x = 0))
    (testW : ∀ h, B ((0,-1),h-k) ((b,1),l) ≠ 0 ∨ B ((0,1),h+k) ((b,1),l) ≠ 0)
    (tailCover : HasCover (directionStep D (Prod.snd '' T)) (active D (Prod.snd '' T)))
    (vRead wRead : H →+ C')
    (vSecond : ∀ x h, (B ((x,0),h) ((0,1),k)).2 = vRead h)
    (wSecond : ∀ x y h, (B ((x,y),h) ((b,1),l)).2 = wRead h)
    (vK : vRead k = 0) (vL : vRead l = 0) (wK : wRead k = 0) (wL : wRead l = 0)
    (W : Set (Grid p × H))
    (outer : ∀ w ∈ W, w.1.2 ≠ 0 ∧ w.1.2 ≠ -1 ∧ w.1.2 ≠ 1 ∧
      (w.1.2 = -2 → vRead w.2 ≠ 0) ∧
      (w.1.2 = 2 → vRead w.2 ≠ 0 ∨ wRead w.2 ≠ 0))
    (distinct : Set.InjOn (fun x : Grid p × H => x.1.2) W) :
    HasCover (directionStep B (adjoinSignedFamily W
        (adjoinSigned ((b,1),l) (adjoinSigned ((1,0),0) (adjoinSigned ((0,1),k) T)))))
      (active B (adjoinSignedFamily W
        (adjoinSigned ((b,1),l) (adjoinSigned ((1,0),0) (adjoinSigned ((0,1),k) T))))) := by
  apply cover_grid_with_shifted_and_available_neighbors pOdd pLarge B alt D k l b hb T negT lane
    tailTest zeroU testU testV testW tailCover W ?_ distinct
  intro x hx hv hw w hW
  have hLevel : (x+w).1.2 = w.1.2 := by simp only [Prod.fst_add,Prod.snd_add,hx,zero_add]
  have hX : x = ((x.1.1,0),x.2) := Prod.ext (Prod.ext rfl hx) rfl
  rw [hX] at hv hw
  have hv0 : vRead x.2 = 0 := (vSecond _ _).symm.trans (congrArg Prod.snd hv)
  have hw0 : wRead x.2 = 0 := (wSecond _ _ _).symm.trans (congrArg Prod.snd hw)
  obtain ⟨h₀,hm,hp,hm₂,hp₂⟩ := outer w hW
  refine ⟨fun he => h₀ (hLevel.symm.trans he),fun he => hm (hLevel.symm.trans he),
    fun he => hp (hLevel.symm.trans he),?_,?_⟩
  · intro he
    left
    intro hZero
    have hv' := (vSecond _ _).symm.trans (congrArg Prod.snd hZero)
    change vRead (x.2+w.2+k+l) = 0 at hv'
    exact hm₂ (hLevel.symm.trans he) (by simpa only [map_add,hv0,vK,vL,zero_add,add_zero] using hv')
  · intro he
    rcases hp₂ (hLevel.symm.trans he) with hv' | hw'
    · left
      intro hZero
      have hz := (vSecond _ _).symm.trans (congrArg Prod.snd hZero)
      change vRead (x.2+w.2-k-l) = 0 at hz
      exact hv' (by simpa only [map_add,map_sub,hv0,vK,vL,zero_add,sub_zero] using hz)
    · right
      intro hZero
      have hz := (wSecond _ _ _).symm.trans (congrArg Prod.snd hZero)
      change wRead (x.2+w.2-k-l-k) = 0 at hz
      exact hw' (by simpa only [map_add,map_sub,hw0,wK,wL,zero_add,sub_zero] using hz)

end NonorthogonalSums

#print axioms NonorthogonalSums.cover_by_avoiding_reserved_rows
#print axioms NonorthogonalSums.cover_grid_with_shifted_and_far_neighbors
#print axioms NonorthogonalSums.cover_grid_with_shifted_and_available_neighbors
#print axioms NonorthogonalSums.cover_grid_with_shifted_probe_separation
