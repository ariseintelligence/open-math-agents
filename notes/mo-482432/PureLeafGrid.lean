import MatchedHoleRows
import StarLane

namespace NonorthogonalSums

set_option maxHeartbeats 3000000 in
/-- Holes on either side are compatible with the middle of each
three-row piece. When both sides have a hole, they share the one
column where the middle pairing vanishes. -/
theorem cover_pure_leaf_grid_with_compatible_side_holes {p : ℕ} [NeZero p] (pOdd : p % 2 = 1) (pLarge : 2 < p)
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
    (holes : Set (Grid p × H))
    (holeRows : ∀ x ∈ holes, x.1.2 ≠ 0)
    (upperCompatible : ∀ h a,((a,1),h+k) ∈ holes →
      (∀ x,B ((x,0),h) ((0,1),k) ≠ 0) ∨
      (∀ x,B ((x,0),h) ((0,1),k) = 0 ↔ x = a))
    (lowerCompatible : ∀ h a, ((a,-1),h-k) ∈ holes →
      (∀ x, B ((x,0),h) ((0,1),k) ≠ 0) ∨
      (∀ x, B ((x,0),h) ((0,1),k) = 0 ↔ x = a))
    (coincident : ∀ h a b, ((a,1),h+k) ∈ holes → ((b,-1),h-k) ∈ holes →
      b = a ∧ (∀ x, B ((x,0),h) ((0,1),k) = 0 ↔ x = a))
    (oneHole : ∀ x ∈ holes,∀ y ∈ holes,x.1.2 = y.1.2 → x.2 = y.2 → x = y) :
    HasCover (directionStep B (adjoinSigned ((1,0),0) (adjoinSigned ((0,1),k) T)))
      (active B (adjoinSigned ((1,0),0) (adjoinSigned ((0,1),k) T)) \ holes) := by
  classical
  let : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr (by omega)
  let U : Grid p × H := ((1,0),0)
  let V : Grid p × H := ((0,1),k)
  let Q := adjoinSigned U (adjoinSigned V T)
  let R := directionStep B Q
  let S := active D (Prod.snd '' T)
  let point (y : ZMod p) (h : H) (x : ZMod p) : Grid p × H := ((x,y),h)
  have negQ : ∀ q ∈ Q,-q ∈ Q := adjoinSigned_neg _ _ (adjoinSigned_neg _ _ negT)
  have symm : ∀ ⦃x y⦄,R x y → R y x := fun _ _ he => directionStep_symm alt negQ he
  have hU : U ∈ Q := Or.inr (Or.inl rfl)
  have hV : V ∈ Q := Or.inl (Or.inr (Or.inl rfl))
  have hTail (q : Grid p × H) (hq : q ∈ T) : q ∈ Q := Or.inl (Or.inl hq)
  have hNegOne : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hRows : (-1 : ZMod p) ≠ 1 := by
    intro he
    have h2 : ((2 : ℕ) : ZMod p) = 0 := by
      calc
        ((2 : ℕ) : ZMod p) = 1+1 := by norm_num
        _ = 1+(-1) := congrArg (fun x : ZMod p => 1+x) he.symm
        _ = 0 := add_neg_cancel _
    exact Nat.not_dvd_of_pos_of_lt (by decide) pLarge ((ZMod.natCast_eq_zero_iff _ _).mp h2)
  have hInj (y : ZMod p) (z : H) : Function.Injective (point y z) :=
    fun _ _ he => congrArg (fun w : Grid p × H => w.1.1) he
  have hSep (y w : ZMod p) (z t : H) (hne : y ≠ w) :
      Disjoint (point y z '' Set.univ) (point w t '' Set.univ) := by
    apply Set.disjoint_left.mpr
    rintro x ⟨a,_,rfl⟩ ⟨b,_,he⟩
    exact hne (congrArg (fun v : Grid p × H => v.1.2) he).symm
  have hStep (y : ZMod p) (z : H) (hy : y ≠ 0) (x x' : ZMod p) (hx : unitCycleStep x x') :
      R (point y z x) (point y z x') := by
    rcases hx with rfl | rfl
    · exact ⟨U,hU,testU _ _ _ hy,by simp [point,U]⟩
    · refine ⟨-U,negQ _ hU,?_ ,?_⟩
      · rw [map_neg,neg_ne_zero]
        exact testU _ _ _ hy
      · simp [point,U,sub_eq_add_neg]
  let kept (h : H) : Set (ZMod p) := {x | h ∉ S ∧ B (point 0 h x) V ≠ 0}
  let upper (h : H) : Set (ZMod p) := {x | point 1 (h+k) x ∉ holes}
  let lower (h : H) : Set (ZMod p) := {x | point (-1) (h-k) x ∉ holes}
  let rows (h : H) : Set (Grid p × H) :=
    point 0 h '' kept h ∪ point (-1) (h-k) '' lower h ∪ point 1 (h+k) '' upper h
  have puncture (e : ZMod p) (g : H) (a : ZMod p) (ha : point e g a ∈ holes) :
      {x | point e g x ∉ holes} = {x | x ≠ a} := by
    ext x
    constructor
    · intro hx he
      exact hx (he.symm ▸ ha)
    · intro hx hh
      exact hx (hInj _ _ (oneHole _ hh _ ha rfl rfl))
  have coverRows (h : H) : HasCover R (rows h) := by
    have hEmpty (hs : h ∈ S) : kept h = ∅ := by ext x; simp [kept,hs]
    have hFull (hs : h ∉ S) (hv : ∀ x,B ((x,0),h) V ≠ 0) : kept h = Set.univ := by
      ext x
      simp [kept,hs,point,hv]
    have hPunctured (hs : h ∉ S) (a : ZMod p)
        (hv : ∀ x,B ((x,0),h) V = 0 ↔ x = a) : kept h = {x | x ≠ a} := by
      ext x
      exact ⟨fun hx => (not_congr (hv x)).mp hx.2,fun hx => ⟨hs,(not_congr (hv x)).mpr hx⟩⟩
    have low (x : ZMod p) (hx : x ∈ kept h) : R (point 0 h x) (point (-1) (h-k) x) :=
      ⟨-V,negQ _ hV,by simpa only [map_neg,neg_ne_zero] using hx.2,by simp [point,V,sub_eq_add_neg]⟩
    have high (x : ZMod p) (hx : x ∈ kept h) : R (point 0 h x) (point 1 (h+k) x) :=
      ⟨V,hV,hx.2,by simp [point,V]⟩
    change HasCover R (point 0 h '' kept h ∪ point (-1) (h-k) '' lower h ∪ point 1 (h+k) '' upper h)
    by_cases hUp : ∃ a,point 1 (h+k) a ∈ holes
    · obtain ⟨a,ha⟩ := hUp
      have hOnly : upper h = {x | x ≠ a} := puncture 1 (h+k) a ha
      rw [hOnly]
      by_cases hDown : ∃ b, point (-1) (h-k) b ∈ holes
      · obtain ⟨b, hb⟩ := hDown
        obtain ⟨same, hVanishing⟩ := coincident h a b ha hb
        subst b
        have hLower : lower h = {x | x ≠ a} := puncture (-1) (h-k) a hb
        rw [hLower]
        have hShape : kept h = ∅ ∨ kept h = {x | x ≠ a} := by
          by_cases hs : h ∈ S
          · exact Or.inl (hEmpty hs)
          · exact Or.inr (hPunctured hs a hVanishing)
        exact cover_leaf_rows_with_matching_holes pOdd R symm (point 0 h) (point (-1) (h-k))
          (point 1 (h+k)) (hInj _ _) (hInj _ _) (hInj _ _)
          (hSep _ _ _ _ hNegOne.symm) (hSep _ _ _ _ zero_ne_one) (hSep _ _ _ _ hRows)
          (hStep _ _ hNegOne) (hStep _ _ one_ne_zero) a (kept h) hShape low
      · have hLower : lower h = Set.univ :=
          Set.eq_univ_of_forall (fun x hx => hDown ⟨x,hx⟩)
        rw [hLower]
        have hShape : kept h = ∅ ∨ kept h = Set.univ ∨ kept h = {x | x ≠ a} := by
          by_cases hs : h ∈ S
          · exact Or.inl (hEmpty hs)
          rcases upperCompatible h a ha with hv | hv
          · exact Or.inr (Or.inl (hFull hs hv))
          · exact Or.inr (Or.inr (hPunctured hs a hv))
        exact cover_leaf_rows_with_upper_hole pOdd R symm (point 0 h) (point (-1) (h-k)) (point 1 (h+k))
          (hInj _ _) (hInj _ _) (hInj _ _)
          (hSep _ _ _ _ hNegOne.symm) (hSep _ _ _ _ zero_ne_one) (hSep _ _ _ _ hRows)
          (hStep _ _ hNegOne) (hStep _ _ one_ne_zero) a (kept h) hShape low high
    · have hAll : upper h = Set.univ :=
        Set.eq_univ_of_forall (fun x hx => hUp ⟨x,hx⟩)
      rw [hAll]
      by_cases hDown : ∃ a, point (-1) (h-k) a ∈ holes
      · obtain ⟨a, ha⟩ := hDown
        have hOnly : lower h = {x | x ≠ a} := puncture (-1) (h-k) a ha
        rw [hOnly]
        have hShape : kept h = ∅ ∨ kept h = Set.univ ∨ kept h = {x | x ≠ a} := by
          by_cases hs : h ∈ S
          · exact Or.inl (hEmpty hs)
          rcases lowerCompatible h a ha with hv | hv
          · exact Or.inr (Or.inl (hFull hs hv))
          · exact Or.inr (Or.inr (hPunctured hs a hv))
        have hc := cover_leaf_rows_with_upper_hole pOdd R symm (point 0 h)
          (point 1 (h+k)) (point (-1) (h-k)) (hInj _ _) (hInj _ _) (hInj _ _)
          (hSep _ _ _ _ zero_ne_one) (hSep _ _ _ _ hNegOne.symm) (hSep _ _ _ _ hRows.symm)
          (hStep _ _ one_ne_zero) (hStep _ _ hNegOne) a (kept h) hShape high low
        simpa only [Set.union_comm, Set.union_left_comm, Set.union_assoc] using hc
      · have hLower : lower h = Set.univ :=
          Set.eq_univ_of_forall (fun x hx => hDown ⟨x,hx⟩)
        rw [hLower]
        have hShape : kept h = ∅ ∨ kept h = Set.univ ∨ ∃ a,kept h = {x | x ≠ a} := by
          by_cases hs : h ∈ S
          · exact Or.inl (hEmpty hs)
          rcases testV h with hv | ⟨a,hv⟩
          · exact Or.inr (Or.inl (hFull hs hv))
          · exact Or.inr (Or.inr ⟨a,hPunctured hs a hv⟩)
        exact cover_leaf_rows pOdd pLarge R symm (point 0 h) (point (-1) (h-k)) (point 1 (h+k))
          (hInj _ _) (hInj _ _) (hInj _ _)
          (hSep _ _ _ _ hNegOne.symm) (hSep _ _ _ _ zero_ne_one) (hSep _ _ _ _ hRows)
          (hStep _ _ hNegOne) (hStep _ _ one_ne_zero) (kept h) hShape low high
  let slotOf (x : Grid p × H) : H :=
    x.2 + (if x.1.2 = -1 then k else if x.1.2 = 1 then -k else 0)
  have identify (h : H) (x : Grid p × H) (hx : x ∈ rows h) : slotOf x = h := by
    rcases hx with (⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩) | ⟨a,ha,rfl⟩
    · simp [slotOf,point,hNegOne.symm]
    · simp [slotOf,point]
    · simp [slotOf,point,hRows.symm]
  let N := ⋃ h, rows h
  have hN : HasCover R N := by
    apply HasCover.iUnion_of_disjoint (S := rows) coverRows
    intro s t hn
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hn ((identify _ _ hx).symm.trans (identify _ _ hy))
  let Y : Set (Grid p × H) := {x | x.1.2 = 0 ∧ x.2 ∈ S}
  have hY : HasCover R Y := by
    obtain ⟨f,hm,hi,hs⟩ := tailCover
    have hDir (z : H) (hz : z ∈ S) : ∃ q ∈ T,D z q.2 ≠ 0 ∧ f z = z+q.2 := by
      obtain ⟨v,⟨q,hq,rfl⟩,hn,hf⟩ := hs z hz
      exact ⟨q,hq,hn,hf⟩
    let move (z : H) : Grid p × H := if hz : z ∈ S then Classical.choose (hDir z hz) else 0
    have hMove (z : H) (hz : z ∈ S) : move z ∈ T ∧ D z (move z).2 ≠ 0 ∧ f z = z+(move z).2 := by
      simpa only [move,dif_pos hz] using Classical.choose_spec (hDir z hz)
    refine ⟨fun x => x+move x.2,?_,?_,?_⟩
    · intro x hx
      have he := hMove x.2 hx.2
      refine ⟨by simpa only [Prod.fst_add,Prod.snd_add,lane _ he.1,add_zero] using hx.1,?_⟩
      change x.2+(move x.2).2 ∈ S
      rw [← he.2.2]
      exact hm hx.2
    · intro x hx y hy he
      change x+move x.2 = y+move y.2 at he
      have hz : f x.2 = f y.2 := by
        rw [(hMove _ hx.2).2.2,(hMove _ hy.2).2.2]
        exact congrArg Prod.snd he
      have ht := hi hx.2 hy.2 hz
      rw [← ht] at he
      exact add_right_cancel he
    · intro x hx
      have he := hMove x.2 hx.2
      have hX : x = point 0 x.2 x.1.1 := Prod.ext (Prod.ext rfl hx.1) rfl
      have hTest : B x (move x.2) = D x.2 (move x.2).2 :=
        (congrArg (fun y => B y (move x.2)) hX).trans (tailTest _ _ _ he.1)
      exact ⟨move x.2,hTail _ he.1,fun hz => he.2.1 (hTest.symm.trans hz),rfl⟩
  let Z : Set (Grid p × H) := {x | x.1.2 ≠ 0 ∧ x.1.2 ≠ -1 ∧ x.1.2 ≠ 1}
  have hZ : HasCover R (Z \ holes) := by
    let J := {w : ZMod p × H // w.1 ≠ 0 ∧ w.1 ≠ -1 ∧ w.1 ≠ 1}
    let row (w : J) : Set (Grid p × H) :=
      point w.1.1 w.1.2 '' {x | point w.1.1 w.1.2 x ∉ holes}
    have hSet : (⋃ w,row w) = Z \ holes := by
      ext x
      constructor
      · intro hx
        obtain ⟨w,a,ha,rfl⟩ := Set.mem_iUnion.mp hx
        exact ⟨w.2,ha⟩
      · rintro ⟨hx,ha⟩
        exact Set.mem_iUnion.mpr ⟨⟨(x.1.2,x.2),hx⟩,x.1.1,ha,rfl⟩
    rw [← hSet]
    apply HasCover.iUnion_of_disjoint (S := row)
    · intro w
      let f := point w.1.1 w.1.2
      by_cases h : ∃ a,f a ∈ holes
      · obtain ⟨a,ha⟩ := h
        have hOnly : {x | f x ∉ holes} = {x | x ≠ a} := by
          ext x
          constructor
          · intro hx he
            exact hx (he.symm ▸ ha)
          · intro hx hh
            exact hx (hInj _ _ (oneHole _ hh _ ha rfl rfl))
        change HasCover R (f '' {x | f x ∉ holes})
        rw [hOnly]
        exact (unit_cycle_single_hole pOdd a).image f (hInj _ _) (hStep _ _ w.2.1)
      · have hAll : {x | f x ∉ holes} = Set.univ := by
          ext x
          exact ⟨fun _ => Set.mem_univ _,fun _ hn => h ⟨x,hn⟩⟩
        change HasCover R (f '' {x | f x ∉ holes})
        rw [hAll]
        exact cover_unit_cycle.image f (hInj _ _) (hStep _ _ w.2.1)
    · intro s t hn
      apply Set.disjoint_left.mpr
      rintro _ ⟨a,_,rfl⟩ ⟨b,_,he⟩
      exact hn (Subtype.ext (congrArg (fun x : Grid p × H => (x.1.2,x.2)) he).symm)
  have nonzeroMid (x : ZMod p) (h : H) (hh : h ∉ S)
      (ha : point 0 h x ∈ active B Q) : B (point 0 h x) V ≠ 0 := by
    intro hz
    obtain ⟨q,hq,hn⟩ := ha
    rcases hq with (ht | hv | hv) | hu | hu
    · exact hh ⟨q.2,⟨q,ht,rfl⟩,fun hzero => hn ((tailTest _ _ _ ht).trans hzero)⟩
    · exact hn ((congrArg (fun v => B (point 0 h x) v) hv).trans hz)
    · apply hn
      rw [hv,map_neg,hz,neg_zero]
    · exact hn ((congrArg (fun v => B (point 0 h x) v) hu).trans (zeroU _ _))
    · apply hn
      rw [hu,map_neg]
      exact neg_eq_zero.mpr (zeroU _ _)
  have hWhole : active B Q \ holes = (Y ∪ N) ∪ (Z \ holes) := by
    ext x
    constructor
    · rintro ⟨hx,hxH⟩
      by_cases hy : x.1.2 = 0
      · left
        by_cases hh : x.2 ∈ S
        · exact Or.inl ⟨hy,hh⟩
        · apply Or.inr
          have hP : point 0 x.2 x.1.1 = x := Prod.ext (Prod.ext rfl hy.symm) rfl
          exact Set.mem_iUnion.mpr ⟨x.2,Or.inl (Or.inl
            ⟨x.1.1,⟨hh,nonzeroMid _ _ hh (hP.symm ▸ hx)⟩,hP⟩)⟩
      · by_cases hl : x.1.2 = -1
        · have hP : point (-1) ((x.2+k)-k) x.1.1 = x :=
            Prod.ext (Prod.ext rfl hl.symm) (by simp [point])
          exact Or.inl (Or.inr (Set.mem_iUnion.mpr
            ⟨x.2+k,Or.inl (Or.inr ⟨x.1.1,fun h => hxH (hP ▸ h),hP⟩)⟩))
        · by_cases hr : x.1.2 = 1
          · have hP : point 1 ((x.2-k)+k) x.1.1 = x := Prod.ext (Prod.ext rfl hr.symm) (by simp [point])
            exact Or.inl (Or.inr (Set.mem_iUnion.mpr
              ⟨x.2-k,Or.inr ⟨x.1.1,fun h => hxH (hP ▸ h),hP⟩⟩))
          · exact Or.inr ⟨⟨hy,hl,hr⟩,hxH⟩
    · rintro ((hx | hx) | ⟨hx,hxH⟩)
      · refine ⟨?_,fun he => holeRows _ he hx.1⟩
        obtain ⟨_,⟨q,hq,rfl⟩,hn⟩ := hx.2
        have hP : x = point 0 x.2 x.1.1 := Prod.ext (Prod.ext rfl hx.1) rfl
        exact ⟨q,hTail q hq,fun he => hn ((tailTest _ _ _ hq).symm.trans
          ((congrArg (fun y => B y q) hP).symm.trans he))⟩
      · obtain ⟨h,hh⟩ := Set.mem_iUnion.mp hx
        rcases hh with (⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩) | ⟨a,ha,rfl⟩
        · exact ⟨⟨V,hV,ha.2⟩,fun he => holeRows _ he rfl⟩
        · exact ⟨⟨U,hU,testU _ _ _ hNegOne⟩,ha⟩
        · exact ⟨⟨U,hU,testU _ _ _ one_ne_zero⟩,ha⟩
      · exact ⟨⟨U,hU,testU _ _ _ hx.1⟩,hxH⟩
  have disYN : Disjoint Y N := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨h,hh⟩ := Set.mem_iUnion.mp hy
    rcases hh with (⟨a,ha,rfl⟩ | ⟨a,_,rfl⟩) | ⟨a,_,rfl⟩
    · exact ha.1 hx.2
    · exact hNegOne hx.1
    · exact one_ne_zero hx.1
  have disYZ : Disjoint Y Z := Set.disjoint_left.mpr (fun _ hx hy => hy.1 hx.1)
  have disNZ : Disjoint N Z := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨h,hh⟩ := Set.mem_iUnion.mp hx
    rcases hh with (⟨a,ha,rfl⟩ | ⟨a,_,rfl⟩) | ⟨a,_,rfl⟩
    · exact hy.1 rfl
    · exact hy.2.1 rfl
    · exact hy.2.2 rfl
  have outside : Disjoint (Y ∪ N) Z := Set.disjoint_union_left.mpr ⟨disYZ,disNZ⟩
  change HasCover R (active B Q \ holes)
  rw [hWhole]
  exact (hY.union hN disYN).union hZ (outside.mono_right Set.sdiff_subset)

set_option maxHeartbeats 3000000 in
/-- A pure horizontal direction and its only transverse neighbor can be
removed together. All other directions stay on the middle row, where
their tests factor through the spectator group. -/
theorem cover_pure_leaf_grid_with_upper_holes {p : ℕ} [NeZero p] (pOdd : p % 2 = 1) (pLarge : 2 < p)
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
    (holes : Set (Grid p × H))
    (holeRows : ∀ x ∈ holes,x.1.2 ≠ 0 ∧ x.1.2 ≠ -1)
    (compatible : ∀ h a,((a,1),h+k) ∈ holes →
      (∀ x,B ((x,0),h) ((0,1),k) ≠ 0) ∨
      (∀ x,B ((x,0),h) ((0,1),k) = 0 ↔ x = a))
    (oneHole : ∀ x ∈ holes,∀ y ∈ holes,x.1.2 = y.1.2 → x.2 = y.2 → x = y) :
    HasCover (directionStep B (adjoinSigned ((1,0),0) (adjoinSigned ((0,1),k) T)))
      (active B (adjoinSigned ((1,0),0) (adjoinSigned ((0,1),k) T)) \ holes) :=
  cover_pure_leaf_grid_with_compatible_side_holes pOdd pLarge B alt D k T negT lane tailTest
    zeroU testU testV tailCover holes (fun x hx => (holeRows x hx).1) compatible
    (fun _ _ ha => ((holeRows _ ha).2 rfl).elim)
    (fun _ _ _ _ hb => ((holeRows _ hb).2 rfl).elim) oneHole

set_option maxHeartbeats 1000000 in
theorem cover_pure_leaf_grid_avoiding {p : ℕ} [NeZero p] (pOdd : p % 2 = 1) (pLarge : 2 < p)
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
    (holes : Set (Grid p × H))
    (holeRows : ∀ x ∈ holes,x.1.2 ≠ 0 ∧ x.1.2 ≠ -1 ∧ x.1.2 ≠ 1)
    (oneHole : ∀ x ∈ holes,∀ y ∈ holes,x.1.2 = y.1.2 → x.2 = y.2 → x = y) :
    HasCover (directionStep B (adjoinSigned ((1,0),0) (adjoinSigned ((0,1),k) T)))
      (active B (adjoinSigned ((1,0),0) (adjoinSigned ((0,1),k) T)) \ holes) := by
  exact cover_pure_leaf_grid_with_upper_holes pOdd pLarge B alt D k T negT lane tailTest zeroU
    testU testV tailCover holes (fun x hx => ⟨(holeRows x hx).1,(holeRows x hx).2.1⟩)
    (fun h a ha => ((holeRows _ ha).2.2 rfl).elim) oneHole
set_option maxHeartbeats 1000000 in
theorem cover_pure_leaf_grid {p : ℕ} [NeZero p] (pOdd : p % 2 = 1) (pLarge : 2 < p)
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
    (tailCover : HasCover (directionStep D (Prod.snd '' T)) (active D (Prod.snd '' T))) :
    HasCover (directionStep B (adjoinSigned ((1,0),0) (adjoinSigned ((0,1),k) T)))
      (active B (adjoinSigned ((1,0),0) (adjoinSigned ((0,1),k) T))) := by
  simpa only [Set.sdiff_empty] using cover_pure_leaf_grid_avoiding pOdd pLarge B alt D k T negT
    lane tailTest zeroU testU testV tailCover ∅ (by simp) (by simp)
end NonorthogonalSums

#print axioms NonorthogonalSums.cover_pure_leaf_grid_with_upper_holes
#print axioms NonorthogonalSums.cover_pure_leaf_grid_avoiding
#print axioms NonorthogonalSums.cover_pure_leaf_grid

#print axioms NonorthogonalSums.cover_pure_leaf_grid_with_compatible_side_holes
