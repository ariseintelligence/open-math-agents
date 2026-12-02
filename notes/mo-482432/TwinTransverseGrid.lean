import PureLeafGrid
import LeafRowsShiftedHole

namespace NonorthogonalSums

/-- A reserved position avoids the three center levels. At level ±2
it may share the level with a borrowed point if the corresponding slot
cannot borrow into that horizontal row. -/
def shiftedReservationAvailable {p : ℕ} {H C : Type*} [AddCommGroup H] [AddCommGroup C]
    (B : Pairing (Grid p × H) C) (k l : H) (b : ZMod p) (x : Grid p × H) : Prop :=
  x.1.2 ≠ 0 ∧ x.1.2 ≠ -1 ∧ x.1.2 ≠ 1 ∧
    (x.1.2 = -2 →
      let h := x.2+k+l
      B ((0,0),h) ((0,1),k) ≠ 0 ∨ B ((0,-1),h-k) ((b,1),l) = 0) ∧
    (x.1.2 = 2 →
      let h := x.2-k-l
      B ((0,0),h) ((0,1),k) ≠ 0 ∨ B ((0,-1),h-k) ((b,1),l) ≠ 0)

set_option maxHeartbeats 5000000 in
/-- Two directions in the same transverse row can be removed together with
the horizontal direction. When an occupied upper row loses the wrong
column, a spare point of a neighboring row is matched into row two or minus two. -/
theorem cover_grid_with_shifted_neighbor_avoiding_available {p : ℕ} [NeZero p]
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
    (avoided : Set (Grid p × H))
    (avoidRows : ∀ x ∈ avoided, shiftedReservationAvailable B k l b x)
    (avoidUnique : ∀ x ∈ avoided, ∀ y ∈ avoided, x.1.2 = y.1.2 → x.2 = y.2 → x = y) :
    HasCover (directionStep B (adjoinSigned ((b,1),l) (adjoinSigned ((1,0),0) (adjoinSigned ((0,1),k) T))))
      (active B (adjoinSigned ((b,1),l) (adjoinSigned ((1,0),0) (adjoinSigned ((0,1),k) T))) \ avoided) := by
  classical
  let : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr (by omega)
  let U : Grid p × H := ((1,0),0)
  let V : Grid p × H := ((0,1),k)
  let W : Grid p × H := ((b,1),l)
  let Q := adjoinSigned W (adjoinSigned U (adjoinSigned V T))
  let R := directionStep B Q
  let S := active D (Prod.snd '' T)
  let point (y : ZMod p) (h : H) (x : ZMod p) : Grid p × H := ((x,y),h)
  have negQ : ∀ q ∈ Q, -q ∈ Q := adjoinSigned_neg _ _
    (adjoinSigned_neg _ _ (adjoinSigned_neg _ _ negT))
  have symm : ∀ ⦃x y⦄, R x y → R y x := fun _ _ he => directionStep_symm alt negQ he
  have hU : U ∈ Q := Or.inl (Or.inr (Or.inl rfl))
  have hV : V ∈ Q := Or.inl (Or.inl (Or.inr (Or.inl rfl)))
  have hW : W ∈ Q := Or.inr (Or.inl rfl)
  have hTail (q : Grid p × H) (hq : q ∈ T) : q ∈ Q := Or.inl (Or.inl (Or.inl hq))
  have hSmall (n : ℕ) (hn : 0 < n) (hpn : n < p) : (n : ZMod p) ≠ 0 :=
    fun he => Nat.not_dvd_of_pos_of_lt hn hpn ((ZMod.natCast_eq_zero_iff _ _).mp he)
  have hOne : (1 : ZMod p) ≠ 0 := one_ne_zero
  have hNegOne : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr hOne
  have hRows : (-1 : ZMod p) ≠ 1 := by
    intro he
    apply hSmall 2 (by decide) (by omega)
    change (2 : ZMod p) = 0
    linear_combination -he
  have hTwo : (2 : ZMod p) ≠ 0 := hSmall 2 (by decide) (by omega)
  have hTwoNeg : (2 : ZMod p) ≠ -1 := by
    intro he
    apply hSmall 3 (by decide) pLarge
    change (3 : ZMod p) = 0
    linear_combination he
  have hTwoOne : (2 : ZMod p) ≠ 1 := by
    intro he
    apply hOne
    linear_combination he
  have hNegTwo : (-2 : ZMod p) ≠ 0 := neg_ne_zero.mpr hTwo
  have hNegTwoNeg : (-2 : ZMod p) ≠ -1 := fun he => hTwoOne (neg_injective he)
  have hNegTwoOne : (-2 : ZMod p) ≠ 1 := fun he => hTwoNeg (by simpa using congrArg Neg.neg he)
  have hOpp : (-2 : ZMod p) ≠ 2 := by
    intro he
    have hp4 : 4 < p := by
      by_contra! h
      have hp : p = 4 := by omega
      simp [hp] at pOdd
    apply hSmall 4 (by decide) hp4
    change (4 : ZMod p) = 0
    linear_combination -he
  have hInj (y : ZMod p) (h : H) : Function.Injective (point y h) :=
    fun _ _ he => congrArg (fun w : Grid p × H => w.1.1) he
  have hSep (y w : ZMod p) (h t : H) (hne : y ≠ w) :
      Disjoint (point y h '' Set.univ) (point w t '' Set.univ) := by
    apply Set.disjoint_left.mpr
    rintro x ⟨a,_,rfl⟩ ⟨c,_,he⟩
    exact hne (congrArg (fun v : Grid p × H => v.1.2) he).symm
  have hStep (y : ZMod p) (h : H) (hy : y ≠ 0) (x x' : ZMod p) (hx : unitCycleStep x x') :
      R (point y h x) (point y h x') := by
    rcases hx with rfl | rfl
    · exact ⟨U,hU,testU _ _ _ hy,by simp [point,U]⟩
    · exact ⟨-U,negQ _ hU,by simpa only [map_neg,neg_ne_zero] using testU x y h hy,
        by simp [point,U,sub_eq_add_neg]⟩
  let mid (h : H) := point 0 h
  let low (h : H) := point (-1) (h-k)
  let high (h : H) := point 1 (h+k)
  let fresh : Set H := {h | h ∉ S ∧ B (mid h 0) V = 0 ∧ B (mid h 0) W ≠ 0}
  let source (h : H) := mid h 0
  let partner (h : H) := point 1 (h+l) b
  let A := source '' fresh
  let P := partner '' fresh
  let clash : Set H := {h | h+k-l ∈ fresh ∧ h ∉ S ∧ B (mid h 0) V = 0}
  let down (h : H) := B (low h 0) W ≠ 0
  let root (h : H) := if down h then low h 0 else high h 0
  let far (h : H) := if down h then point (-2) (h-k-l) (-b) else point 2 (h+k+l) b
  let roots := root '' clash
  let holes := far '' clash
  have hP (h : H) (x : ZMod p) : high h x ∈ P ↔ h+k-l ∈ fresh ∧ x = b := by
    constructor
    · rintro ⟨t,ht,he⟩
      have hh : t+l = h+k := congrArg Prod.snd he
      have ht' : t = h+k-l := eq_sub_of_add_eq hh
      exact ⟨ht' ▸ ht,(congrArg (fun z : Grid p × H => z.1.1) he).symm⟩
    · rintro ⟨hh,rfl⟩
      exact ⟨h+k-l,hh,by simp [partner,high]⟩
  have hRootLow (h : H) (x : ZMod p) : low h x ∈ roots ↔ h ∈ clash ∧ down h ∧ x = 0 := by
    constructor
    · rintro ⟨t,ht,he⟩
      by_cases hd : down t
      · rw [show root t = low t 0 from if_pos hd] at he
        have hh : t = h := sub_left_injective (congrArg Prod.snd he)
        subst t
        exact ⟨ht,hd,(congrArg (fun z : Grid p × H => z.1.1) he).symm⟩
      · rw [show root t = high t 0 from if_neg hd] at he
        exact (hRows (congrArg (fun z : Grid p × H => z.1.2) he).symm).elim
    · rintro ⟨hh,hd,rfl⟩
      exact ⟨h,hh,if_pos hd⟩
  have hRootHigh (h : H) (x : ZMod p) : high h x ∈ roots ↔ h ∈ clash ∧ ¬ down h ∧ x = 0 := by
    constructor
    · rintro ⟨t,ht,he⟩
      by_cases hd : down t
      · rw [show root t = low t 0 from if_pos hd] at he
        exact (hRows (congrArg (fun z : Grid p × H => z.1.2) he)).elim
      · rw [show root t = high t 0 from if_neg hd] at he
        have hh : t = h := add_right_cancel (congrArg Prod.snd he)
        subst t
        exact ⟨ht,hd,(congrArg (fun z : Grid p × H => z.1.1) he).symm⟩
    · rintro ⟨hh,hd,rfl⟩
      exact ⟨h,hh,if_neg hd⟩
  let Z : Set (Grid p × H) := {x | x.1.2 ≠ 0 ∧ x.1.2 ≠ -1 ∧ x.1.2 ≠ 1}
  have farRow (h : H) : far h ∈ Z := by
    by_cases hd : down h
    · rw [show far h = point (-2) (h-k-l) (-b) from if_pos hd]
      exact ⟨hNegTwo,hNegTwoNeg,hNegTwoOne⟩
    · rw [show far h = point 2 (h+k+l) b from if_neg hd]
      exact ⟨hTwo,hTwoNeg,hTwoOne⟩
  have rootRow (h : H) : (root h).1.2 = -1 ∨ (root h).1.2 = 1 := by
    by_cases hd : down h
    · exact Or.inl (congrArg (fun z : Grid p × H => z.1.2) (if_pos hd))
    · exact Or.inr (congrArg (fun z : Grid p × H => z.1.2) (if_neg hd))
  have rootZero (h : H) : (root h).1.1 = 0 := by
    by_cases hd : down h <;> simp [root,hd,low,high,point]
  have rootInj : Function.Injective root := by
    intro h t he
    by_cases hd : down h <;> by_cases td : down t
    · have hs : h-k = t-k := by simpa [root,hd,td,low,point] using congrArg Prod.snd he
      exact sub_left_injective hs
    · apply (hRows _).elim
      simpa [root,hd,td,low,high,point] using congrArg (fun z : Grid p × H => z.1.2) he
    · apply (hRows _).elim
      simpa [root,hd,td,low,high,point] using (congrArg (fun z : Grid p × H => z.1.2) he).symm
    · have hs : h+k = t+k := by simpa [root,hd,td,high,point] using congrArg Prod.snd he
      exact add_right_cancel hs
  have farInj (h t : H) (hy : (far h).1.2 = (far t).1.2) (hs : (far h).2 = (far t).2) : h = t := by
    by_cases hd : down h <;> by_cases td : down t
    · have he : h-k-l = t-k-l := by simpa [far,hd,td,point] using hs
      exact sub_left_injective (sub_left_injective he)
    · exact (hOpp (by simpa [far,hd,td,point] using hy)).elim
    · exact (hOpp (by simpa [far,hd,td,point] using hy.symm)).elim
    · have he : h+k+l = t+k+l := by simpa [far,hd,td,point] using hs
      exact add_right_cancel (add_right_cancel he)
  have oneHole (x : Grid p × H) (hx : x ∈ holes) (y : Grid p × H) (hy : y ∈ holes)
      (hRow : x.1.2 = y.1.2) (hSpectator : x.2 = y.2) : x = y := by
    obtain ⟨s,_,rfl⟩ := hx
    obtain ⟨t,_,rfl⟩ := hy
    exact congrArg far (farInj s t hRow hSpectator)
  have hNewEdge (h : H) (hh : h ∈ fresh) : R (source h) (partner h) :=
    ⟨W,hW,hh.2.2,by simp [source,mid,partner,point,W]⟩
  have hBorrowEdge (h : H) : R (root h) (far h) := by
    by_cases hd : down h
    · rw [show root h = low h 0 from if_pos hd, show far h = point (-2) (h-k-l) (-b) from if_pos hd]
      exact ⟨-W,negQ _ hW,by simpa only [map_neg,neg_ne_zero] using hd,
        by simp [low,point,W,sub_eq_add_neg]; norm_num⟩
    · rw [show root h = high h 0 from if_neg hd, show far h = point 2 (h+k+l) b from if_neg hd]
      have ht : B (high h 0) W ≠ 0 := (testW h).resolve_left hd
      exact ⟨W,hW,ht,by simp [high,point,W]; norm_num⟩
  have hNew : HasCover R (A ∪ P) := by
    apply HasCover.of_swap_images R fresh source partner
      (fun _ _ he => congrArg Prod.snd he) (fun _ _ _ _ he => add_right_cancel (congrArg Prod.snd he))
    · apply Set.disjoint_left.mpr
      rintro x ⟨s,_,rfl⟩ ⟨t,_,he⟩
      exact hOne (congrArg (fun z : Grid p × H => z.1.2) he)
    · exact hNewEdge
    · exact fun h hh => symm (hNewEdge h hh)
  have hBorrow : HasCover R (roots ∪ holes) := by
    apply HasCover.of_swap_images R clash root far rootInj
      (fun h _ t _ he => farInj h t (congrArg (fun z : Grid p × H => z.1.2) he) (congrArg Prod.snd he))
    · apply Set.disjoint_left.mpr
      rintro x ⟨s,_,rfl⟩ ⟨t,_,he⟩
      rcases rootRow s with hs | hs
      · exact (farRow t).2.1 ((congrArg (fun z : Grid p × H => z.1.2) he).trans hs)
      · exact (farRow t).2.2 ((congrArg (fun z : Grid p × H => z.1.2) he).trans hs)
    · exact fun h _ => hBorrowEdge h
    · exact fun h _ => symm (hBorrowEdge h)
  let kept (h : H) : Set (ZMod p) := {x | h ∉ S ∧ B (mid h x) V ≠ 0}
  let lower (h : H) : Set (ZMod p) := {x | low h x ∉ roots}
  let upper (h : H) : Set (ZMod p) := {x | high h x ∉ P ∧ high h x ∉ roots}
  let rows (h : H) : Set (Grid p × H) :=
    mid h '' kept h ∪ low h '' lower h ∪ high h '' upper h
  have coverRows (h : H) : HasCover R (rows h) := by
    have hEmpty (hs : h ∈ S) : kept h = ∅ := by ext x; simp [kept,hs]
    have hFull (hs : h ∉ S) (hv : ∀ x, B (mid h x) V ≠ 0) : kept h = Set.univ := by
      ext x
      simp [kept,hs,hv]
    have hPunctured (hs : h ∉ S) (hv : ∀ x, B (mid h x) V = 0 ↔ x = 0) :
        kept h = {x | x ≠ 0} := by
      ext x
      exact ⟨fun hx => (not_congr (hv x)).mp hx.2, fun hx => ⟨hs,(not_congr (hv x)).mpr hx⟩⟩
    have joinL (x : ZMod p) (hx : x ∈ kept h) : R (mid h x) (low h x) :=
      ⟨-V,negQ _ hV,by simpa only [map_neg,neg_ne_zero] using hx.2,
        by simp [mid,low,point,V,sub_eq_add_neg]⟩
    have joinH (x : ZMod p) (hx : x ∈ kept h) : R (mid h x) (high h x) :=
      ⟨V,hV,hx.2,by simp [mid,high,point,V]⟩
    have hSepML : Disjoint (mid h '' Set.univ) (low h '' Set.univ) := hSep _ _ _ _ hNegOne.symm
    have hSepMH : Disjoint (mid h '' Set.univ) (high h '' Set.univ) := hSep _ _ _ _ hOne.symm
    have hSepLH : Disjoint (low h '' Set.univ) (high h '' Set.univ) := hSep _ _ _ _ hRows
    change HasCover R (mid h '' kept h ∪ low h '' lower h ∪ high h '' upper h)
    by_cases hc : h ∈ clash
    · have hv : ∀ x, B (mid h x) V = 0 ↔ x = 0 :=
        (testV h).resolve_left (fun hFull => hFull 0 hc.2.2)
      have hKept := hPunctured hc.2.1 hv
      have jL (x : ZMod p) (hx : x ≠ 0) : R (mid h x) (low h x) :=
        joinL x (hKept.symm ▸ hx)
      have jH (x : ZMod p) (hx : x ≠ 0) : R (mid h x) (high h x) :=
        joinH x (hKept.symm ▸ hx)
      have hf : h+k-l ∈ fresh := hc.1
      by_cases hd : down h
      · have hLow : lower h = {x | x ≠ 0} := by
          ext x
          simp [lower,hRootLow,hc,hd]
        have hHigh : upper h = {x | x ≠ b} := by
          ext x
          simp [upper,hP,hRootHigh,hf,hd]
        rw [hKept,hLow,hHigh]
        exact cover_leaf_rows_with_lower_root pOdd R symm (mid h) (low h) (high h)
          (hInj _ _) (hInj _ _) (hInj _ _) hSepML hSepMH hSepLH (hStep _ _ hOne) 0 b jL
      · have hLow : lower h = Set.univ := by
          ext x
          simp [lower,hRootLow,hd]
        have hHigh : upper h = {x | x ≠ 0 ∧ x ≠ b} := by
          ext x
          simp [upper,hP,hRootHigh,hc,hf,hd,and_comm]
        rw [hKept,hLow,hHigh]
        exact cover_leaf_rows_with_upper_root pOdd R symm (mid h) (low h) (high h)
          (hInj _ _) (hInj _ _) (hInj _ _) hSepML hSepMH hSepLH (hStep _ _ hNegOne) 0 b hb (jL b hb) jH
    · have hLow : lower h = Set.univ := by
        ext x
        simp [lower,hRootLow,hc]
      rw [hLow]
      by_cases hf : h+k-l ∈ fresh
      · have hHigh : upper h = {x | x ≠ b} := by
          ext x
          simp [upper,hP,hRootHigh,hc,hf]
        rw [hHigh]
        have hShape : kept h = ∅ ∨ kept h = Set.univ ∨ kept h = {x | x ≠ b} := by
          by_cases hs : h ∈ S
          · exact Or.inl (hEmpty hs)
          · obtain hv | hv := testV h
            · exact Or.inr (Or.inl (hFull hs hv))
            · exact (hc ⟨hf,hs,(hv 0).mpr rfl⟩).elim
        exact cover_leaf_rows_with_upper_hole pOdd R symm (mid h) (low h) (high h)
          (hInj _ _) (hInj _ _) (hInj _ _) hSepML hSepMH hSepLH
          (hStep _ _ hNegOne) (hStep _ _ hOne) b (kept h) hShape joinL joinH
      · have hHigh : upper h = Set.univ := by
          ext x
          simp [upper,hP,hRootHigh,hc,hf]
        rw [hHigh]
        have hShape : kept h = ∅ ∨ kept h = Set.univ ∨ ∃ a, kept h = {x | x ≠ a} := by
          by_cases hs : h ∈ S
          · exact Or.inl (hEmpty hs)
          · obtain hv | hv := testV h
            · exact Or.inr (Or.inl (hFull hs hv))
            · exact Or.inr (Or.inr ⟨0,hPunctured hs hv⟩)
        exact cover_leaf_rows pOdd (by omega) R symm (mid h) (low h) (high h)
          (hInj _ _) (hInj _ _) (hInj _ _) hSepML hSepMH hSepLH
          (hStep _ _ hNegOne) (hStep _ _ hOne) (kept h) hShape joinL joinH
  let slotOf (x : Grid p × H) : H :=
    x.2 + (if x.1.2 = -1 then k else if x.1.2 = 1 then -k else 0)
  have identify (h : H) (x : Grid p × H) (hx : x ∈ rows h) : slotOf x = h := by
    rcases hx with (⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩) | ⟨a,ha,rfl⟩
    · simp [slotOf,mid,point,hNegOne.symm]
    · simp [slotOf,low,point]
    · simp [slotOf,high,point,hRows.symm]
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
  let blocked := holes ∪ avoided
  have avoidZ : avoided ⊆ Z := by
    intro x hx
    have he := avoidRows x hx
    exact ⟨he.1,he.2.1,he.2.2.1⟩
  have holeAvoid (x : Grid p × H) (hx : x ∈ holes) (y : Grid p × H) (hy : y ∈ avoided)
      (hRow : x.1.2 = y.1.2) (hSpec : x.2 = y.2) : False := by
    obtain ⟨h,hc,rfl⟩ := hx
    by_cases hd : down h
    · rw [show far h = point (-2) (h-k-l) (-b) from if_pos hd] at hRow hSpec
      have hs : y.2+k+l = h := by
        change h-k-l = y.2 at hSpec
        rw [← hSpec]
        abel
      have ready := (avoidRows y hy).2.2.2.1 hRow.symm
      change B (mid (y.2+k+l) 0) V ≠ 0 ∨ B (low (y.2+k+l) 0) W = 0 at ready
      rw [hs] at ready
      exact ready.elim (fun he => he hc.2.2) hd
    · rw [show far h = point 2 (h+k+l) b from if_neg hd] at hRow hSpec
      have hs : y.2-k-l = h := by
        change h+k+l = y.2 at hSpec
        rw [← hSpec]
        abel
      have ready := (avoidRows y hy).2.2.2.2 hRow.symm
      change B (mid (y.2-k-l) 0) V ≠ 0 ∨ down (y.2-k-l) at ready
      rw [hs] at ready
      exact ready.elim (fun he => he hc.2.2) hd
  have blockedUnique (x : Grid p × H) (hx : x ∈ blocked) (y : Grid p × H) (hy : y ∈ blocked)
      (hRow : x.1.2 = y.1.2) (hS : x.2 = y.2) : x = y := by
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact oneHole x hx y hy hRow hS
    · exact (holeAvoid x hx y hy hRow hS).elim
    · exact (holeAvoid y hy x hx hRow.symm hS.symm).elim
    · exact avoidUnique x hx y hy hRow hS
  have hZ : HasCover R (Z \ blocked) := by
    let J := {w : ZMod p × H // w.1 ≠ 0 ∧ w.1 ≠ -1 ∧ w.1 ≠ 1}
    let row (w : J) : Set (Grid p × H) :=
      point w.1.1 w.1.2 '' {x | point w.1.1 w.1.2 x ∉ blocked}
    have hSet : (⋃ w,row w) = Z \ blocked := by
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
      by_cases h : ∃ a,f a ∈ blocked
      · obtain ⟨a,ha⟩ := h
        have hOnly : {x | f x ∉ blocked} = {x | x ≠ a} := by
          ext x
          constructor
          · intro hx he
            exact hx (he.symm ▸ ha)
          · intro hx hh
            exact hx (hInj _ _ (blockedUnique _ hh _ ha rfl rfl))
        change HasCover R (f '' {x | f x ∉ blocked})
        rw [hOnly]
        exact (unit_cycle_single_hole pOdd a).image f (hInj _ _) (hStep _ _ w.2.1)
      · have hAll : {x | f x ∉ blocked} = Set.univ := by
          ext x
          exact ⟨fun _ => Set.mem_univ _,fun _ hn => h ⟨x,hn⟩⟩
        change HasCover R (f '' {x | f x ∉ blocked})
        rw [hAll]
        exact cover_unit_cycle.image f (hInj _ _) (hStep _ _ w.2.1)
    · intro s t hn
      apply Set.disjoint_left.mpr
      rintro _ ⟨a,_,rfl⟩ ⟨b,_,he⟩
      exact hn (Subtype.ext (congrArg (fun x : Grid p × H => (x.1.2,x.2)) he).symm)
  have aData (x : Grid p × H) (hx : x ∈ A) :
      x.1.2 = 0 ∧ x.2 ∉ S ∧ B x V = 0 ∧ B x W ≠ 0 := by
    obtain ⟨h,hh,rfl⟩ := hx
    exact ⟨rfl,hh⟩
  have pData (x : Grid p × H) (hx : x ∈ P) : x.1.2 = 1 ∧ x.1.1 = b := by
    obtain ⟨h,hh,rfl⟩ := hx
    exact ⟨rfl,rfl⟩
  have rData (x : Grid p × H) (hx : x ∈ roots) :
      (x.1.2 = -1 ∨ x.1.2 = 1) ∧ x.1.1 = 0 := by
    obtain ⟨h,hh,rfl⟩ := hx
    exact ⟨rootRow h,rootZero h⟩
  have holeOutside : holes ⊆ Z := by
    rintro _ ⟨h,hh,rfl⟩
    exact farRow h
  have rootNonzero (x : Grid p × H) (hx : x ∈ roots) : x.1.2 ≠ 0 := by
    rcases (rData x hx).1 with he | he
    · rw [he]
      exact hNegOne
    · rw [he]
      exact hOne
  have middleActive (h : H) (x : ZMod p) :
      mid h x ∈ active B Q ↔ h ∈ S ∨ B (mid h x) V ≠ 0 ∨ B (mid h x) W ≠ 0 := by
    constructor
    · rintro ⟨q,hq,hn⟩
      rcases hq with ((ht | he | he) | he | he) | he | he
      · exact Or.inl ⟨q.2,⟨q,ht,rfl⟩,fun hz => hn ((tailTest _ _ _ ht).trans hz)⟩
      · exact Or.inr (Or.inl (he ▸ hn))
      · right
        left
        simpa only [he,map_neg,neg_ne_zero] using hn
      · exact (hn (he.symm ▸ zeroU x h)).elim
      · have hz : B (mid h x) q = 0 := by rw [he,map_neg,zeroU,neg_zero]
        exact (hn hz).elim
      · exact Or.inr (Or.inr (he ▸ hn))
      · right
        right
        simpa only [he,map_neg,neg_ne_zero] using hn
    · rintro (hs | hv | hw)
      · obtain ⟨_,⟨q,hq,rfl⟩,hn⟩ := hs
        exact ⟨q,hTail q hq,fun he => hn ((tailTest _ _ _ hq).symm.trans he)⟩
      · exact ⟨V,hV,hv⟩
      · exact ⟨W,hW,hw⟩
  have nonzeroActive (x : Grid p × H) (hx : x.1.2 ≠ 0) : x ∈ active B Q :=
    ⟨U,hU,testU x.1.1 x.1.2 x.2 hx⟩
  let Main := (Y ∪ N) ∪ (Z \ holes)
  let New := A ∪ P
  let Borrowed := roots ∪ holes
  have hWhole : active B Q = (Main ∪ New) ∪ Borrowed := by
    ext x
    constructor
    · intro hx
      by_cases hz : x.1.2 = 0
      · have hm : mid x.2 x.1.1 = x := Prod.ext (Prod.ext rfl hz.symm) rfl
        have hh := (middleActive x.2 x.1.1).mp (hm.symm ▸ hx)
        by_cases hs : x.2 ∈ S
        · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hz,hs⟩)))
        · by_cases hv : B (mid x.2 x.1.1) V ≠ 0
          · exact Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr
              ⟨x.2,Or.inl (Or.inl ⟨x.1.1,⟨hs,hv⟩,hm⟩)⟩))))
          · have hw := (hh.resolve_left hs).resolve_left hv
            have hv0 : B (mid x.2 x.1.1) V = 0 := not_ne_iff.mp hv
            have hc : x.1.1 = 0 := by
              obtain hTest | hTest := testV x.2
              · exact (hTest _ hv0).elim
              · exact (hTest _).mp hv0
            have hf : x.2 ∈ fresh :=
              ⟨hs,by simpa only [hc] using hv0,by simpa only [hc] using hw⟩
            exact Or.inl (Or.inr (Or.inl ⟨x.2,hf,by simpa only [source,hc] using hm⟩))
      · by_cases hl : x.1.2 = -1
        · by_cases hr : x ∈ roots
          · exact Or.inr (Or.inl hr)
          · have he : low (x.2+k) x.1.1 = x :=
              Prod.ext (Prod.ext rfl hl.symm) (by simp [low,point])
            exact Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr
              ⟨x.2+k,Or.inl (Or.inr ⟨x.1.1,fun h => hr (he ▸ h),he⟩)⟩))))
        · by_cases hu : x.1.2 = 1
          · by_cases hp : x ∈ P
            · exact Or.inl (Or.inr (Or.inr hp))
            · by_cases hr : x ∈ roots
              · exact Or.inr (Or.inl hr)
              · have he : high (x.2-k) x.1.1 = x :=
                  Prod.ext (Prod.ext rfl hu.symm) (by simp [high,point])
                exact Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr
                  ⟨x.2-k,Or.inr ⟨x.1.1,⟨fun h => hp (he ▸ h),fun h => hr (he ▸ h)⟩,he⟩⟩))))
          · by_cases hf : x ∈ holes
            · exact Or.inr (Or.inr hf)
            · exact Or.inl (Or.inl (Or.inr ⟨⟨hz,hl,hu⟩,hf⟩))
    · rintro ((((hy | hn) | hz) | ha | hp) | hr | hf)
      · have he : mid x.2 x.1.1 = x := Prod.ext (Prod.ext rfl hy.1.symm) rfl
        exact he ▸ (middleActive x.2 x.1.1).mpr (Or.inl hy.2)
      · obtain ⟨h,hh⟩ := Set.mem_iUnion.mp hn
        rcases hh with (⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩) | ⟨a,ha,rfl⟩
        · exact (middleActive h a).mpr (Or.inr (Or.inl ha.2))
        · exact nonzeroActive _ hNegOne
        · exact nonzeroActive _ hOne
      · exact nonzeroActive x hz.1.1
      · exact ⟨W,hW,(aData x ha).2.2.2⟩
      · exact nonzeroActive x (fun he => hOne ((pData x hp).1.symm.trans he))
      · exact nonzeroActive x (rootNonzero x hr)
      · exact nonzeroActive x (holeOutside hf).1
  have disYN : Disjoint Y N := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨h,hh⟩ := Set.mem_iUnion.mp hy
    rcases hh with (⟨a,ha,rfl⟩ | ⟨a,_,rfl⟩) | ⟨a,_,rfl⟩
    · exact ha.1 hx.2
    · exact hNegOne hx.1
    · exact hOne hx.1
  have disYZ : Disjoint Y Z := Set.disjoint_left.mpr (fun _ hx hy => hy.1 hx.1)
  have disNZ : Disjoint N Z := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨h,hh⟩ := Set.mem_iUnion.mp hx
    rcases hh with (⟨a,_,rfl⟩ | ⟨a,_,rfl⟩) | ⟨a,_,rfl⟩
    · exact hy.1 rfl
    · exact hy.2.1 rfl
    · exact hy.2.2 rfl
  let Remaining := (Y ∪ N) ∪ (Z \ blocked)
  have remainingSubset : Remaining ⊆ Main := by
    rintro x (hx | hx)
    · exact Or.inl hx
    · exact Or.inr ⟨hx.1,fun he => hx.2 (Or.inl he)⟩
  have hMain : HasCover R Remaining :=
    (hY.union hN disYN).union hZ
      ((Set.disjoint_union_left.mpr ⟨disYZ,disNZ⟩).mono_right Set.sdiff_subset)
  have disMainNew : Disjoint Main New := by
    apply Set.disjoint_left.mpr
    rintro x ((hy | hn) | hz) (ha | hp)
    · exact (aData x ha).2.1 hy.2
    · exact hOne ((pData x hp).1.symm.trans hy.1)
    · obtain ⟨h,hh⟩ := Set.mem_iUnion.mp hn
      rcases hh with (⟨a,ha',rfl⟩ | ⟨a,_,rfl⟩) | ⟨a,_,rfl⟩
      · exact ha'.2 (aData _ ha).2.2.1
      · exact hNegOne (aData _ ha).1
      · exact hOne (aData _ ha).1
    · obtain ⟨h,hh⟩ := Set.mem_iUnion.mp hn
      rcases hh with (⟨a,_,rfl⟩ | ⟨a,_,rfl⟩) | ⟨a,ha',rfl⟩
      · exact hOne (pData _ hp).1.symm
      · exact hRows (pData _ hp).1
      · exact ha'.1 hp
    · exact hz.1.1 (aData x ha).1
    · exact hz.1.2.2 (pData x hp).1
  have disMainBorrow : Disjoint Main Borrowed := by
    apply Set.disjoint_left.mpr
    rintro x ((hy | hn) | hz) (hr | hf)
    · exact rootNonzero x hr hy.1
    · exact (holeOutside hf).1 hy.1
    · obtain ⟨h,hh⟩ := Set.mem_iUnion.mp hn
      rcases hh with (⟨a,_,rfl⟩ | ⟨a,ha,rfl⟩) | ⟨a,ha,rfl⟩
      · exact rootNonzero _ hr rfl
      · exact ha hr
      · exact ha.2 hr
    · exact Set.disjoint_left.mp disNZ hn (holeOutside hf)
    · exact (rData x hr).1.elim hz.1.2.1 hz.1.2.2
    · exact hz.2 hf
  have disNewBorrow : Disjoint New Borrowed := by
    apply Set.disjoint_left.mpr
    rintro x (ha | hp) (hr | hf)
    · exact rootNonzero x hr (aData x ha).1
    · exact (holeOutside hf).1 (aData x ha).1
    · exact hb ((pData x hp).2.symm.trans (rData x hr).2)
    · exact (holeOutside hf).2.2 (pData x hp).1
  have noNear (x : Grid p × H) (hx : x ∈ Y ∪ N) : x ∉ avoided := by
    intro ha
    rcases hx with hy | hn
    · exact Set.disjoint_left.mp disYZ hy (avoidZ ha)
    · exact Set.disjoint_left.mp disNZ hn (avoidZ ha)
  have noNew (x : Grid p × H) (hx : x ∈ New) : x ∉ avoided := by
    intro ha
    rcases hx with hn | hp
    · exact (avoidRows x ha).1 (aData x hn).1
    · exact (avoidRows x ha).2.2.1 (pData x hp).1
  have noBorrowed (x : Grid p × H) (hx : x ∈ Borrowed) : x ∉ avoided := by
    intro ha
    rcases hx with hr | hf
    · exact (rData x hr).1.elim (avoidRows x ha).2.1 (avoidRows x ha).2.2.1
    · exact holeAvoid x hf x ha rfl rfl
  have hRestricted : active B Q \ avoided = (Remaining ∪ New) ∪ Borrowed := by
    ext x
    change (x ∈ active B Q ∧ x ∉ avoided) ↔ _
    rw [hWhole]
    constructor
    · rintro ⟨(((hx | hz) | hn) | hb),ha⟩
      · exact Or.inl (Or.inl (Or.inl hx))
      · exact Or.inl (Or.inl (Or.inr ⟨hz.1,fun hu => hu.elim hz.2 ha⟩))
      · exact Or.inl (Or.inr hn)
      · exact Or.inr hb
    · rintro (((hx | hz) | hn) | hb)
      · exact ⟨Or.inl (Or.inl (Or.inl hx)),noNear x hx⟩
      · exact ⟨Or.inl (Or.inl (Or.inr ⟨hz.1,fun he => hz.2 (Or.inl he)⟩)),
          fun he => hz.2 (Or.inr he)⟩
      · exact ⟨Or.inl (Or.inr hn),noNew x hn⟩
      · exact ⟨Or.inr hb,noBorrowed x hb⟩
  change HasCover R (active B Q \ avoided)
  rw [hRestricted]
  exact (hMain.union hNew (disMainNew.mono_left remainingSubset)).union hBorrow
    (Set.disjoint_union_left.mpr ⟨disMainBorrow.mono_left remainingSubset,disNewBorrow⟩)
theorem cover_grid_with_shifted_neighbor_avoiding {p : ℕ} [NeZero p]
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
    (avoided : Set (Grid p × H))
    (avoidRows : ∀ x ∈ avoided, x.1.2 ≠ 0 ∧ x.1.2 ≠ -1 ∧ x.1.2 ≠ 1 ∧ x.1.2 ≠ -2 ∧ x.1.2 ≠ 2)
    (avoidUnique : ∀ x ∈ avoided, ∀ y ∈ avoided, x.1.2 = y.1.2 → x.2 = y.2 → x = y) :
    HasCover (directionStep B (adjoinSigned ((b,1),l) (adjoinSigned ((1,0),0) (adjoinSigned ((0,1),k) T))))
      (active B (adjoinSigned ((b,1),l) (adjoinSigned ((1,0),0) (adjoinSigned ((0,1),k) T))) \ avoided) := by
  apply cover_grid_with_shifted_neighbor_avoiding_available pOdd pLarge B alt D k l b hb T negT lane
    tailTest zeroU testU testV testW tailCover avoided ?_ avoidUnique
  intro x hx
  obtain ⟨h0,hm,hp,hm2,hp2⟩ := avoidRows x hx
  exact ⟨h0,hm,hp,fun h => (hm2 h).elim,fun h => (hp2 h).elim⟩

theorem cover_grid_with_shifted_neighbor {p : ℕ} [NeZero p]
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
    (tailCover : HasCover (directionStep D (Prod.snd '' T)) (active D (Prod.snd '' T))) :
    HasCover (directionStep B (adjoinSigned ((b,1),l) (adjoinSigned ((1,0),0) (adjoinSigned ((0,1),k) T))))
      (active B (adjoinSigned ((b,1),l) (adjoinSigned ((1,0),0) (adjoinSigned ((0,1),k) T)))) := by
  simpa only [Set.sdiff_empty] using cover_grid_with_shifted_neighbor_avoiding pOdd pLarge
    B alt D k l b hb T negT lane tailTest zeroU testU testV testW tailCover ∅ (by simp) (by simp)
end NonorthogonalSums

#print axioms NonorthogonalSums.cover_grid_with_shifted_neighbor
#print axioms NonorthogonalSums.cover_grid_with_shifted_neighbor_avoiding
#print axioms NonorthogonalSums.cover_grid_with_shifted_neighbor_avoiding_available
