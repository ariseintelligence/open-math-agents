import ThreeRowRegions
import StarLane

namespace NonorthogonalSums

set_option maxHeartbeats 4200000 in
/-- When both transverse shifts preserve the spectator tests, partition the
ternary grid by those tests. The only exceptional regions use the weighted
three-row construction. -/
theorem cover_ternary_grid_with_stationary_neighbor {H C : Type*}
    [AddCommGroup H] [Finite H] [AddCommGroup C]
    (B : Pairing (Grid 3 × H) (ZMod 3 × C)) (alt : ∀ x, B x x = 0)
    (D : Pairing H (ZMod 3 × C))
    (k l : H) (b : ZMod 3) (hb : b ≠ 0)
    (φ : ZMod 3 →+ ZMod 3) (hφ : Function.Injective φ)
    (vTest wTest : H →+ C) (offset : H →+ ZMod 3)
    (hk : vTest k = 0 ∧ wTest k = 0 ∧ offset k = 0)
    (hl : vTest l = 0 ∧ wTest l = 0 ∧ offset l = 0)
    (T : Set (Grid 3 × H)) (negT : ∀ q ∈ T, -q ∈ T)
    (lane : ∀ q ∈ T, q.1.2 = 0)
    (tailTest : ∀ x h q, q ∈ T → B ((x,0),h) q = D h q.2)
    (zeroU : ∀ x h, B ((x,0),h) ((1,0),0) = 0)
    (testU : ∀ x y h, y ≠ 0 → B ((x,y),h) ((1,0),0) ≠ 0)
    (vProbe : ∀ x h, B ((x,0),h) ((0,1),k) = (φ x,vTest h))
    (wProbe : ∀ x h, B ((x,0),h) ((b,1),l) = (φ x + offset h,wTest h))
    (tailCover : HasCover (directionStep D (Prod.snd '' T)) (active D (Prod.snd '' T))) :
    HasCover (directionStep B (adjoinSigned ((b,1),l) (adjoinSigned ((1,0),0) (adjoinSigned ((0,1),k) T))))
      (active B (adjoinSigned ((b,1),l) (adjoinSigned ((1,0),0) (adjoinSigned ((0,1),k) T)))) := by
  classical
  let U : Grid 3 × H := ((1,0),0)
  let V : Grid 3 × H := ((0,1),k)
  let W : Grid 3 × H := ((b,1),l)
  let Q := adjoinSigned W (adjoinSigned U (adjoinSigned V T))
  let R := directionStep B Q
  let S := active D (Prod.snd '' T)
  let point (y : ZMod 3) (h : H) (x : ZMod 3) : Grid 3 × H := ((x,y),h)
  let mid (h : H) := point 0 h
  have negQ : ∀ q ∈ Q, -q ∈ Q :=
    adjoinSigned_neg _ _ (adjoinSigned_neg _ _ (adjoinSigned_neg _ _ negT))
  have symm : ∀ ⦃x y⦄, R x y → R y x := fun _ _ he => directionStep_symm alt negQ he
  have hU : U ∈ Q := Or.inl (Or.inr (Or.inl rfl))
  have hV : V ∈ Q := Or.inl (Or.inl (Or.inr (Or.inl rfl)))
  have hW : W ∈ Q := Or.inr (Or.inl rfl)
  have hTail (q : Grid 3 × H) (hq : q ∈ T) : q ∈ Q := Or.inl (Or.inl (Or.inl hq))
  have horizontal (x z y : ZMod 3) (h : H) (hx : x ≠ z) (hy : y ≠ 0) :
      R (point y h x) (point y h z) := by
    rcases zmod_three_cases (z-x) with he | he | he
    · exact (hx (sub_eq_zero.mp he).symm).elim
    · refine ⟨-U,negQ _ hU,by simpa only [map_neg,neg_ne_zero] using testU x y h hy,?_⟩
      have hh : z = x+(-1) := by linear_combination he
      simp [point,U,hh]
    · refine ⟨U,hU,testU x y h hy,?_⟩
      have hh : z = x+1 := by linear_combination he
      simp [point,U,hh]
  have traverse (c : ZMod 3) (a h : H) (q : Grid 3 × H) (hq : q = ((c,1),a)) (hQ : q ∈ Q)
      (x : ZMod 3) (hx : B (mid h x) q ≠ 0) :
      R (mid h x) (point (-1) (h-a) (x-c)) ∧ R (mid h x) (point 1 (h+a) (x+c)) := by
    subst q
    exact ⟨⟨-((c,1),a),negQ _ hQ,by simpa only [map_neg,neg_ne_zero] using hx,
      by simp [mid,point,sub_eq_add_neg]⟩,⟨((c,1),a),hQ,hx,by simp [mid,point]⟩⟩
  have mapNonzero (x : ZMod 3) (hx : x ≠ 0) : φ x ≠ 0 :=
    fun he => hx (hφ (he.trans (map_zero φ).symm))
  have vNonzero (x : ZMod 3) (h : H) (hx : x ≠ 0) : B (mid h x) V ≠ 0 := by
    intro hz
    rw [vProbe] at hz
    exact mapNonzero x hx (congrArg Prod.fst hz)
  have vFull (x : ZMod 3) (h : H) (hx : vTest h ≠ 0) : B (mid h x) V ≠ 0 := by
    intro hz
    rw [vProbe] at hz
    exact hx (congrArg Prod.snd hz)
  have wFull (x : ZMod 3) (h : H) (hx : wTest h ≠ 0) : B (mid h x) W ≠ 0 := by
    intro hz
    rw [wProbe] at hz
    exact hx (congrArg Prod.snd hz)
  have wPositive (x : ZMod 3) (h : H) (hOff : offset h = φ b) (hx : x+b ≠ 0) :
      B (mid h x) W ≠ 0 := by
    intro hz
    rw [wProbe] at hz
    apply mapNonzero (x+b) hx
    rw [map_add,← hOff]
    exact congrArg Prod.fst hz
  let key (h : H) : C × ZMod 3 × C := (vTest h,offset h,wTest h)
  let J (c : C × ZMod 3 × C) : Set H := {h | key h = c}
  have memK (c : C × ZMod 3 × C) (h : H) : h+k ∈ J c ↔ h ∈ J c := by
    simp [J,key,map_add,hk.1,hk.2.1,hk.2.2]
  have memL (c : C × ZMod 3 × C) (h : H) : h+l ∈ J c ↔ h ∈ J c := by
    simp [J,key,map_add,hl.1,hl.2.1,hl.2.2]
  have keyNeg (h : H) : key (-h) = -(key h) := by simp [key,map_neg]
  have labelV (c : C × ZMod 3 × C) (h : H) (hh : h ∈ J c) : vTest h = c.1 :=
    congrArg Prod.fst hh
  have labelW (c : C × ZMod 3 × C) (h : H) (hh : h ∈ J c) : wTest h = c.2.2 :=
    congrArg (fun t : C × ZMod 3 × C => t.2.2) hh
  have labelOffset (c : C × ZMod 3 × C) (h : H) (hh : h ∈ J c) : offset h = c.2.1 :=
    congrArg (fun t : C × ZMod 3 × C => t.2.1) hh
  let kept (h : H) : Set (ZMod 3) :=
    {x | h ∉ S ∧ (B (mid h x) V ≠ 0 ∨ B (mid h x) W ≠ 0)}
  let region (c : C × ZMod 3 × C) : Set (Grid 3 × H) :=
    {x | x.2 ∈ J c ∧ (x.1.2 ≠ 0 ∨ x.1.1 ∈ kept x.2)}
  have emptyKept (h : H) (hs : h ∈ S) : kept h = ∅ := by ext x; simp [kept,hs]
  have fullKept (h : H) (hs : h ∉ S)
      (detect : ∀ x, B (mid h x) V ≠ 0 ∨ B (mid h x) W ≠ 0) :
      kept h = Set.univ :=
    Set.eq_univ_of_forall (fun x => ⟨hs,detect x⟩)
  have fullShape (h : H) (detect : ∀ x, B (mid h x) V ≠ 0 ∨ B (mid h x) W ≠ 0) :
      kept h = ∅ ∨ kept h = Set.univ ∨ ∃ a, kept h = {x | x ≠ a} := by
    by_cases hs : h ∈ S
    · exact Or.inl (emptyKept h hs)
    · exact Or.inr (Or.inl (fullKept h hs detect))
  have Sneg (h : H) : -h ∈ S ↔ h ∈ S := by
    change (∃ q ∈ Prod.snd '' T, D (-h) q ≠ 0) ↔ _
    constructor <;> rintro ⟨q,hq,he⟩ <;>
      exact ⟨q,hq,by simpa only [map_neg,AddMonoidHom.neg_apply,neg_ne_zero] using he⟩
  have keptNeg (x : ZMod 3) (h : H) : -x ∈ kept (-h) ↔ x ∈ kept h := by
    have hm : mid (-h) (-x) = -(mid h x) := by simp [mid,point]
    simp only [kept,Set.mem_ofPred_eq,Sneg,hm,map_neg,AddMonoidHom.neg_apply,neg_ne_zero]
  have regionNeg (c : C × ZMod 3 × C) (x : Grid 3 × H) : -x ∈ region (-c) ↔ x ∈ region c := by
    change (key (-x.2) = -c ∧ (-x.1.2 ≠ 0 ∨ -x.1.1 ∈ kept (-x.2))) ↔ _
    rw [keyNeg,neg_inj,neg_ne_zero,keptNeg]
    rfl
  have relNeg (x y : Grid 3 × H) (hr : R x y) : R (-x) (-y) := by
    obtain ⟨q,hq,hn,he⟩ := hr
    exact ⟨-q,negQ _ hq,by simpa only [map_neg,AddMonoidHom.neg_apply,neg_neg] using hn,
      by rw [he,neg_add]⟩
  let cPos : C × ZMod 3 × C := (0,φ b,0)
  have positive : HasCover R (region cPos) := by
    have detect (h : H) (hh : h ∈ J cPos) (x : ZMod 3) :
        B (mid h x) V ≠ 0 ∨ B (mid h x) W ≠ 0 := by
      by_cases hx : x = 0
      · subst x
        exact Or.inr (wPositive 0 h (labelOffset _ _ hh) (by simpa using hb))
      · exact Or.inl (vNonzero x h hx)
    have hSet : region cPos = {x | x.2 ∈ J cPos ∧ (x.1.2 ≠ 0 ∨
        x.2 ∈ {h | h ∉ S})} := by
      ext x
      constructor
      · rintro ⟨hh,hOff | hm⟩
        · exact ⟨hh,Or.inl hOff⟩
        · exact ⟨hh,Or.inr hm.1⟩
      · rintro ⟨hh,hOff | hm⟩
        · exact ⟨hh,Or.inl hOff⟩
        · exact ⟨hh,Or.inr ⟨hm,detect _ hh _⟩⟩
    rw [hSet]
    apply cover_three_shifted_rows R symm (J cPos) {h | h ∉ S} k l b hb
      (memK cPos) (memL cPos) horizontal
    · intro x h hx hh
      have he := traverse 0 k h V rfl hV x (vNonzero x h hx)
      exact ⟨by simpa [mid,point] using he.2,by simpa [mid,point] using he.1⟩
    · intro x h hx hh
      have he := traverse b l h W rfl hW x (wPositive x h (labelOffset _ _ hh) hx)
      exact ⟨he.2,he.1⟩
  have negative : HasCover R (region (-cPos)) := by
    have hSet : Neg.neg '' region cPos = region (-cPos) := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact (regionNeg cPos y).mpr hy
      · intro hx
        exact ⟨-x,(regionNeg cPos (-x)).mp (by simpa only [neg_neg] using hx),neg_neg x⟩
    rw [← hSet]
    exact positive.image Neg.neg neg_injective relNeg
  have coverRegion (c : C × ZMod 3 × C) : HasCover R (region c) := by
    rcases c with ⟨ν,β,η⟩
    by_cases hν : ν = 0
    · by_cases hη : η = 0
      · by_cases hβ : β = 0
        · have hPunctured (h : H) (hh : h ∈ J (ν,β,η)) (x : ZMod 3) :
              (B (mid h x) V ≠ 0 ∨ B (mid h x) W ≠ 0) ↔ x ≠ 0 := by
            have hv0 : vTest h = 0 := (labelV _ _ hh).trans hν
            have hw0 : wTest h = 0 := (labelW _ _ hh).trans hη
            have ha0 : offset h = 0 := (labelOffset _ _ hh).trans hβ
            constructor
            · rintro (hv | hw) rfl
              · apply hv
                rw [vProbe,map_zero,hv0]
                rfl
              · apply hw
                rw [wProbe,map_zero,ha0,hw0,zero_add]
                rfl
            · exact fun hx => Or.inl (vNonzero x h hx)
          apply cover_regular_three_rows R symm (J (ν,β,η)) k 0 (memK _) horizontal kept
          · intro h hh
            by_cases hs : h ∈ S
            · exact Or.inl (emptyKept h hs)
            · right
              right
              refine ⟨0,?_⟩
              ext x
              simp [kept,hs,hPunctured h hh]
          · intro h hh x hx
            have hv := vNonzero x h ((hPunctured h hh x).mp hx.2)
            simpa [mid,point] using traverse 0 k h V rfl hV x hv
        · have hSign : β = φ b ∨ β = -(φ b) := by
            rcases zmod_three_cases β with h | h | h
            · exact (hβ h).elim
            all_goals
              rcases zmod_three_cases (φ b) with h' | h' | h'
              · exact (mapNonzero b hb h').elim
              · simp [h,h']
              · simp [h,h']
          rcases hSign with he | he
          · simpa only [hν,hη,he,cPos] using positive
          · simpa only [hν,hη,he,cPos,Prod.neg_mk,neg_zero] using negative
      · have hFull (h : H) (hh : h ∈ J (ν,β,η)) (x : ZMod 3) : B (mid h x) W ≠ 0 :=
          wFull x h (fun he => hη ((labelW _ _ hh).symm.trans he))
        apply cover_regular_three_rows R symm (J (ν,β,η)) l b (memL _) horizontal kept
        · exact fun h hh => fullShape h (fun x => Or.inr (hFull h hh x))
        · exact fun h hh x _ => traverse b l h W rfl hW x (hFull h hh x)
    · have hFull (h : H) (hh : h ∈ J (ν,β,η)) (x : ZMod 3) : B (mid h x) V ≠ 0 :=
        vFull x h (fun he => hν ((labelV _ _ hh).symm.trans he))
      apply cover_regular_three_rows R symm (J (ν,β,η)) k 0 (memK _) horizontal kept
      · exact fun h hh => fullShape h (fun x => Or.inl (hFull h hh x))
      · intro h hh x _
        simpa [mid,point] using traverse 0 k h V rfl hV x (hFull h hh x)
  have coverAll : HasCover R (⋃ c,region c) := by
    apply HasCover.iUnion_of_disjoint (S := region) coverRegion
    intro c e hne
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hne (hx.1.symm.trans hy.1)
  have middleActive (h : H) (x : ZMod 3) :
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
  have nonzeroActive (x : Grid 3 × H) (hx : x.1.2 ≠ 0) : x ∈ active B Q :=
    ⟨U,hU,testU x.1.1 x.1.2 x.2 hx⟩
  let Y : Set (Grid 3 × H) := {x | x.1.2 = 0 ∧ x.2 ∈ S}
  have hY : HasCover R Y := by
    obtain ⟨f,hm,hi,hs⟩ := tailCover
    have hDir (z : H) (hz : z ∈ S) : ∃ q ∈ T,D z q.2 ≠ 0 ∧ f z = z+q.2 := by
      obtain ⟨v,⟨q,hq,rfl⟩,hn,hf⟩ := hs z hz
      exact ⟨q,hq,hn,hf⟩
    let move (z : H) : Grid 3 × H := if hz : z ∈ S then Classical.choose (hDir z hz) else 0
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
  have hWhole : active B Q = Y ∪ (⋃ c,region c) := by
    ext x
    constructor
    · intro hx
      by_cases hy : x.1.2 = 0
      · by_cases hs : x.2 ∈ S
        · exact Or.inl ⟨hy,hs⟩
        · have he : mid x.2 x.1.1 = x := Prod.ext (Prod.ext rfl hy.symm) rfl
          have hd := ((middleActive x.2 x.1.1).mp (he.symm ▸ hx)).resolve_left hs
          exact Or.inr (Set.mem_iUnion.mpr ⟨key x.2,rfl,Or.inr ⟨hs,hd⟩⟩)
      · exact Or.inr (Set.mem_iUnion.mpr ⟨key x.2,rfl,Or.inl hy⟩)
    · rintro (hx | hx)
      · have he : mid x.2 x.1.1 = x := Prod.ext (Prod.ext rfl hx.1.symm) rfl
        exact he ▸ (middleActive x.2 x.1.1).mpr (Or.inl hx.2)
      · obtain ⟨c,hc⟩ := Set.mem_iUnion.mp hx
        rcases hc.2 with hy | hd
        · exact nonzeroActive x hy
        · by_cases hy : x.1.2 = 0
          · have he : mid x.2 x.1.1 = x := Prod.ext (Prod.ext rfl hy.symm) rfl
            exact he ▸ (middleActive x.2 x.1.1).mpr (Or.inr hd.2)
          · exact nonzeroActive x hy
  have hSep : Disjoint Y (⋃ c,region c) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨c,hc⟩ := Set.mem_iUnion.mp hy
    rcases hc.2 with hz | hs
    · exact hz hx.1
    · exact hs.1 hx.2
  change HasCover R (active B Q)
  rw [hWhole]
  exact hY.union coverAll hSep

end NonorthogonalSums

#print axioms NonorthogonalSums.cover_ternary_grid_with_stationary_neighbor
