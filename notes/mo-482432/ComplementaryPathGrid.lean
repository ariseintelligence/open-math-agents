import CrossedMatchings
import CoupledPlaneTools
import FourDirectionCovers

namespace NonorthogonalSums

variable {p r : ℕ}

def firstPrimeCoords (p r : ℕ) : CrossedSide p r →+ Grid p where
  toFun x := (x.1.1,x.2.1)
  map_zero' := rfl
  map_add' _ _ := rfl

def secondPrimeCoords (p r : ℕ) : CrossedSide p r →+ Grid r where
  toFun x := (x.1.2,x.2.2)
  map_zero' := rfl
  map_add' _ _ := rfl

abbrev pathP := firstPrimeCoords p r
abbrev pathR := secondPrimeCoords p r

def pathAxisU (p r : ℕ) : CrossedGrid p r := (crossAxis₁,0)
def pathAxisV (p r : ℕ) : CrossedGrid p r := (crossAxis₂,0)
def pathAxisW (p r : ℕ) : CrossedGrid p r := (0,crossAxis₁)
def pathAxisZ (p r : ℕ) : CrossedGrid p r := (0,crossAxis₂)

/-- The right axes have one common first-prime zero in each row, recorded
by c. Left edges used in the cover lie on their own second-prime axes. -/
def pathStep (c : Grid p → Grid p) (x y : CrossedGrid p r) : Prop :=
  ((pathR x.1).2 = 0 ∧ crossedDetect₁ x.2 ∧ signedShift (pathAxisU p r) x y) ∨
  ((pathR x.1).1 = 0 ∧ crossedDetect₂ x.2 ∧ signedShift (pathAxisV p r) x y) ∨
  (((pathP x.2 - c (pathP x.1)).2 ≠ 0 ∨ (pathR x.1).2 ≠ 0) ∧
    signedShift (pathAxisW p r) x y) ∨
  (((pathP x.2 - c (pathP x.1)).1 ≠ 0 ∨ (pathR x.1).1 ≠ 0) ∧
    signedShift (pathAxisZ p r) x y)

private def pathRightDirections (p r : ℕ) : Set (CrossedSide p r) :=
  adjoinSigned crossAxis₁ (adjoinSigned crossAxis₂ ∅)

theorem cover_path_translated_right_grid [NeZero p] (hp : 2 < p) (hpo : p % 2 = 1)
    (c : Grid p → Grid p) (t : CrossedSide p r) :
    HasCover (pathStep c) {x | x.1 = t ∧ pathP x.2 ≠ c (pathP t)} := by
  let E := pathRightDirections p r
  let A : Pairing (CrossedSide p r) (ZMod p) := pullPairing (detPairing p) pathP
  have hImage : pathP '' E = adjoinSigned (1,0) (adjoinSigned (0,1) ∅) := by
    change (firstPrimeCoords p r) '' adjoinSigned crossAxis₁ (adjoinSigned crossAxis₂ ∅) = _
    rw [image_adjoinSigned,image_adjoinSigned,Set.image_empty]
    rfl
  let J : Set (Grid p) := pathP '' E
  have hH : (1,0) ∈ J := by change (1,0) ∈ pathP '' E; rw [hImage]; exact Or.inr (Or.inl rfl)
  have hV : (0,1) ∈ J := by change (0,1) ∈ pathP '' E; rw [hImage]; exact Or.inl (Or.inr (Or.inl rfl))
  have hNeg : ∀ q ∈ J,-q ∈ J := by
    change ∀ q ∈ pathP '' E,-q ∈ pathP '' E
    rw [hImage]
    exact adjoinSigned_neg _ _ (adjoinSigned_neg _ _ (by simp))
  have hBase := cover_lift_pairing (firstPrimeCoords p r) A (detPairing p) E
    (fun _ _ => rfl) (coordinate_dirs_cover hp hpo J hH hV hNeg)
  have hActive (z : CrossedSide p r) : z ∈ active A E ↔ pathP z ≠ 0 := by
    change z ∈ active A E ↔ pathP z ∈ {x : Grid p | x ≠ 0}
    rw [← show active (detPairing p) J = {x | x ≠ 0} from coordinate_dirs_detect J hH hV]
    constructor
    · rintro ⟨q,hq,h⟩
      exact ⟨pathP q,⟨q,hq,rfl⟩,h⟩
    · rintro ⟨_,⟨q,hq,rfl⟩,h⟩
      exact ⟨q,hq,h⟩
  let a := c (pathP t)
  let b : CrossedSide p r := ((a.1,0),(a.2,0))
  have hb : pathP b = a := rfl
  let f (z : CrossedSide p r) := (t,z+b)
  have hSet : f '' active A E = {x | x.1 = t ∧ pathP x.2 ≠ c (pathP t)} := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      refine ⟨rfl,?_⟩
      change pathP (z+b) ≠ a
      rw [map_add,hb]
      exact fun he => (hActive z).mp hz (add_right_cancel (he.trans (zero_add a).symm))
    · rintro ⟨ht,hn⟩
      refine ⟨x.2-b,(hActive _).mpr ?_,Prod.ext ht.symm (sub_add_cancel _ _)⟩
      rw [map_sub,hb]
      exact fun he => hn (sub_eq_zero.mp he)
  rw [← hSet]
  apply hBase.image f
  · intro x y h
    exact add_right_cancel (congrArg (fun z : CrossedGrid p r => z.2) h)
  · rintro x _ ⟨q,hq,hn,rfl⟩
    have hDiff : pathP (x+b)-c (pathP t) = pathP x := by rw [map_add,hb,add_sub_cancel_right]
    have e {q : CrossedSide p r} : f (x+q) = f x + (0,q) := by
      exact Prod.ext (by simp [f]) (by change x+q+b = x+b+q; abel)
    have hHtest (hn : A x crossAxis₁ ≠ 0) : (pathP x).2 ≠ 0 := by
      change detPairing p (pathP x) (1,0) ≠ 0 at hn
      simpa only [detPairing_apply,mul_zero,mul_one,zero_sub,neg_ne_zero] using hn
    have hVtest (hn : A x crossAxis₂ ≠ 0) : (pathP x).1 ≠ 0 := by
      change detPairing p (pathP x) (0,1) ≠ 0 at hn
      simpa only [detPairing_apply,mul_zero,mul_one,sub_zero] using hn
    rcases hq with ((h | hq | hq) | hq | hq)
    · exact h.elim
    · rw [hq] at hn ⊢
      exact Or.inr (Or.inr (Or.inr ⟨Or.inl (by simpa only [f,hDiff] using hVtest hn),Or.inl e⟩))
    · rw [hq,map_neg,neg_ne_zero] at hn
      rw [hq]
      exact Or.inr (Or.inr (Or.inr ⟨Or.inl (by simpa only [f,hDiff] using hVtest hn),
        Or.inr (by simpa only [sub_eq_add_neg,Prod.neg_mk,neg_zero,pathAxisZ] using
          (e (q := -crossAxis₂)))⟩))
    · rw [hq] at hn ⊢
      exact Or.inr (Or.inr (Or.inl ⟨Or.inl (by simpa only [f,hDiff] using hHtest hn),Or.inl e⟩))
    · rw [hq,map_neg,neg_ne_zero] at hn
      rw [hq]
      exact Or.inr (Or.inr (Or.inl ⟨Or.inl (by simpa only [f,hDiff] using hHtest hn),
        Or.inr (by simpa only [sub_eq_add_neg,Prod.neg_mk,neg_zero,pathAxisW] using
          (e (q := -crossAxis₁)))⟩))

def pathOrigin (c : Grid p → Grid p) (x : CrossedGrid p r) : Prop :=
  pathR x.1 = 0 ∧ pathP x.2 = c (pathP x.1) ∧ (pathP x.1 ≠ 0 ∨ pathR x.2 ≠ 0)

def pathChooseFirst (x : CrossedGrid p r) : Prop :=
  if pathP x.1 = 0 then (pathR x.2).2 ≠ 0 else (pathP x.2).1 ≠ 0

def pathOriginFirst (c : Grid p → Grid p) : Set (CrossedGrid p r) :=
  {x | pathOrigin c x ∧ pathChooseFirst x}

def pathOriginSecond (c : Grid p → Grid p) : Set (CrossedGrid p r) :=
  {x | pathOrigin c x ∧ ¬ pathChooseFirst x}

def pathPositiveFirst (x : CrossedGrid p r) : Prop :=
  pathP x.1 ≠ 0 ∨ slotSide p (pathR x.2).2 = 1

def pathPositiveSecond (x : CrossedGrid p r) : Prop :=
  pathP x.1 ≠ 0 ∨ slotSide p (pathR x.2).1 = 1

noncomputable def pathSwap (v : CrossedSide p r) (pos : CrossedGrid p r → Prop)
    (x : CrossedGrid p r) : CrossedGrid p r :=
  @ite _ (pos x) (Classical.propDecidable _) (x+(v,0)) (x-(v,0))

theorem pathSwap_mem {v : CrossedSide p r} {pos : CrossedGrid p r → Prop}
    {E : Set (CrossedGrid p r)} {x : CrossedGrid p r} :
    x ∈ pathSwap v pos '' E ↔
      (x-(v,0) ∈ E ∧ pos (x-(v,0))) ∨ (x+(v,0) ∈ E ∧ ¬ pos (x+(v,0))) := by
  classical
  constructor
  · rintro ⟨y,hy,rfl⟩
    by_cases h : pos y
    · exact Or.inl (by simpa [pathSwap,h,add_sub_cancel_right] using And.intro hy h)
    · exact Or.inr (by simpa [pathSwap,h,sub_add_cancel] using And.intro hy h)
  · rintro (⟨hx,hpos⟩ | ⟨hx,hpos⟩)
    · exact ⟨x-(v,0),hx,by simp [pathSwap,hpos,sub_add_cancel]⟩
    · exact ⟨x+(v,0),hx,by simp [pathSwap,hpos,add_sub_cancel_right]⟩

private theorem signedShift_reverse {G : Type*} [AddCommGroup G] {u x y : G}
    (h : signedShift u x y) : signedShift u y x := by
  rcases h with rfl | rfl
  · exact Or.inr (add_sub_cancel_right _ _).symm
  · exact Or.inl (sub_add_cancel _ _).symm

private theorem cover_path_swaps (c : Grid p → Grid p) (v : CrossedSide p r)
    (E : Set (CrossedGrid p r)) (pos : CrossedGrid p r → Prop)
    (h0 : ∀ x ∈ E,pathR x.1 = 0) (hAxis : pathR v ≠ 0) (hDiff : -pathR v ≠ pathR v)
    (hStep : ∀ x ∈ E,∀ y,signedShift (v,0) x y → pathStep c x y ∧ pathStep c y x) :
    HasCover (pathStep c) (E ∪ pathSwap v pos '' E) := by
  classical
  have hr (x : CrossedGrid p r) (hx : x ∈ E) :
      pathR (pathSwap v pos x).1 = if pos x then pathR v else -pathR v := by
    by_cases h : pos x
    · change pathR (pathSwap v pos x).1 = ite _ _ _
      rw [if_pos h]
      change pathR (ite (pos x) (x+(v,0)) (x-(v,0))).1 = pathR v
      rw [if_pos h]
      change pathR (x.1+v) = pathR v
      rw [map_add,h0 x hx,zero_add]
    · rw [if_neg h]
      change pathR (ite (pos x) (x+(v,0)) (x-(v,0))).1 = -pathR v
      rw [if_neg h]
      change pathR (x.1-v) = -pathR v
      rw [map_sub,h0 x hx,zero_sub]
  have hInj : Set.InjOn (pathSwap v pos) E := by
    intro x hx y hy he
    have hR := congrArg (fun z : CrossedGrid p r => pathR z.1) he
    rw [hr x hx,hr y hy] at hR
    by_cases hx' : pos x <;> by_cases hy' : pos y
    · exact add_right_cancel (by simpa only [pathSwap,if_pos hx',if_pos hy'] using he)
    · exact (hDiff.symm (by simpa only [if_pos hx',if_neg hy'] using hR)).elim
    · exact (hDiff (by simpa only [if_neg hx',if_pos hy'] using hR)).elim
    · exact sub_left_inj.mp (by simpa only [pathSwap,if_neg hx',if_neg hy'] using he)
  have hDis : Disjoint (id '' E) (pathSwap v pos '' E) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    change pathSwap v pos y = x at he
    have hRule := hr y hy
    rw [he,h0 x hx] at hRule
    split at hRule
    · exact hAxis hRule.symm
    · exact (neg_ne_zero.mpr hAxis) hRule.symm
  have h (x : CrossedGrid p r) (hx : x ∈ E) :
      pathStep c x (pathSwap v pos x) ∧ pathStep c (pathSwap v pos x) x := by
    apply hStep x hx
    unfold pathSwap
    by_cases hp : pos x
    · exact Or.inl (if_pos hp)
    · exact Or.inr (if_neg hp)
  simpa only [Set.image_id] using HasCover.of_swap_images (pathStep c) E id (pathSwap v pos)
    Function.injective_id hInj hDis (fun x hx => (h x hx).1) (fun x hx => (h x hx).2)

theorem cover_path_first_swaps [Fact (2 < r)] [Nontrivial (ZMod r)] (c : Grid p → Grid p) :
    HasCover (pathStep (r := r) c)
      (pathOriginFirst c ∪ pathSwap crossAxis₁ pathPositiveFirst '' pathOriginFirst c) := by
  apply cover_path_swaps
  · exact fun _ hx => hx.1.1
  · change ((1 : ZMod r),0) ≠ 0
    simp [Prod.ext_iff]
  · change -((1 : ZMod r),0) ≠ ((1 : ZMod r),0)
    simp [Prod.ext_iff,ZMod.neg_one_ne_one]
  · intro x hx y h
    have he : crossedDetect₁ x.2 := by
      change (pathP x.2).1 ≠ 0 ∨ (pathR x.2).2 ≠ 0
      by_cases ht : pathP x.1 = 0
      · exact Or.inr (by simpa only [pathChooseFirst,if_pos ht] using hx.2)
      · exact Or.inl (by simpa only [pathChooseFirst,if_neg ht] using hx.2)
    have hLeft : (pathR x.1).2 = 0 := congrArg Prod.snd hx.1.1
    have hBack : (pathR y.1).2 = 0 ∧ crossedDetect₁ y.2 := by
      rcases h with rfl | rfl
      · exact ⟨by change (pathR (x.1+crossAxis₁)).2 = 0
                  rw [map_add,Prod.snd_add,show (pathR (crossAxis₁ : CrossedSide p r)).2 = 0 from rfl,add_zero,hLeft],
          by simpa using he⟩
      · exact ⟨by change (pathR (x.1-crossAxis₁)).2 = 0
                  rw [map_sub,Prod.snd_sub,show (pathR (crossAxis₁ : CrossedSide p r)).2 = 0 from rfl,sub_zero,hLeft],
          by simpa using he⟩
    exact ⟨Or.inl ⟨hLeft,he,h⟩,Or.inl ⟨hBack.1,hBack.2,signedShift_reverse h⟩⟩

theorem cover_path_second_swaps [Fact (2 < r)] [Nontrivial (ZMod r)] (c : Grid p → Grid p)
    (hc : ∀ x, c x = 0 ↔ x = 0) :
    HasCover (pathStep (r := r) c)
      (pathOriginSecond c ∪ pathSwap crossAxis₂ pathPositiveSecond '' pathOriginSecond c) := by
  classical
  apply cover_path_swaps
  · exact fun _ hx => hx.1.1
  · change ((0 : ZMod r),1) ≠ 0
    simp [Prod.ext_iff]
  · change -((0 : ZMod r),1) ≠ ((0 : ZMod r),1)
    simp [Prod.ext_iff,ZMod.neg_one_ne_one]
  · intro x hx y h
    have hn := hx.2
    unfold pathChooseFirst at hn
    have he : crossedDetect₂ x.2 := by
      change (pathP x.2).2 ≠ 0 ∨ (pathR x.2).1 ≠ 0
      by_cases ht : pathP x.1 = 0
      · right
        have hs := hx.1.2.2.resolve_left (fun ht' => ht' ht)
        have he₂ : (pathR x.2).2 = 0 := by simpa [ht] using hn
        exact fun he₁ => hs (Prod.ext he₁ he₂)
      · left
        have hs : pathP x.2 ≠ 0 := fun he => ht ((hc _).mp (hx.1.2.1.symm.trans he))
        have he₁ : (pathP x.2).1 = 0 := by simpa [ht] using hn
        exact fun he₂ => hs (Prod.ext he₁ he₂)
    have hLeft : (pathR x.1).1 = 0 := congrArg Prod.fst hx.1.1
    have hBack : (pathR y.1).1 = 0 ∧ crossedDetect₂ y.2 := by
      rcases h with rfl | rfl
      · exact ⟨by change (pathR (x.1+crossAxis₂)).1 = 0
                  rw [map_add,Prod.fst_add,show (pathR (crossAxis₂ : CrossedSide p r)).1 = 0 from rfl,add_zero,hLeft],
          by simpa using he⟩
      · exact ⟨by change (pathR (x.1-crossAxis₂)).1 = 0
                  rw [map_sub,Prod.fst_sub,show (pathR (crossAxis₂ : CrossedSide p r)).1 = 0 from rfl,sub_zero,hLeft],
          by simpa using he⟩
    exact ⟨Or.inr (Or.inl ⟨hLeft,he,h⟩),
      Or.inr (Or.inl ⟨hBack.1,hBack.2,signedShift_reverse h⟩)⟩

end NonorthogonalSums

#print axioms NonorthogonalSums.cover_path_translated_right_grid
#print axioms NonorthogonalSums.cover_path_first_swaps
#print axioms NonorthogonalSums.cover_path_second_swaps
