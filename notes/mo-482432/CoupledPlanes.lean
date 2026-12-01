import CoupledPlaneTools
import CrossedRowCovers
import FourDirectionCovers

namespace NonorthogonalSums

abbrev CoupledGrid (T S : Type*) (r : ℕ) := (T × S) × (Grid r × Grid r)

variable {T S C : Type*} [AddCommGroup T] [AddCommGroup S] [AddCommGroup C]
variable {r : ℕ}

def horizontalUnit (r : ℕ) : Grid r := (1,0)
def verticalUnit (r : ℕ) : Grid r := (0,1)

def coupledPoint (t : T) (s : S) (l y : Grid r) : CoupledGrid T S r := ((t,s),(l,y))

def coupledLeft (t : T) (v : Grid r) : CoupledGrid T S r := coupledPoint t 0 v 0
def coupledRight (s : S) (v : Grid r) : CoupledGrid T S r := coupledPoint 0 s 0 v

def coupledCenter (x : S × Grid r) : CoupledGrid T S r := coupledPoint 0 x.1 x.2 0

private def coupledRow (t : T) (x : S × (Grid r × Grid r)) : CoupledGrid T S r :=
  coupledPoint t x.1 x.2.1 x.2.2

abbrev CoupledPairing (T S C : Type*) [AddCommGroup T] [AddCommGroup S] [AddCommGroup C] (r : ℕ) :=
  Pairing (CoupledGrid T S r) C

private theorem coupled_row_cover (P : CoupledPairing T S C r)
    (Q : Set (CoupledGrid T S r)) (hNeg : ∀ q ∈ Q,-q ∈ Q)
    (t : T) (w : S) (v : Grid r) (hq : coupledRight w v ∈ Q)
    (hTest : ∀ s l y,P (coupledPoint t s l y) (coupledRight w v) ≠ 0)
    (A : Set (S × (Grid r × Grid r)))
    (h : HasCover (signedShift (w,(0,v))) A) :
    HasCover (directionStep P Q) (coupledRow t '' A) := by
  apply h.image (coupledRow t)
  · intro x y he
    exact Prod.ext (congrArg (fun z : CoupledGrid T S r => z.1.2) he)
      (congrArg (fun z : CoupledGrid T S r => z.2) he)
  · intro x _ he
    have hd := hTest x.1 x.2.1 x.2.2
    rcases he with rfl | rfl
    · exact ⟨coupledRight w v,hq,hd,by simp [coupledRow,coupledRight,coupledPoint,Prod.ext_iff]⟩
    · exact ⟨-coupledRight w v,hNeg _ hq,by simpa only [coupledRow,map_neg,neg_ne_zero] using hd,
        by simp [coupledRow,coupledRight,coupledPoint,sub_eq_add_neg,Prod.ext_iff]⟩

private theorem coupled_rows_cover (P : CoupledPairing T S C r)
    (Q : Set (CoupledGrid T S r)) (keep : T → S × (Grid r × Grid r) → Prop)
    (h : ∀ t ≠ 0, HasCover (directionStep P Q) (coupledRow t '' {x | keep t x})) :
    HasCover (directionStep P Q) {x | x.1.1 ≠ 0 ∧ keep x.1.1 (x.1.2,x.2)} := by
  let I := {t : T // t ≠ 0}
  let A (t : I) := coupledRow t.1 '' {x | keep t.1 x}
  have hSet : (⋃ t, A t) = {x : CoupledGrid T S r | x.1.1 ≠ 0 ∧ keep x.1.1 (x.1.2,x.2)} := by
    ext x
    constructor
    · intro hx
      obtain ⟨t,z,hz,rfl⟩ := Set.mem_iUnion.mp hx
      exact ⟨t.2,hz⟩
    · rintro ⟨ht,hk⟩
      exact Set.mem_iUnion.mpr ⟨⟨x.1.1,ht⟩,(x.1.2,x.2),hk,rfl⟩
  rw [← hSet]
  refine HasCover.iUnion_of_disjoint (S := A) (fun t => h t.1 t.2) ?_
  intro i j hne
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,_,rfl⟩ ⟨y,_,he⟩
  exact hne (Subtype.ext (congrArg (fun z : CoupledGrid T S r => z.1.1) he).symm)

private theorem coupled_center_cover (P : CoupledPairing T S C r)
    (Q : Set (CoupledGrid T S r)) (hNeg : ∀ q ∈ Q,-q ∈ Q)
    (w₁ w₂ : S) (h₁ : coupledRight w₁ (horizontalUnit r) ∈ Q)
    (h₂ : coupledRight w₂ (verticalUnit r) ∈ Q)
    (hTest₁ : ∀ s l y, y.2 ≠ 0 → P (coupledPoint 0 s l y) (coupledRight w₁ (horizontalUnit r)) ≠ 0)
    (hTest₂ : ∀ s l y, y.1 ≠ 0 → P (coupledPoint 0 s l y) (coupledRight w₂ (verticalUnit r)) ≠ 0)
    [NeZero r] (hr : 2 < r) (hro : r % 2 = 1) :
    HasCover (directionStep P Q) {x | x.1.1 = 0 ∧ x.2.2 ≠ 0} := by
  classical
  obtain ⟨f,hMap,hInj,hMove⟩ := grid_punctured_cover hr hro
  let U : CoupledGrid T S r := coupledRight w₁ (horizontalUnit r)
  let V : CoupledGrid T S r := coupledRight w₂ (verticalUnit r)
  let A : Set (CoupledGrid T S r) := {x | x.1.1 = 0 ∧ x.2.2 ≠ 0}
  have hChoose (y : Grid r) (hy : y ≠ 0) :
      ∃ q ∈ Q, q.1.1 = 0 ∧ f y = y + q.2.2 ∧ ∀ s l, P (coupledPoint 0 s l y) q ≠ 0 := by
    obtain ⟨hy₀,hyFixed,hStep⟩ | ⟨hy₀,hyFixed,hStep⟩ :=
      hMove y ((mem_punctured_iff y).mpr hy)
    · rcases hStep with h | h
      · refine ⟨U,h₁,rfl,?_,fun s l => hTest₁ s l y hy₀⟩
        exact Prod.ext h (by simpa [U,coupledRight,coupledPoint,horizontalUnit] using hyFixed)
      · refine ⟨-U,hNeg _ h₁,neg_zero,?_,?_⟩
        · exact Prod.ext (h.trans (sub_eq_add_neg _ _))
            (by simpa [U,coupledRight,coupledPoint,horizontalUnit] using hyFixed)
        · intro s l
          simpa only [U,map_neg,neg_ne_zero] using hTest₁ s l y hy₀
    · rcases hStep with h | h
      · refine ⟨V,h₂,rfl,?_,fun s l => hTest₂ s l y hy₀⟩
        exact Prod.ext (by simpa [V,coupledRight,coupledPoint,verticalUnit] using hyFixed) h
      · refine ⟨-V,hNeg _ h₂,neg_zero,?_,?_⟩
        · exact Prod.ext (by simpa [V,coupledRight,coupledPoint,verticalUnit] using hyFixed)
            (h.trans (sub_eq_add_neg _ _))
        · intro s l
          simpa only [V,map_neg,neg_ne_zero] using hTest₂ s l y hy₀
  let q (y : Grid r) := if hy : y ≠ 0 then Classical.choose (hChoose y hy) else 0
  have hSpec (y : Grid r) (hy : y ≠ 0) :
      q y ∈ Q ∧ (q y).1.1 = 0 ∧ f y = y+(q y).2.2 ∧
        ∀ s l,P (coupledPoint 0 s l y) (q y) ≠ 0 := by
    rw [show q y = Classical.choose (hChoose y hy) from dif_pos hy]
    exact Classical.choose_spec (hChoose y hy)
  refine ⟨fun x => x+q x.2.2,?_,?_,?_⟩
  · rintro x ⟨ht,hy⟩
    obtain ⟨_,h0,he,_⟩ := hSpec x.2.2 hy
    change x.1.1 + (q x.2.2).1.1 = 0 ∧ x.2.2 + (q x.2.2).2.2 ≠ 0
    exact ⟨by rw [ht,h0,add_zero],he ▸ (mem_punctured_iff _).mp (hMap ((mem_punctured_iff _).mpr hy))⟩
  · rintro x ⟨_,hx⟩ y ⟨_,hy⟩ he
    have he' := congrArg (fun z : CoupledGrid T S r => z.2.2) he
    change x.2.2+(q x.2.2).2.2 = y.2.2+(q y.2.2).2.2 at he'
    rw [← (hSpec _ hx).2.2.1,← (hSpec _ hy).2.2.1] at he'
    have heY := hInj ((mem_punctured_iff _).mpr hx) ((mem_punctured_iff _).mpr hy) he'
    change x+q x.2.2 = y+q y.2.2 at he
    rw [heY] at he
    exact add_right_cancel he
  · rintro x ⟨ht,hy⟩
    obtain ⟨hq,_,_,hd⟩ := hSpec x.2.2 hy
    have hx : coupledPoint 0 x.1.2 x.2.1 x.2.2 = x := Prod.ext (Prod.ext ht.symm rfl) rfl
    exact ⟨q x.2.2,hq,hx ▸ hd x.1.2 x.2.1,rfl⟩

private def coupledSlot (u : T) (e : Grid r) (pos : S × Grid r → Prop) [decision : DecidablePred pos]
    (z : S × Grid r) : CoupledGrid T S r :=
  if pos z then coupledCenter z + coupledLeft u e else coupledCenter z - coupledLeft u e

private theorem coupled_slot_cover (P : CoupledPairing T S C r) (hAlt : ∀ x,P x x = 0)
    (Q : Set (CoupledGrid T S r)) (hNeg : ∀ x ∈ Q,-x ∈ Q)
    (u : T) (hu : u ≠ 0) (huSign : -u ≠ u) (e : Grid r) (hDir : coupledLeft u e ∈ Q)
    (E : Set (S × Grid r)) (pos : S × Grid r → Prop) [DecidablePred pos]
    (hTest : ∀ z ∈ E,P (coupledCenter z) (coupledLeft u e) ≠ 0) :
    HasCover (directionStep P Q) (coupledCenter '' E ∪ coupledSlot u e pos '' E) := by
  have hf : Function.Injective (coupledCenter (T := T) (S := S) (r := r)) := by
    intro x y h
    exact Prod.ext (congrArg (fun z : CoupledGrid T S r => z.1.2) h)
      (congrArg (fun z : CoupledGrid T S r => z.2.1) h)
  have hg : Function.Injective (coupledSlot u e pos) := by
    intro x y h
    by_cases hx : pos x <;> by_cases hy : pos y
    · have hh := congrArg (fun z : CoupledGrid T S r => (z.1.2,z.2.1)) h
      simpa [coupledSlot,hx,hy,coupledCenter,coupledLeft,coupledPoint,Prod.ext_iff] using hh
    · have ht := congrArg (fun z : CoupledGrid T S r => z.1.1) h
      have he : u = -u := by simpa [coupledSlot,hx,hy,coupledCenter,coupledLeft,coupledPoint] using ht
      exact (huSign he.symm).elim
    · have ht := congrArg (fun z : CoupledGrid T S r => z.1.1) h
      exact (huSign (by simpa [coupledSlot,hx,hy,coupledCenter,coupledLeft,coupledPoint] using ht)).elim
    · have hh := congrArg (fun z : CoupledGrid T S r => (z.1.2,z.2.1)) h
      simpa [coupledSlot,hx,hy,coupledCenter,coupledLeft,coupledPoint,Prod.ext_iff] using hh
  have hDis : Disjoint (coupledCenter '' E) (coupledSlot u e pos '' E) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,_,rfl⟩ ⟨y,_,he⟩
    have ht := congrArg (fun z : CoupledGrid T S r => z.1.1) he
    by_cases hy : pos y <;> simpa [coupledSlot,hy,coupledCenter,coupledLeft,coupledPoint,hu] using ht
  have hForward (z : S × Grid r) (hz : z ∈ E) :
      directionStep P Q (coupledCenter z) (coupledSlot u e pos z) := by
    by_cases h : pos z
    · exact ⟨coupledLeft u e,hDir,hTest z hz,if_pos h⟩
    · refine ⟨-coupledLeft u e,hNeg _ hDir,?_,(if_neg h).trans (sub_eq_add_neg _ _)⟩
      simpa only [map_neg,neg_ne_zero] using hTest z hz
  exact HasCover.of_swap_images _ E _ _ hf (fun _ _ _ _ h => hg h) hDis hForward
    (fun z hz => directionStep_symm hAlt hNeg (hForward z hz))

private theorem mem_coupledCenter {E : Set (S × Grid r)} {x : CoupledGrid T S r} :
    x ∈ coupledCenter '' E ↔ x.1.1 = 0 ∧ x.2.2 = 0 ∧ (x.1.2,x.2.1) ∈ E := by
  constructor
  · rintro ⟨⟨s,l⟩,hz,rfl⟩
    exact ⟨rfl,rfl,hz⟩
  · rintro ⟨ht,hy,hz⟩
    exact ⟨(x.1.2,x.2.1),hz,Prod.ext (Prod.ext ht.symm rfl) (Prod.ext rfl hy.symm)⟩

private theorem mem_coupledSlot (u : T) (e : Grid r) (pos : S × Grid r → Prop)
    [DecidablePred pos] (E : Set (S × Grid r)) (x : CoupledGrid T S r) :
    x ∈ coupledSlot u e pos '' E ↔ x.2.2 = 0 ∧
      ((x.1.1 = u ∧ (x.1.2,x.2.1-e) ∈ E ∧ pos (x.1.2,x.2.1-e)) ∨
        (x.1.1 = -u ∧ (x.1.2,x.2.1+e) ∈ E ∧ ¬ pos (x.1.2,x.2.1+e))) := by
  constructor
  · rintro ⟨⟨s,l⟩,hz,rfl⟩
    by_cases h : pos (s,l)
    · have he : coupledSlot u e pos (s,l) = coupledPoint u s (l+e) 0 := by
        simp [coupledSlot,h,coupledCenter,coupledLeft,coupledPoint]
      rw [he]
      exact ⟨rfl,Or.inl ⟨rfl,by simpa [coupledPoint] using hz,by simpa [coupledPoint] using h⟩⟩
    · have he : coupledSlot u e pos (s,l) = coupledPoint (-u) s (l-e) 0 := by
        simp [coupledSlot,h,coupledCenter,coupledLeft,coupledPoint]
      rw [he]
      exact ⟨rfl,Or.inr ⟨rfl,by simpa [coupledPoint] using hz,by simpa [coupledPoint] using h⟩⟩
  · rintro ⟨hy,⟨ht,hz,hp⟩ | ⟨ht,hz,hp⟩⟩
    · refine ⟨(x.1.2,x.2.1-e),hz,?_⟩
      refine Prod.ext ?_ ?_
      · exact Prod.ext (by simp [coupledSlot,hp,coupledCenter,coupledLeft,coupledPoint,ht]) (by
          simp [coupledSlot,hp,coupledCenter,coupledLeft,coupledPoint])
      · exact Prod.ext (by simp [coupledSlot,hp,coupledCenter,coupledLeft,coupledPoint])
          (by simp [coupledSlot,hp,coupledCenter,coupledLeft,coupledPoint,hy])
    · refine ⟨(x.1.2,x.2.1+e),hz,?_⟩
      refine Prod.ext ?_ ?_
      · exact Prod.ext (by simp [coupledSlot,hp,coupledCenter,coupledLeft,coupledPoint,ht]) (by
          simp [coupledSlot,hp,coupledCenter,coupledLeft,coupledPoint])
      · exact Prod.ext (by simp [coupledSlot,hp,coupledCenter,coupledLeft,coupledPoint])
          (by simp [coupledSlot,hp,coupledCenter,coupledLeft,coupledPoint,hy])

private def coupledFirstEligible {p : ℕ} (a : S → ZMod p) (z : S × Grid r) : Prop :=
  a z.1 ≠ 0 ∨ z.2.2 ≠ 0

private def coupledSecondEligible {p : ℕ} (a b : S → ZMod p) (z : S × Grid r) : Prop :=
  a z.1 = 0 ∧ z.2.2 = 0 ∧ (b z.1 ≠ 0 ∨ z.2.1 ≠ 0)

private def coupledFirstPositive {p : ℕ} [Fact p.Prime] (d : ℕ) (a : S → ZMod p) (scale : ZMod p)
    (z : S × Grid r) : Prop :=
  z.2.2 ≠ 0 ∨ slotSide d (a z.1 / scale) = 1

private def firstHole {p : ℕ} [Fact p.Prime] (d : ℕ) (a : S → ZMod p) (scale : ZMod p) (u : T)
    (t : T) (l : Grid r) (x : S × Grid r) : Prop :=
  x.2 = 0 ∧ coupledFirstEligible a (x.1,l) ∧
    ((t = u ∧ coupledFirstPositive d a scale (x.1,l)) ∨
      (t = -u ∧ ¬ coupledFirstPositive d a scale (x.1,l)))

private def secondHole {p : ℕ} (a b : S → ZMod p) (u : T) (ε : ZMod r)
    (t : T) (l : Grid r) (x : S × Grid r) : Prop :=
  x.2 = 0 ∧ t = u ∧ l.2 = ε ∧ a x.1 = 0 ∧ (b x.1 ≠ 0 ∨ l.1 ≠ 0)

private theorem mem_first_coupled_hole {p : ℕ} [Fact p.Prime] (d : ℕ) (a : S → ZMod p) (scale : ZMod p)
    (u : T) (x : CoupledGrid T S r) :
    let pos := coupledFirstPositive d a scale (r := r)
    let E : Set (S × Grid r) := {z | coupledFirstEligible a z}
    x ∈ (coupledSlot u (horizontalUnit r) pos (decision := Classical.decPred pos)) '' E ↔
      firstHole d a scale u x.1.1 x.2.1 (x.1.2,x.2.2) := by
  dsimp only
  rw [mem_coupledSlot]
  simp [firstHole,coupledFirstEligible,coupledFirstPositive,horizontalUnit] <;> tauto

private theorem mem_second_coupled_hole {p : ℕ} (a b : S → ZMod p) (u : T) (ε : ZMod r)
    (x : CoupledGrid T S r) :
    x ∈ coupledSlot u (0,ε) (fun _ => True) '' {z | coupledSecondEligible a b z} ↔
      secondHole a b u ε x.1.1 x.2.1 (x.1.2,x.2.2) := by
  rw [mem_coupledSlot]
  simp only [secondHole,coupledSecondEligible,Set.mem_ofPred_eq,Prod.fst_sub,Prod.snd_sub,sub_zero,
    sub_eq_zero,true_and,and_true,not_true_eq_false,and_false,or_false]
  tauto

private noncomputable def horizontalQuotientOrder (r : ℕ) :=
  addOrderOf (QuotientAddGroup.mk' (⊥ : AddSubgroup (Grid r)) (horizontalUnit r))

private theorem signed_axis_tag {p : ℕ} [Fact p.Prime] [DecidableEq T] (hp : 2 < p)
    (u t : T) (hu : -u ≠ u) (k : ZMod p) (hk : k = 1 ∨ k = -1) :
    let tag : ZMod p := if t = u then 1 else if t = -u then -1 else 0
    ((t = u ∧ k = 1) ∨ (t = -u ∧ k ≠ 1)) ↔ tag = k := by
  classical
  let : Fact (2 < p) := ⟨hp⟩
  have hSign : (-1 : ZMod p) ≠ 1 := ZMod.neg_one_ne_one
  by_cases h : t = u
  · have hn : t ≠ -u := fun he => hu (he.symm.trans h)
    rcases hk with h1 | h1 <;> simp [h,hu.symm,h1,hSign,hSign.symm]
  · by_cases hn : t = -u
    · rcases hk with h1 | h1 <;> simp [hn,hu,h1,hSign,hSign.symm]
    · rcases hk with h1 | h1 <;> simp [h,hn,h1]

private theorem coupled_hole_row {p : ℕ} [Fact p.Prime] [NeZero r] [Module (ZMod p) S]
    (hp : 2 < p) (hr : r.Prime) (hpo : p % 2 = 1) (hro : r % 2 = 1) (cop : p.Coprime r)
    (a b : S →ₗ[ZMod p] ZMod p) (w : S) (hw : a w ≠ 0)
    (u v t : T) (hu : -u ≠ u) (hvu : v ≠ u) (ε : ZMod r) (hε : ε ≠ 0) :
    HasCover (signedShift (w,(0,horizontalUnit r))) {x : S × (Grid r × Grid r) |
      ¬ (firstHole (horizontalQuotientOrder r) a (a w) u t x.2.1 (x.1,x.2.2) ∨
        secondHole a b v ε t x.2.1 (x.1,x.2.2))} := by
  classical
  let H : AddSubgroup (Grid r) := ⊥
  let e := horizontalUnit r
  let d := horizontalQuotientOrder r
  have hKill : r • e = 0 :=
    Prod.ext (ZModModule.char_nsmul_eq_zero r e.1) (ZModModule.char_nsmul_eq_zero r e.2)
  have hOrder := cop.of_dvd_right (addOrderOf_dvd_of_nsmul_eq_zero hKill)
  have hOdd := primary_order_odd (k := 1) hr hro e (by simpa using hKill)
  apply cover_shift_with_left_fixed (L := Grid r) w e (fun l x =>
    ¬ (firstHole d a (a w) u t l x ∨ secondHole a b v ε t l x))
  intro l
  change HasCover (signedShift (w,e)) {x : S × Grid r |
    ¬ (firstHole d a (a w) u t l x ∨ secondHole a b v ε t l x)}
  by_cases hl : l.2 = 0
  · let tag : ZMod p := if t = u then 1 else if t = -u then -1 else 0
    have hTag (x : S × Grid r) :
        ((t = u ∧ slotSide d (a x.1 / a w) = 1) ∨
          (t = -u ∧ slotSide d (a x.1 / a w) ≠ 1)) ↔
          tag = slotSide d (a x.1 / a w) :=
      signed_axis_tag hp u t hu _ (slotSide_sign _)
    have hSet : {x : S × Grid r | ¬ (firstHole d a (a w) u t l x ∨ secondHole a b v ε t l x)} =
        {x | ¬ (x.2 ∈ H ∧ True ∧ a x.1 ≠ 0 ∧ tag = slotSide d (a x.1 / a w))} := by
      ext x
      simp only [Set.mem_ofPred_eq,firstHole,secondHole,coupledFirstEligible,coupledFirstPositive,
        hl,ne_self_iff_false,or_false,false_or,hε.symm,false_and,and_false,hTag,
        H,AddSubgroup.mem_bot,true_and]
    rw [hSet]
    exact cover_shift_linear_slots hp hpo a w hw e H hOrder hOdd (fun _ => True) (fun _ _ => Iff.rfl) tag
  · by_cases htu : t = u
    · have htv : t ≠ v := fun he => hvu (he.symm.trans htu)
      have hSet : {x : S × Grid r | ¬ (firstHole d a (a w) u t l x ∨ secondHole a b v ε t l x)} =
          (AddMonoidHom.snd S (Grid r)) ⁻¹' {y | y ≠ 0} := by
        ext x
        simp [firstHole,secondHole,coupledFirstEligible,coupledFirstPositive,htu,hvu.symm,hl]
      rw [hSet]
      exact cover_signed_shift_lift (AddMonoidHom.snd S (Grid r)) (w,e) _
        (cover_punctured_horizontal hro)
    · have hNo (x : S × Grid r) : ¬ firstHole d a (a w) u t l x := by
        intro h
        rcases h.2.2 with he | he
        · exact htu he.1
        · exact he.2 (Or.inl hl)
      by_cases htv : t = v ∧ l.2 = ε
      · have hSet : {x : S × Grid r | ¬ (firstHole d a (a w) u t l x ∨ secondHole a b v ε t l x)} =
          {x | ¬ (x.2 ∈ H ∧ a x.1 = 0 ∧ (b x.1 ≠ 0 ∨ l.1 ≠ 0))} := by
          ext x
          simp only [Set.mem_ofPred_eq,hNo,false_or]
          simp only [secondHole,htv.1,htv.2,true_and,
            H,AddSubgroup.mem_bot]
        rw [hSet]
        exact cover_shift_single_linear_slot hp hpo a w hw e H hOrder hOdd
          (fun s => b s ≠ 0 ∨ l.1 ≠ 0)
      · have hSet : {x : S × Grid r | ¬ (firstHole d a (a w) u t l x ∨ secondHole a b v ε t l x)} = Set.univ := by
          ext x
          simp only [Set.mem_ofPred_eq,Set.mem_univ,iff_true,hNo,false_or]
          exact fun h => htv ⟨h.2.1,h.2.2.1⟩
        rw [hSet]
        exact cover_full_signed_shift _

/-- The two left-axis swaps can share a transverse row if their endpoints
have distinct left-plane coordinates. Only the positive first axis must
be avoided by the second swap. -/
theorem cover_coupled_planes {p : ℕ} [Fact p.Prime] [NeZero r] [Module (ZMod p) S]
    (hp : 2 < p) (hr : r.Prime) (hr₂ : 2 < r)
    (hpo : p % 2 = 1) (hro : r % 2 = 1) (cop : p.Coprime r)
    (P : CoupledPairing T S C r) (hAlt : ∀ x,P x x = 0)
    (u v : T) (hu : u ≠ 0) (hv : v ≠ 0) (huSign : -u ≠ u) (hvSign : -v ≠ v)
    (hvu : v ≠ u) (ε : ZMod r) (hε : ε ≠ 0)
    (w₁ w₂ : S) (a b : S →ₗ[ZMod p] ZMod p) (hw : a w₁ ≠ 0)
    (hLeft₁ : ∀ z : S × Grid r, P (coupledCenter z) (coupledLeft u (horizontalUnit r)) = 0 ↔
      a z.1 = 0 ∧ z.2.2 = 0)
    (hLeft₂ : ∀ z : S × Grid r, P (coupledCenter z) (coupledLeft v (0,ε)) = 0 ↔
      b z.1 = 0 ∧ z.2.1 = 0)
    (hCentreZero : ∀ z : S × Grid r,
      P (coupledCenter z) (coupledRight w₁ (horizontalUnit r)) = 0 ∧
      P (coupledCenter z) (coupledRight w₂ (verticalUnit r)) = 0)
    (hRight₁ : ∀ s l y, y.2 ≠ 0 → P (coupledPoint 0 s l y) (coupledRight w₁ (horizontalUnit r)) ≠ 0)
    (hRight₂ : ∀ s l y, y.1 ≠ 0 → P (coupledPoint 0 s l y) (coupledRight w₂ (verticalUnit r)) ≠ 0)
    (hSpecial : ∀ t, (t = u ∨ t = -u ∨ t = v) → ∀ s l y,
      P (coupledPoint t s l y) (coupledRight w₁ (horizontalUnit r)) ≠ 0)
    (hSpan : ∀ t ≠ 0,
      (∀ s l y,P (coupledPoint t s l y) (coupledRight w₁ (horizontalUnit r)) ≠ 0) ∨
      (∀ s l y,P (coupledPoint t s l y) (coupledRight w₂ (verticalUnit r)) ≠ 0)) :
    let Q : Set (CoupledGrid T S r) :=
      signedQuad (coupledLeft u (horizontalUnit r)) (coupledLeft v (0,ε))
        (coupledRight w₁ (horizontalUnit r)) (coupledRight w₂ (verticalUnit r))
    HasCover (directionStep P Q) (active P Q) := by
  classical
  let U : CoupledGrid T S r := coupledLeft u (horizontalUnit r)
  let V : CoupledGrid T S r := coupledLeft v (0,ε)
  let W : CoupledGrid T S r := coupledRight w₁ (horizontalUnit r)
  let Z : CoupledGrid T S r := coupledRight w₂ (verticalUnit r)
  let Q := signedQuad U V W Z
  change HasCover (directionStep P Q) (active P Q)
  have hNeg : ∀ q ∈ Q,-q ∈ Q := adjoinSigned_neg U _ (signedTriple_neg V W Z)
  have hU : U ∈ Q := Or.inr (Or.inl rfl)
  have hV : V ∈ Q := Or.inl (Or.inr (Or.inl rfl))
  have hW : W ∈ Q := Or.inl (Or.inl (Or.inr (Or.inl rfl)))
  have hZ : Z ∈ Q := Or.inl (Or.inl (Or.inl (Or.inr (Or.inl rfl))))
  let d := horizontalQuotientOrder r
  let pos := coupledFirstPositive d a (a w₁) (r := r)
  let E₁ : Set (S × Grid r) := {z | coupledFirstEligible a z}
  let E₂ : Set (S × Grid r) := {z | coupledSecondEligible a b z}
  let A₀ : Set (CoupledGrid T S r) := {x | x.1.1 = 0 ∧ x.2.2 ≠ 0}
  let A₁ := coupledCenter '' E₁ ∪ coupledSlot u (horizontalUnit r) pos (decision := Classical.decPred pos) '' E₁
  let A₂ := coupledCenter '' E₂ ∪ coupledSlot v (0,ε) (fun _ => True) '' E₂
  let keep (t : T) (x : S × (Grid r × Grid r)) := ¬
    (firstHole d a (a w₁) u t x.2.1 (x.1,x.2.2) ∨ secondHole a b v ε t x.2.1 (x.1,x.2.2))
  let R : Set (CoupledGrid T S r) := {x | x.1.1 ≠ 0 ∧ keep x.1.1 (x.1.2,x.2)}
  have hA₀ : HasCover (directionStep P Q) A₀ :=
    coupled_center_cover P Q hNeg w₁ w₂ hW hZ hRight₁ hRight₂ hr₂ hro
  have hA₁ : HasCover (directionStep P Q) A₁ := by
    apply coupled_slot_cover P hAlt Q hNeg u hu huSign _ hU
    rintro z (hz | hz) h
    · exact hz ((hLeft₁ z).mp h).1
    · exact hz ((hLeft₁ z).mp h).2
  have hA₂ : HasCover (directionStep P Q) A₂ := by
    apply coupled_slot_cover P hAlt Q hNeg v hv hvSign _ hV
    rintro z ⟨_,_,hz | hz⟩ h
    · exact hz ((hLeft₂ z).mp h).1
    · exact hz ((hLeft₂ z).mp h).2
  have hMem₁ (x : CoupledGrid T S r) :
      x ∈ A₁ ↔ x ∈ coupledCenter '' E₁ ∨ firstHole d a (a w₁) u x.1.1 x.2.1 (x.1.2,x.2.2) := by
    exact or_congr Iff.rfl (mem_first_coupled_hole d a (a w₁) u x)
  have hMem₂ (x : CoupledGrid T S r) :
      x ∈ A₂ ↔ x ∈ coupledCenter '' E₂ ∨ secondHole a b v ε x.1.1 x.2.1 (x.1.2,x.2.2) := by
    exact or_congr Iff.rfl (mem_second_coupled_hole a b v ε x)
  have hR : HasCover (directionStep P Q) R := by
    apply coupled_rows_cover P Q keep
    intro t ht
    by_cases hNear : t = u ∨ t = -u ∨ t = v
    · exact coupled_row_cover P Q hNeg t w₁ _ hW (hSpecial t hNear) _
        (coupled_hole_row hp hr hpo hro cop a b w₁ hw u v t huSign hvu ε hε)
    · have hSet : {x | keep t x} = (Set.univ : Set (S × (Grid r × Grid r))) := by
        ext x
        simp only [Set.mem_ofPred_eq,Set.mem_univ,iff_true]
        rintro (⟨_,_,⟨he,_⟩ | ⟨he,_⟩⟩ | ⟨_,he,_⟩)
        · exact hNear (Or.inl he)
        · exact hNear (Or.inr (Or.inl he))
        · exact hNear (Or.inr (Or.inr he))
      rw [hSet]
      rcases hSpan t ht with h | h
      · exact coupled_row_cover P Q hNeg t w₁ _ hW h _ (cover_full_signed_shift _)
      · exact coupled_row_cover P Q hNeg t w₂ _ hZ h _ (cover_full_signed_shift _)
  have h₀₁ : Disjoint A₀ A₁ := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases (hMem₁ x).mp hy with h | h
    · exact hx.2 ((mem_coupledCenter.mp h).2.1)
    · exact hx.2 h.1
  have h₀₂ : Disjoint (A₀ ∪ A₁) A₂ := by
    apply Set.disjoint_left.mpr
    rintro x (hx | hx) hy
    · rcases (hMem₂ x).mp hy with h | h
      · exact hx.2 ((mem_coupledCenter.mp h).2.1)
      · exact hx.2 h.1
    · rcases (hMem₁ x).mp hx with h₁ | h₁ <;> rcases (hMem₂ x).mp hy with h₂ | h₂
      · obtain ⟨_,_,he₁⟩ := mem_coupledCenter.mp h₁
        obtain ⟨_,_,ha,hb,_⟩ := mem_coupledCenter.mp h₂
        exact he₁.elim (fun h => h ha) (fun h => h hb)
      · exact hv (h₂.2.1.symm.trans (mem_coupledCenter.mp h₁).1)
      · have ht := (mem_coupledCenter.mp h₂).1
        exact h₁.2.2.elim (fun he => hu (he.1.symm.trans ht))
          (fun he => neg_ne_zero.mpr hu (he.1.symm.trans ht))
      · rcases h₁.2.2 with he | he
        · exact hvu (h₂.2.1.symm.trans he.1)
        · exact he.2 (Or.inl (h₂.2.2.1.trans_ne hε))
  have hAll : Disjoint ((A₀ ∪ A₁) ∪ A₂) R := by
    apply Set.disjoint_left.mpr
    rintro x ((h₀ | h₁) | h₂) ⟨hn,hk⟩
    · exact hn h₀.1
    · rcases (hMem₁ x).mp h₁ with h | h
      · exact hn (mem_coupledCenter.mp h).1
      · exact hk (Or.inl h)
    · rcases (hMem₂ x).mp h₂ with h | h
      · exact hn (mem_coupledCenter.mp h).1
      · exact hk (Or.inr h)
  have hCover := ((hA₀.union hA₁ h₀₁).union hA₂ h₀₂).union hR hAll
  have hSet : ((A₀ ∪ A₁) ∪ A₂) ∪ R = active P Q := by
    ext x
    constructor
    · intro hx
      obtain ⟨f,_,_,hF⟩ := hCover
      obtain ⟨q,hq,hn,_⟩ := hF x hx
      exact ⟨q,hq,hn⟩
    · intro hx
      by_cases ht : x.1.1 = 0
      · by_cases hy : x.2.2 = 0
        · let s := (x.1.2,x.2.1)
          have hEq : coupledCenter s = x := Prod.ext (Prod.ext ht.symm rfl) (Prod.ext rfl hy.symm)
          by_cases hFirst : s ∈ E₁
          · exact Or.inl (Or.inl (Or.inr (Or.inl ⟨s,hFirst,hEq⟩)))
          · have hZeros : a s.1 = 0 ∧ s.2.2 = 0 := by
              simpa [E₁,coupledFirstEligible,not_or] using hFirst
            have hTest : b s.1 ≠ 0 ∨ s.2.1 ≠ 0 := by
              by_contra! hn
              have hLU := (hLeft₁ s).mpr hZeros
              have hLV := (hLeft₂ s).mpr hn
              have hRW := (hCentreZero s).1
              have hRZ := (hCentreZero s).2
              rcases hx with ⟨q,hq,hqNe⟩
              rw [← hEq] at hqNe
              rcases hq with ((((h | rfl | rfl) | rfl | rfl) | rfl | rfl) | rfl | rfl)
              · exact h.elim
              · exact hqNe hRZ
              · exact hqNe (by rw [map_neg,hRZ,neg_zero])
              · exact hqNe hRW
              · exact hqNe (by rw [map_neg,hRW,neg_zero])
              · exact hqNe hLV
              · exact hqNe (by rw [map_neg,hLV,neg_zero])
              · exact hqNe hLU
              · exact hqNe (by rw [map_neg,hLU,neg_zero])
            exact Or.inl (Or.inr (Or.inl ⟨s,⟨hZeros.1,hZeros.2,hTest⟩,hEq⟩))
        · exact Or.inl (Or.inl (Or.inl ⟨ht,hy⟩))
      · by_cases hKeep : keep x.1.1 (x.1.2,x.2)
        · exact Or.inr ⟨ht,hKeep⟩
        · change ¬ ¬ (_ ∨ _) at hKeep
          rcases not_not.mp hKeep with h | h
          · exact Or.inl (Or.inl (Or.inr ((hMem₁ x).mpr (Or.inr h))))
          · exact Or.inl (Or.inr ((hMem₂ x).mpr (Or.inr h)))
  rw [← hSet]
  exact hCover

end NonorthogonalSums

#print axioms NonorthogonalSums.cover_coupled_planes
