import AffineRowCover

namespace NonorthogonalSums

abbrev TwoAxisGrid (p : ℕ) (K : Type*) := (Grid p × Grid p) × K

def gridDot {p : ℕ} (x y : Grid p) : ZMod p := x.1*y.1 + x.2*y.2

private def interleaveGrid (p : ℕ) : Grid p × Grid p →+ Grid p × Grid p where
  toFun x := ((x.1.1,x.2.1),(x.1.2,x.2.2))
  map_zero' := rfl
  map_add' _ _ := rfl

def axisPairing (p : ℕ) : Pairing (Grid p × Grid p) (ZMod p) :=
  pullPairing (splitPairing (AddMonoidHom.id (ZMod p)) (detPairing p)) (interleaveGrid p)

theorem axisPairing_apply {p : ℕ} (x y : Grid p × Grid p) :
    axisPairing p x y = gridDot x.1 y.2 - gridDot x.2 y.1 := by
  change x.1.1*y.2.1-x.2.1*y.1.1 + (x.1.2*y.2.2-x.2.2*y.1.2) = _
  unfold gridDot
  ring

variable {p : ℕ} {K C : Type*} [AddCommGroup K] [AddCommGroup C]

def pureCoordinate (u : Grid p) : TwoAxisGrid p K := ((u,0),0)

def twoAxisLaneDirections (Q : Set (TwoAxisGrid p K)) : Set K :=
  Prod.snd '' {q ∈ Q | q.1.1 = 0}

private def twoAxisCenter : Grid p × K →+ TwoAxisGrid p K where
  toFun x := ((0,x.1),x.2)
  map_zero' := rfl
  map_add' x y := by simp

private theorem two_axis_center_cover (D : Pairing K C)
    (Q : Set (TwoAxisGrid p K))
    (hCover : HasCover (directionStep D (twoAxisLaneDirections Q))
      (active D (twoAxisLaneDirections Q))) :
    HasCover (directionStep (productPairing (axisPairing p) D) Q)
      {x | x.1.1 = 0 ∧ x.2 ∉ laneAnnihilator D (twoAxisLaneDirections Q)} := by
  let E : Grid p × K →+ TwoAxisGrid p K := twoAxisCenter
  let π := AddMonoidHom.snd (Grid p) K
  let T := E ⁻¹' Q
  have hProj : π '' T = twoAxisLaneDirections Q := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨E x,⟨hx,rfl⟩,rfl⟩
    · rintro ⟨q,⟨hq,hz⟩,rfl⟩
      have he : E (q.1.2,q.2) = q := Prod.ext (Prod.ext hz.symm rfl) rfl
      exact ⟨(q.1.2,q.2),he.symm ▸ hq,rfl⟩
  have hLift : HasCover (directionStep (pullPairing D π) T) (active (pullPairing D π) T) :=
    cover_lift_pairing π (pullPairing D π) D T (fun _ _ => rfl) (hProj.symm ▸ hCover)
  have hActive (x : Grid p × K) :
      x ∈ active (pullPairing D π) T ↔ x.2 ∉ laneAnnihilator D (twoAxisLaneDirections Q) := by
    rw [← mem_active_iff_not_mem_laneAnnihilator,← hProj]
    constructor
    · rintro ⟨q,hq,he⟩
      exact ⟨π q,⟨q,hq,rfl⟩,he⟩
    · rintro ⟨_,⟨q,hq,rfl⟩,he⟩
      exact ⟨q,hq,he⟩
  have hInj : Function.Injective E := by
    intro x y he
    exact Prod.ext (congrArg (fun z : TwoAxisGrid p K => z.1.2) he)
      (congrArg (fun z : TwoAxisGrid p K => z.2) he)
  have hSet : E '' active (pullPairing D π) T =
      {x : TwoAxisGrid p K | x.1.1 = 0 ∧ x.2 ∉ laneAnnihilator D (twoAxisLaneDirections Q)} := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨rfl,(hActive y).mp hy⟩
    · rintro ⟨h1,h2⟩
      exact ⟨(x.1.2,x.2),(hActive _).mpr h2,Prod.ext (Prod.ext h1.symm rfl) rfl⟩
  rw [← hSet]
  apply hLift.image E hInj
  rintro x y ⟨q,hq,he,rfl⟩
  refine ⟨E q,hq,?_,map_add E x q⟩
  intro hz
  apply he
  exact congrArg Prod.snd hz

private def axisSlots (S : AddSubgroup K) (ok : Grid p → Prop) (slot : Grid p → Grid p) :
    Set (TwoAxisGrid p K) :=
  {x | x.2 ∈ S ∧ ok x.1.2 ∧ (x.1.1 = 0 ∨ x.1.1 = slot x.1.2)}

private theorem two_axis_slots_cover (D : Pairing K C) (hAlt : ∀ x,D x x = 0)
    (Q : Set (TwoAxisGrid p K)) (hNeg : ∀ q ∈ Q,-q ∈ Q)
    (u : Grid p) (hu : pureCoordinate u ∈ Q)
    (S : AddSubgroup K) (ok : Grid p → Prop) (slot : Grid p → Grid p)
    (hSlot : ∀ s, slot s = u ∨ slot s = -u) (hNonzero : ∀ s, slot s ≠ 0)
    (hDot : ∀ s,ok s → gridDot s u ≠ 0) :
    HasCover (directionStep (productPairing (axisPairing p) D) Q) (axisSlots S ok slot) := by
  classical
  let f (x : TwoAxisGrid p K) :=
    ((if x.1.1 = 0 then slot x.1.2 else 0,x.1.2),x.2)
  have hPairAlt (x : TwoAxisGrid p K) : productPairing (axisPairing p) D x x = 0 := by
    simp [axisPairing_apply,hAlt]
    rw [show gridDot x.1.1 x.1.2 = gridDot x.1.2 x.1.1 by unfold gridDot; ring]
    simp
  have forward (s : Grid p) (y : K) (hs : ok s) :
      directionStep (productPairing (axisPairing p) D) Q ((0,s),y) ((slot s,s),y) := by
    have hr : productPairing (axisPairing p) D ((0,s),y) (pureCoordinate u) ≠ 0 := by
      intro h
      apply hDot s hs
      have hFirst : axisPairing p (0,s) (u,0) = 0 := congrArg Prod.fst h
      rw [axisPairing_apply,show gridDot (0 : Grid p) 0 = 0 by simp [gridDot],
        zero_sub,neg_eq_zero] at hFirst
      exact hFirst
    rcases hSlot s with h | h
    · exact ⟨pureCoordinate u,hu,hr,by simp [h,pureCoordinate]⟩
    · refine ⟨-pureCoordinate u,hNeg _ hu,?_,by simp [h,pureCoordinate]⟩
      simpa only [map_neg,neg_ne_zero] using hr
  apply HasCover.of_involution f
  · rintro x ⟨hy,hs,ht⟩
    by_cases h : x.1.1 = 0
    · exact ⟨hy,hs,Or.inr (if_pos h)⟩
    · exact ⟨hy,hs,Or.inl (if_neg h)⟩
  · rintro ⟨⟨t,s⟩,y⟩ ⟨_,_,ht⟩
    change t = 0 ∨ t = slot s at ht
    rcases ht with rfl | rfl <;> simp [f,hNonzero]
  · rintro ⟨⟨t,s⟩,y⟩ ⟨_,hs,ht⟩
    change t = 0 ∨ t = slot s at ht
    rcases ht with rfl | rfl
    · simpa [f] using forward s y hs
    · simpa [f,hNonzero] using directionStep_symm hPairAlt hNeg (forward s y hs)

private def axisRow (t : Grid p) (x : Grid p × K) : TwoAxisGrid p K :=
  ((t,x.1),x.2)

private theorem cover_axis_row (D : Pairing K C) (Q : Set (TwoAxisGrid p K))
    (hNeg : ∀ q ∈ Q,-q ∈ Q) (t : Grid p) (q : TwoAxisGrid p K)
    (hq : q ∈ Q) (hLane : q.1.1 = 0) (hDot : gridDot t q.1.2 ≠ 0)
    (A : Set (Grid p × K)) (hLocal : HasCover (signedShift (q.1.2,q.2)) A) :
    HasCover (directionStep (productPairing (axisPairing p) D) Q) (axisRow t '' A) := by
  apply hLocal.image (axisRow t)
  · intro x y he
    exact Prod.ext (congrArg (fun z : TwoAxisGrid p K => z.1.2) he)
      (congrArg (fun z : TwoAxisGrid p K => z.2) he)
  · intro x y he
    have hGood : productPairing (axisPairing p) D (axisRow t x) q ≠ 0 := by
      intro hz
      apply hDot
      simpa [axisRow,axisPairing_apply,hLane,gridDot] using congrArg Prod.fst hz
    rcases he with rfl | rfl
    · refine ⟨q,hq,hGood,?_⟩
      exact Prod.ext (Prod.ext (by change t = t + q.1.1; simp [hLane]) rfl) rfl
    · refine ⟨-q,hNeg q hq,?_,?_⟩
      simpa only [map_neg,neg_ne_zero] using hGood
      exact Prod.ext (Prod.ext (by change t = t + -q.1.1; simp [hLane])
        (sub_eq_add_neg _ _)) (sub_eq_add_neg _ _)

private theorem cover_axis_rows (D : Pairing K C) (Q : Set (TwoAxisGrid p K))
    (keep : Grid p → Grid p × K → Prop)
    (hLocal : ∀ t ≠ 0, HasCover (directionStep (productPairing (axisPairing p) D) Q)
      (axisRow t '' {x | keep t x})) :
    HasCover (directionStep (productPairing (axisPairing p) D) Q)
      {x | x.1.1 ≠ 0 ∧ keep x.1.1 (x.1.2,x.2)} := by
  let I := {t : Grid p // t ≠ 0}
  let A (t : I) := axisRow t.1 '' {x | keep t.1 x}
  have hSet : (⋃ t, A t) = {x : TwoAxisGrid p K | x.1.1 ≠ 0 ∧ keep x.1.1 (x.1.2,x.2)} := by
    ext x
    constructor
    · intro hx
      obtain ⟨t,z,hz,rfl⟩ := Set.mem_iUnion.mp hx
      exact ⟨t.2,hz⟩
    · rintro ⟨ht,hk⟩
      exact Set.mem_iUnion.mpr ⟨⟨x.1.1,ht⟩,(x.1.2,x.2),hk,rfl⟩
  rw [← hSet]
  refine HasCover.iUnion_of_disjoint (S := A) (fun t => hLocal t.1 t.2) ?_
  intro i j h
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,_,rfl⟩ ⟨y,_,he⟩
  exact h (Subtype.ext (congrArg (fun z : TwoAxisGrid p K => z.1.1) he).symm)

private theorem slotSide_sign {a d : ℕ} (x : ZMod a) :
    slotSide d x = 1 ∨ slotSide d x = -1 := by
  unfold slotSide
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem two_axis_holes_row_cover {r : ℕ} [Fact p.Prime] [Finite K]
    (hp : 2 < p) (hpo : p % 2 = 1) (hr : r.Prime) (hro : r % 2 = 1)
    (hpr : p ≠ r) (hKill : ∀ y : K,r • y = 0)
    (D : Pairing K (ZMod r)) (Q : Set (TwoAxisGrid p K))
    (hNeg : ∀ q ∈ Q,-q ∈ Q)
    (hSpan : ∀ t ≠ 0, ∃ q ∈ Q, q.1.1 = 0 ∧ gridDot t q.1.2 ≠ 0)
    (S : AddSubgroup K) (u v : TwoAxisGrid p K)
    (hu : u ∈ Q) (hv : v ∈ Q) (hu0 : u.1.1 = 0) (hv0 : v.1.1 = 0)
    (hu1 : u.1.2.1 ≠ 0) (hv2 : v.1.2.2 ≠ 0)
    (t : Grid p) (ht : t ≠ 0) :
    let d₁ := addOrderOf (QuotientAddGroup.mk' S u.2)
    let d₂ := addOrderOf (QuotientAddGroup.mk' S v.2)
    let side₁ (s : Grid p) := slotSide d₁ (s.1 / u.1.2.1)
    let side₂ (s : Grid p) := if v.1.2.1 = 0 then slotSide d₂ (s.2 / v.1.2.2) else 1
    HasCover (directionStep (productPairing (axisPairing p) D) Q) (axisRow t ''
      {x : Grid p × K | ¬ (x.2 ∈ S ∧
        ((x.1.1 ≠ 0 ∧ t = (side₁ x.1,0)) ∨
          (x.1.1 = 0 ∧ x.1.2 ≠ 0 ∧ t = (0,side₂ x.1))))}) := by
  classical
  dsimp only
  let d₁ := addOrderOf (QuotientAddGroup.mk' S u.2)
  let d₂ := addOrderOf (QuotientAddGroup.mk' S v.2)
  let side₁ (s : Grid p) := slotSide d₁ (s.1 / u.1.2.1)
  let side₂ (s : Grid p) := if v.1.2.1 = 0 then slotSide d₂ (s.2 / v.1.2.2) else 1
  change HasCover _ (axisRow t '' {x : Grid p × K | ¬ (x.2 ∈ S ∧
    ((x.1.1 ≠ 0 ∧ t = (side₁ x.1,0)) ∨
      (x.1.1 = 0 ∧ x.1.2 ≠ 0 ∧ t = (0,side₂ x.1))))})
  have hCoprime (y : K) : p.Coprime (addOrderOf y) :=
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
      (fun h => hpr ((Nat.prime_dvd_prime_iff_eq Fact.out hr).mp h))).of_dvd_right
      (addOrderOf_dvd_of_nsmul_eq_zero (hKill y))
  have hOdd (y : K) : addOrderOf y % 2 = 1 :=
    primary_order_odd (k := 1) hr hro y (by simpa using hKill y)
  have hFst : ∀ s, side₁ s ≠ 0 := by
    intro s
    rcases slotSide_sign (d := d₁) (s.1 / u.1.2.1) with h | h <;> simp [side₁,h]
  have hSnd : ∀ s, side₂ s ≠ 0 := by
    intro s
    unfold side₂
    split
    · rcases slotSide_sign (d := d₂) (s.2 / v.1.2.2) with h | h <;> simp [h]
    · simp
  let a₁ := LinearMap.fst (ZMod p) (ZMod p) (ZMod p)
  let a₂ := LinearMap.snd (ZMod p) (ZMod p) (ZMod p)
  by_cases ht₂ : t.2 = 0
  · have ht₁ : t.1 ≠ 0 := fun h => ht (Prod.ext h ht₂)
    have hDetect : gridDot t u.1.2 ≠ 0 := by simp [gridDot,ht₂,ht₁,hu1]
    apply cover_axis_row D Q hNeg t u hu hu0 hDetect
    have hLocal := cover_shift_linear_slots hp hpo a₁ u.1.2 hu1 u.2 S
      (hCoprime u.2) (hOdd u.2) (fun _ => True) (fun _ _ => Iff.rfl) t.1
    simpa [Prod.ext_iff,ht₂,ht₁,a₁,side₁,d₁] using hLocal
  · by_cases ht₁ : t.1 = 0
    · have hDetect : gridDot t v.1.2 ≠ 0 := by simp [gridDot,ht₁,ht₂,hv2]
      apply cover_axis_row D Q hNeg t v hv hv0 hDetect
      by_cases hv₁ : v.1.2.1 = 0
      · have hStay (b : Grid p) (c : ZMod p) : (b + c • v.1.2).1 = 0 ↔ b.1 = 0 := by
          change b.1 + c * v.1.2.1 = 0 ↔ b.1 = 0
          simp [hv₁]
        have hLocal := cover_shift_linear_slots hp hpo a₂ v.1.2 hv2 v.2 S
          (hCoprime v.2) (hOdd v.2) (fun s : Grid p => s.1 = 0) hStay t.2
        simpa [Prod.ext_iff,ht₁,ht₂,hFst,a₂,side₂,hv₁,d₂] using hLocal
      · by_cases hOne : t.2 = 1
        · have hLocal := cover_shift_single_linear_slot hp hpo a₁ v.1.2 hv₁ v.2 S
            (hCoprime v.2) (hOdd v.2) (fun s : Grid p => s.2 ≠ 0)
          simpa [Prod.ext_iff,ht₁,ht₂,hFst,a₁,side₂,hv₁,hOne] using hLocal
        · simpa [Prod.ext_iff,ht₁,ht₂,hFst,side₂,hv₁,hOne] using
            (cover_full_signed_shift (v.1.2,v.2))
    · obtain ⟨q,hq,hq0,hqDot⟩ := hSpan t ht
      apply cover_axis_row D Q hNeg t q hq hq0 hqDot
      simpa [Prod.ext_iff,ht₁,ht₂] using (cover_full_signed_shift (q.1.2,q.2))

/-- Two independent pure coordinate directions and an isotropic transverse
lane suffice, even when the transverse directions have another prime component. -/
theorem cover_two_pure_axes {r : ℕ} [Fact p.Prime] [NeZero r] [Finite K]
    (hp : 2 < p) (hpo : p % 2 = 1) (hr : r.Prime) (hro : r % 2 = 1)
    (hpr : p ≠ r) (hKill : ∀ y : K,r • y = 0)
    (D : Pairing K (ZMod r)) (hAlt : ∀ y,D y y = 0)
    (Q : Set (TwoAxisGrid p K)) (hNeg : ∀ q ∈ Q,-q ∈ Q)
    (hAxis₁ : pureCoordinate (1,0) ∈ Q) (hAxis₂ : pureCoordinate (0,1) ∈ Q)
    (hShape : ∀ q ∈ Q, q.1.1 = 0 ∨ q.2 = 0)
    (hSpan : ∀ t ≠ 0, ∃ q ∈ Q, q.1.1 = 0 ∧ gridDot t q.1.2 ≠ 0) :
    HasCover (directionStep (productPairing (axisPairing p) D) Q)
      (active (productPairing (axisPairing p) D) Q) := by
  classical
  let P := productPairing (axisPairing p) D
  obtain ⟨u,hu,hu0,hu1⟩ := hSpan ((1,0) : Grid p) (by simp [Prod.ext_iff])
  obtain ⟨v,hv,hv0,hv2⟩ := hSpan ((0,1) : Grid p) (by simp [Prod.ext_iff])
  simp only [gridDot,one_mul,zero_mul,add_zero,zero_add] at hu1 hv2
  let S := laneAnnihilator D (twoAxisLaneDirections Q)
  let d₁ := addOrderOf (QuotientAddGroup.mk' S u.2)
  let d₂ := addOrderOf (QuotientAddGroup.mk' S v.2)
  let side₁ (s : Grid p) := slotSide d₁ (s.1 / u.1.2.1)
  let side₂ (s : Grid p) := if v.1.2.1 = 0 then slotSide d₂ (s.2 / v.1.2.2) else 1
  let e₁ (s : Grid p) : Grid p := (side₁ s,0)
  let e₂ (s : Grid p) : Grid p := (0,side₂ s)
  let ok₁ (s : Grid p) := s.1 ≠ 0
  let ok₂ (s : Grid p) := s.1 = 0 ∧ s.2 ≠ 0
  let A : Set (TwoAxisGrid p K) := {x | x.1.1 = 0 ∧ x.2 ∉ S}
  let B₁ := axisSlots S ok₁ e₁
  let B₂ := axisSlots S ok₂ e₂
  let keep (t : Grid p) (x : Grid p × K) := ¬ (x.2 ∈ S ∧
    ((ok₁ x.1 ∧ t = e₁ x.1) ∨ (ok₂ x.1 ∧ t = e₂ x.1)))
  let R : Set (TwoAxisGrid p K) := {x | x.1.1 ≠ 0 ∧ keep x.1.1 (x.1.2,x.2)}
  have hLaneNeg : ∀ q ∈ twoAxisLaneDirections Q, -q ∈ twoAxisLaneDirections Q := by
    rintro _ ⟨q,⟨hq,hq0⟩,rfl⟩
    exact ⟨-q,⟨hNeg q hq,by simpa using hq0⟩,rfl⟩
  have hA : HasCover (directionStep P Q) A := two_axis_center_cover D Q
    (primary_cover (k := 1) hr hro (by intro c; simp [nsmul_eq_mul]) D hAlt _ hLaneNeg)
  have hSigns₁ (s : Grid p) : e₁ s = (1,0) ∨ e₁ s = -(1,0) := by
    rcases slotSide_sign (d := d₁) (s.1 / u.1.2.1) with h | h
    · exact Or.inl (Prod.ext h rfl)
    · exact Or.inr (Prod.ext h (by simp [e₁]))
  have hSigns₂ (s : Grid p) : e₂ s = (0,1) ∨ e₂ s = -(0,1) := by
    by_cases hv₁ : v.1.2.1 = 0
    · rcases slotSide_sign (d := d₂) (s.2 / v.1.2.2) with h | h
      · left
        simp [e₂,side₂,hv₁,h]
      · right
        simp [e₂,side₂,hv₁,h]
    · left
      simp [e₂,side₂,hv₁]
  have hne₁ (s : Grid p) : e₁ s ≠ 0 := by
    rcases hSigns₁ s with h | h <;> simp [h,Prod.ext_iff]
  have hne₂ (s : Grid p) : e₂ s ≠ 0 := by
    rcases hSigns₂ s with h | h <;> simp [h,Prod.ext_iff]
  have hB₁ : HasCover (directionStep P Q) B₁ :=
    two_axis_slots_cover D hAlt Q hNeg _ hAxis₁ S ok₁ e₁ hSigns₁ hne₁
      (by intro s hs; simpa [gridDot,ok₁] using hs)
  have hB₂ : HasCover (directionStep P Q) B₂ :=
    two_axis_slots_cover D hAlt Q hNeg _ hAxis₂ S ok₂ e₂ hSigns₂ hne₂
      (by intro s hs; simpa [gridDot] using hs.2)
  have hR : HasCover (directionStep P Q) R := by
    apply cover_axis_rows D Q keep
    intro t ht
    simpa only [keep,ok₁,ok₂,e₁,e₂,side₁,side₂,d₁,d₂,and_assoc] using
      two_axis_holes_row_cover hp hpo hr hro hpr hKill D Q hNeg hSpan S u v hu hv hu0 hv0
        hu1 hv2 t ht
  have hAB₁ : Disjoint A B₁ := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨_,hy⟩ ⟨hs,_,_⟩
    exact hy hs
  have hAB₂ : Disjoint (A ∪ B₁) B₂ := by
    apply Set.disjoint_left.mpr
    rintro _ (⟨_,hy⟩ | ⟨_,h₁,_⟩) ⟨hs,h₂,_⟩
    · exact hy hs
    · exact h₁ h₂.1
  have hAR : Disjoint ((A ∪ B₁) ∪ B₂) R := by
    apply Set.disjoint_left.mpr
    rintro _ ((⟨ht,_⟩ | ⟨hy,h₁,ht⟩) | ⟨hy,h₂,ht⟩) ⟨h0,hk⟩
    · exact h0 ht
    · exact ht.elim h0 (fun ht => hk ⟨hy,Or.inl ⟨h₁,ht⟩⟩)
    · exact ht.elim h0 (fun ht => hk ⟨hy,Or.inr ⟨h₂,ht⟩⟩)
  have hUnion : HasCover (directionStep P Q) (((A ∪ B₁) ∪ B₂) ∪ R) :=
    (((hA.union hB₁ hAB₁).union hB₂ hAB₂).union hR hAR)
  have hSet : (((A ∪ B₁) ∪ B₂) ∪ R) = active P Q := by
    ext x
    constructor
    · intro hx
      obtain ⟨f,_,_,step⟩ := hUnion
      obtain ⟨q,hq,hq0,_⟩ := step x hx
      exact ⟨q,hq,hq0⟩
    · intro hx
      by_cases ht : x.1.1 = 0
      · by_cases hy : x.2 ∈ S
        · by_cases h₁ : x.1.2.1 = 0
          · have h₂ : x.1.2.2 ≠ 0 := by
              intro h₂
              have hz : x.1 = 0 := Prod.ext ht (Prod.ext h₁ h₂)
              obtain ⟨q,hq,hTest⟩ := hx
              apply hTest
              have hSecond : D x.2 q.2 = 0 := by
                rcases hShape q hq with hq0 | hq0
                · exact hy q.2 ⟨q,⟨hq,hq0⟩,rfl⟩
                · rw [hq0,map_zero]
              simp [P,hz,hSecond]
            exact Or.inl (Or.inr ⟨hy,⟨h₁,h₂⟩,Or.inl ht⟩)
          · exact Or.inl (Or.inl (Or.inr ⟨hy,h₁,Or.inl ht⟩))
        · exact Or.inl (Or.inl (Or.inl ⟨ht,hy⟩))
      · by_cases hk : keep x.1.1 (x.1.2,x.2)
        · exact Or.inr ⟨ht,hk⟩
        · change ¬ ¬ (x.2 ∈ S ∧ ((ok₁ x.1.2 ∧ x.1.1 = e₁ x.1.2) ∨
              (ok₂ x.1.2 ∧ x.1.1 = e₂ x.1.2))) at hk
          rcases not_not.mp hk with ⟨hy,⟨h₁,hEq⟩ | ⟨h₂,hEq⟩⟩
          · exact Or.inl (Or.inl (Or.inr ⟨hy,h₁,Or.inr hEq⟩))
          · exact Or.inl (Or.inr ⟨hy,h₂,Or.inr hEq⟩)
  rw [← hSet]
  exact hUnion

end NonorthogonalSums

#print axioms NonorthogonalSums.cover_two_pure_axes
