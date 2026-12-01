import CrossedRowCovers

namespace NonorthogonalSums

abbrev CrossedPair (p r : ℕ) := ZMod p × ZMod r
abbrev CrossedSide (p r : ℕ) := CrossedPair p r × CrossedPair p r
abbrev CrossedGrid (p r : ℕ) := CrossedSide p r × CrossedSide p r

variable {p r : ℕ}

def crossAxis₁ : CrossedSide p r := ((1,1),0)
def crossAxis₂ : CrossedSide p r := (0,(1,1))

def crossedDetect₁ (s : CrossedSide p r) : Prop := s.1.1 ≠ 0 ∨ s.2.2 ≠ 0
def crossedDetect₂ (s : CrossedSide p r) : Prop := s.2.1 ≠ 0 ∨ s.1.2 ≠ 0

def crossedMatchStep (x y : CrossedGrid p r) : Prop :=
  (x.1.2.1 = 0 ∧ crossedDetect₁ x.2 ∧ signedShift (crossAxis₁,0) x y) ∨
  (x.1.1.1 = 0 ∧ crossedDetect₂ x.2 ∧ signedShift (crossAxis₂,0) x y) ∨
  (crossedDetect₁ x.1 ∧ signedShift (0,crossAxis₁) x y) ∨
  (crossedDetect₂ x.1 ∧ signedShift (0,crossAxis₂) x y)

theorem crossed_detect_of_ne_zero {s : CrossedSide p r} (h : s ≠ 0) :
    crossedDetect₁ s ∨ crossedDetect₂ s := by
  unfold crossedDetect₁ crossedDetect₂
  by_contra! hn
  exact h (Prod.ext (Prod.ext hn.1.1 hn.2.2) (Prod.ext hn.2.1 hn.1.2))

private theorem cross_fixed_first_layer (t : CrossedSide p r)
    (keep : CrossedPair p r → CrossedPair p r → Prop)
    (hDetect : crossedDetect₁ t)
    (hSlice : ∀ fixed, HasCover (@diagonalStep p r) {x | keep x fixed}) :
    HasCover crossedMatchStep {x : CrossedGrid p r | x.1 = t ∧ keep x.2.1 x.2.2} := by
  let f (fixed v : CrossedPair p r) : CrossedGrid p r := (t,(v,fixed))
  let A (fixed : CrossedPair p r) := f fixed '' {x | keep x fixed}
  have hLocal (fixed : CrossedPair p r) : HasCover crossedMatchStep (A fixed) := by
    apply (hSlice fixed).image (f fixed)
    · intro x y h
      exact congrArg (fun z : CrossedGrid p r => z.2.1) h
    · intro x y h
      refine Or.inr (Or.inr (Or.inl ⟨hDetect,?_⟩))
      rcases h with rfl | rfl
      · left
        simp [f,crossAxis₁]
      · right
        simp [f,crossAxis₁]
  have hSet : (⋃ fixed, A fixed) = {x : CrossedGrid p r | x.1 = t ∧ keep x.2.1 x.2.2} := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,z,hz,rfl⟩ := Set.mem_iUnion.mp hx
      exact ⟨rfl,hz⟩
    · rintro ⟨ht,hk⟩
      exact Set.mem_iUnion.mpr ⟨x.2.2,x.2.1,hk,Prod.ext ht.symm rfl⟩
  rw [← hSet]
  refine HasCover.iUnion_of_disjoint (S := A) hLocal ?_
  intro i j h
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,_,rfl⟩ ⟨y,_,he⟩
  exact h (congrArg (fun z : CrossedGrid p r => z.2.2) he).symm

private theorem cross_fixed_second_layer (t : CrossedSide p r)
    (keep : CrossedPair p r → CrossedPair p r → Prop)
    (hDetect : crossedDetect₂ t)
    (hSlice : ∀ fixed, HasCover (@diagonalStep p r) {x | keep fixed x}) :
    HasCover crossedMatchStep {x : CrossedGrid p r | x.1 = t ∧ keep x.2.1 x.2.2} := by
  let f (fixed v : CrossedPair p r) : CrossedGrid p r := (t,(fixed,v))
  let A (fixed : CrossedPair p r) := f fixed '' {x | keep fixed x}
  have hLocal (fixed : CrossedPair p r) : HasCover crossedMatchStep (A fixed) := by
    apply (hSlice fixed).image (f fixed)
    · intro x y h
      exact congrArg (fun z : CrossedGrid p r => z.2.2) h
    · intro x y h
      refine Or.inr (Or.inr (Or.inr ⟨hDetect,?_⟩))
      rcases h with rfl | rfl
      · left
        simp [f,crossAxis₂]
      · right
        simp [f,crossAxis₂]
  have hSet : (⋃ fixed, A fixed) = {x : CrossedGrid p r | x.1 = t ∧ keep x.2.1 x.2.2} := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,z,hz,rfl⟩ := Set.mem_iUnion.mp hx
      exact ⟨rfl,hz⟩
    · rintro ⟨ht,hk⟩
      exact Set.mem_iUnion.mpr ⟨x.2.1,x.2.2,hk,Prod.ext ht.symm rfl⟩
  rw [← hSet]
  refine HasCover.iUnion_of_disjoint (S := A) hLocal ?_
  intro i j h
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,_,rfl⟩ ⟨y,_,he⟩
  exact h (congrArg (fun z : CrossedGrid p r => z.2.1) he).symm

private def crossedSlots
    (ok : CrossedSide p r → Prop) (slot : CrossedSide p r → CrossedSide p r) :
    Set (CrossedGrid p r) :=
  {x | ok x.2 ∧ (x.1 = 0 ∨ x.1 = slot x.2)}

private theorem crossed_slot_cover (u : CrossedSide p r)
    (ok : CrossedSide p r → Prop) (slot : CrossedSide p r → CrossedSide p r)
    (hSign : ∀ s, slot s = u ∨ slot s = -u) (hNonzero : ∀ s, slot s ≠ 0)
    (hMove : ∀ t s y, (t = 0 ∨ t = slot s) → ok s →
      signedShift (u,0) (t,s) y → crossedMatchStep (t,s) y) :
    HasCover crossedMatchStep (crossedSlots ok slot) := by
  classical
  let f (x : CrossedGrid p r) := (if x.1 = 0 then slot x.2 else 0,x.2)
  apply HasCover.of_involution f
  · rintro x ⟨hs,ht⟩
    by_cases h : x.1 = 0
    · exact ⟨hs,Or.inr (if_pos h)⟩
    · exact ⟨hs,Or.inl (if_neg h)⟩
  · rintro ⟨t,s⟩ ⟨_,ht⟩
    change t = 0 ∨ t = slot s at ht
    rcases ht with rfl | rfl <;> simp [f,hNonzero]
  · rintro ⟨t,s⟩ ⟨hs,ht⟩
    change t = 0 ∨ t = slot s at ht
    rcases ht with rfl | rfl
    · apply hMove _ _ _ (Or.inl rfl) hs
      rcases hSign s with h | h
      · exact Or.inl (by simp [f,h])
      · exact Or.inr (by simp [f,h])
    · apply hMove _ _ _ (Or.inr rfl) hs
      rcases hSign s with h | h
      · exact Or.inr (by simp [f,h])
      · exact Or.inl (by simp [f,h])

private def crossedSlot₁ (c : ZMod p) : CrossedSide p r :=
  ((c,if c = 1 then 1 else -1),0)

private def crossedSlot₂ (c : ZMod p) : CrossedSide p r :=
  (0,(c,if c = 1 then 1 else -1))

private theorem crossed_slot₁_sign [Fact (2 < p)] {c : ZMod p}
    (hc : c = 1 ∨ c = -1) :
    (crossedSlot₁ (r := r) c = crossAxis₁ ∨ crossedSlot₁ (r := r) c = -crossAxis₁) := by
  rcases hc with rfl | rfl
  · exact Or.inl (by simp [crossedSlot₁,crossAxis₁])
  · exact Or.inr (by simp [crossedSlot₁,crossAxis₁,ZMod.neg_one_ne_one])

private theorem crossed_slot₂_sign [Fact (2 < p)] {c : ZMod p}
    (hc : c = 1 ∨ c = -1) :
    (crossedSlot₂ (r := r) c = crossAxis₂ ∨ crossedSlot₂ (r := r) c = -crossAxis₂) := by
  rcases hc with rfl | rfl
  · exact Or.inl (by simp [crossedSlot₂,crossAxis₂])
  · exact Or.inr (by simp [crossedSlot₂,crossAxis₂,ZMod.neg_one_ne_one])

private theorem crossed_match_rows (keep : CrossedSide p r → CrossedSide p r → Prop)
    (hLocal : ∀ t ≠ 0, HasCover crossedMatchStep
      {x : CrossedGrid p r | x.1 = t ∧ keep t x.2}) :
    HasCover crossedMatchStep {x : CrossedGrid p r | x.1 ≠ 0 ∧ keep x.1 x.2} := by
  let I := {t : CrossedSide p r // t ≠ 0}
  let A (t : I) : Set (CrossedGrid p r) := {x | x.1 = t.1 ∧ keep t.1 x.2}
  have hSet : (⋃ t, A t) = {x : CrossedGrid p r | x.1 ≠ 0 ∧ keep x.1 x.2} := by
    ext x
    constructor
    · intro hx
      obtain ⟨t,he,hk⟩ := Set.mem_iUnion.mp hx
      exact ⟨fun h => t.2 (he.symm.trans h),by rw [he]; exact hk⟩
    · rintro ⟨ht,hk⟩
      exact Set.mem_iUnion.mpr ⟨⟨x.1,ht⟩,rfl,hk⟩
  rw [← hSet]
  refine HasCover.iUnion_of_disjoint (S := A) (fun t => hLocal t.1 t.2) ?_
  intro i j h
  apply Set.disjoint_left.mpr
  rintro x ⟨hi,_⟩ ⟨hj,_⟩
  exact h (Subtype.ext (hi.symm.trans hj))

private theorem crossed_slot₁_eq [Fact (2 < p)] (t : CrossedSide p r) {c : ZMod p}
    (ht : t = crossAxis₁ ∨ t = -crossAxis₁) (hc : c = 1 ∨ c = -1) :
    t = crossedSlot₁ c ↔ t.1.1 = c := by
  have hPosNeNeg : (1 : ZMod p) ≠ -1 := Ne.symm ZMod.neg_one_ne_one
  rcases ht with rfl | rfl <;> rcases hc with rfl | rfl <;>
    simp [crossedSlot₁,crossAxis₁,Prod.ext_iff,ZMod.neg_one_ne_one,hPosNeNeg]

private theorem crossed_slot₂_eq [Fact (2 < p)] (t : CrossedSide p r) {c : ZMod p}
    (ht : t = crossAxis₂ ∨ t = -crossAxis₂) (hc : c = 1 ∨ c = -1) :
    t = crossedSlot₂ c ↔ t.2.1 = c := by
  have hPosNeNeg : (1 : ZMod p) ≠ -1 := Ne.symm ZMod.neg_one_ne_one
  rcases ht with rfl | rfl <;> rcases hc with rfl | rfl <;>
    simp [crossedSlot₂,crossAxis₂,Prod.ext_iff,ZMod.neg_one_ne_one,hPosNeNeg]

/-- The two mixed matchings cross in the second prime. The four signed
axes cover the resulting graph on all nonzero coefficient vectors. -/
theorem cover_crossed_matchings {p r : ℕ}
    [NeZero p] [NeZero r] [NeZero (p*r)] [Nontrivial (ZMod p)]
    (cop : p.Coprime r) (hp : 2 < p) (hr : 0 < r) (hpo : p % 2 = 1) (hro : r % 2 = 1)
    (σ : (r : ZMod p) ≠ 0) :
    HasCover (@crossedMatchStep p r) {x | x ≠ 0} := by
  classical
  let : Fact (2 < p) := ⟨hp⟩
  let side₁ (s : CrossedSide p r) := crossedFirstSide (s.2.2 ≠ 0) s.1.1
  let side₂ (s : CrossedSide p r) := crossedSecondSide r (s.1.2 ≠ 0) s.2.1
  let e₁ (s : CrossedSide p r) := crossedSlot₁ (r := r) (side₁ s)
  let e₂ (s : CrossedSide p r) := crossedSlot₂ (r := r) (side₂ s)
  let eligible (s : CrossedSide p r) := ¬ crossedDetect₁ s ∧ crossedDetect₂ s
  let A := crossedSlots crossedDetect₁ e₁
  let B := crossedSlots eligible e₂
  let keep (t s : CrossedSide p r) := ¬ ((crossedDetect₁ s ∧ t = e₁ s) ∨ (eligible s ∧ t = e₂ s))
  let R : Set (CrossedGrid p r) := {x | x.1 ≠ 0 ∧ keep x.1 x.2}
  have side₁_sign (s : CrossedSide p r) : side₁ s = 1 ∨ side₁ s = -1 := by
    unfold side₁ crossedFirstSide
    split <;> simp
  have side₂_sign (s : CrossedSide p r) : side₂ s = 1 ∨ side₂ s = -1 := by
    unfold side₂ crossedSecondSide
    split
    · simp
    · unfold slotSide
      split <;> simp
  have hSign₁ (s : CrossedSide p r) : e₁ s = crossAxis₁ ∨ e₁ s = -crossAxis₁ :=
    crossed_slot₁_sign (side₁_sign s)
  have hSign₂ (s : CrossedSide p r) : e₂ s = crossAxis₂ ∨ e₂ s = -crossAxis₂ :=
    crossed_slot₂_sign (side₂_sign s)
  have hne₁ (s : CrossedSide p r) : e₁ s ≠ 0 := by
    rcases hSign₁ s with h | h <;> simp [h,crossAxis₁,Prod.ext_iff]
  have hne₂ (s : CrossedSide p r) : e₂ s ≠ 0 := by
    rcases hSign₂ s with h | h <;> simp [h,crossAxis₂,Prod.ext_iff]
  have hA : HasCover crossedMatchStep A := by
    apply crossed_slot_cover _ _ _ hSign₁ hne₁
    rintro t s y (rfl | rfl) hs hm
    · exact Or.inl ⟨rfl,hs,hm⟩
    · exact Or.inl ⟨rfl,hs,hm⟩
  have hB : HasCover crossedMatchStep B := by
    apply crossed_slot_cover _ _ _ hSign₂ hne₂
    rintro t s y (rfl | rfl) hs hm
    · exact Or.inr (Or.inl ⟨rfl,hs.2,hm⟩)
    · exact Or.inr (Or.inl ⟨rfl,hs.2,hm⟩)
  have hR : HasCover crossedMatchStep R := by
    apply crossed_match_rows keep
    intro t ht
    by_cases h₁ : t = crossAxis₁ ∨ t = -crossAxis₁
    · have hDetect : crossedDetect₁ t := by
        rcases h₁ with rfl | rfl <;> simp [crossedDetect₁,crossAxis₁]
      have hOther (s : CrossedSide p r) : t ≠ e₂ s := by
        intro h
        have he := congrArg (fun x : CrossedSide p r => x.1.1) h
        rcases h₁ with rfl | rfl <;> simp [crossAxis₁,e₂,crossedSlot₂] at he
      apply cross_fixed_first_layer t (fun x fixed => keep t (x,fixed)) hDetect
      intro fixed
      have hSet : {x : CrossedPair p r | keep t (x,fixed)} =
          {x | ¬ ((fixed.2 ≠ 0 ∨ x.1 ≠ 0) ∧ t.1.1 = crossedFirstSide (fixed.2 ≠ 0) x.1)} := by
        ext x
        have hEq : t = e₁ (x,fixed) ↔ t.1.1 = side₁ (x,fixed) := crossed_slot₁_eq t h₁ (side₁_sign _)
        simp [keep,hEq,hOther,crossedDetect₁,side₁,or_comm]
      rw [hSet]
      exact crossed_first_row_cover hp hpo _ _
    · by_cases h₂ : t = crossAxis₂ ∨ t = -crossAxis₂
      · have hDetect : crossedDetect₂ t := by
          rcases h₂ with rfl | rfl <;> simp [crossedDetect₂,crossAxis₂]
        have hOther (s : CrossedSide p r) : t ≠ e₁ s := fun h => h₁
          ((hSign₁ s).imp (h.trans) (h.trans))
        apply cross_fixed_second_layer t (fun fixed x => keep t (fixed,x)) hDetect
        intro fixed
        by_cases hFixed : fixed.1 = 0
        · have hSet : {x : CrossedPair p r | keep t (fixed,x)} =
              {x | ¬ (x.2 = 0 ∧ (fixed.2 ≠ 0 ∨ x.1 ≠ 0) ∧
                t.2.1 = crossedSecondSide r (fixed.2 ≠ 0) x.1)} := by
            ext x
            have hEq : t = e₂ (fixed,x) ↔ t.2.1 = side₂ (fixed,x) :=
              crossed_slot₂_eq t h₂ (side₂_sign _)
            simp [keep,hEq,hOther,eligible,crossedDetect₁,crossedDetect₂,hFixed,side₂,or_comm,and_assoc]
          rw [hSet]
          exact crossed_second_row_cover cop hp hr hpo hro σ _ _
        · have hSet : {x : CrossedPair p r | keep t (fixed,x)} = Set.univ := by
            ext x
            simp [keep,hOther,eligible,crossedDetect₁,hFixed]
          rw [hSet]
          exact diagonal_full_cover
      · have hOther₁ (s : CrossedSide p r) : t ≠ e₁ s := fun h => h₁
          ((hSign₁ s).imp (h.trans) (h.trans))
        have hOther₂ (s : CrossedSide p r) : t ≠ e₂ s := fun h => h₂
          ((hSign₂ s).imp (h.trans) (h.trans))
        have hAll : ∀ s, keep t s := by simp [keep,hOther₁,hOther₂]
        have hSet : {x : CrossedGrid p r | x.1 = t ∧ keep t x.2} =
            {x | x.1 = t ∧ True} := by
          ext x
          simp [hAll]
        rw [hSet]
        rcases crossed_detect_of_ne_zero ht with h | h
        · apply cross_fixed_first_layer t (fun _ _ => True) h
          intro fixed
          simpa using (@diagonal_full_cover p r)
        · apply cross_fixed_second_layer t (fun _ _ => True) h
          intro fixed
          simpa using (@diagonal_full_cover p r)
  have hAB : Disjoint A B := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨h,_⟩ ⟨⟨hn,_⟩,_⟩
    exact hn h
  have hABR : Disjoint (A ∪ B) R := by
    apply Set.disjoint_left.mpr
    rintro _ (⟨ha,he⟩ | ⟨hb,he⟩) ⟨ht,hk⟩
    · exact he.elim ht (fun he => hk (Or.inl ⟨ha,he⟩))
    · exact he.elim ht (fun he => hk (Or.inr ⟨hb,he⟩))
  have hSet : (A ∪ B) ∪ R = {x : CrossedGrid p r | x ≠ 0} := by
    ext x
    constructor
    · rintro ((⟨ha,_⟩ | ⟨hb,_⟩) | ⟨ht,_⟩) hx
      · have hs := congrArg (fun z : CrossedGrid p r => z.2) hx
        change crossedDetect₁ x.2 at ha
        rw [hs] at ha
        simp [crossedDetect₁] at ha
      · have hs := congrArg (fun z : CrossedGrid p r => z.2) hx
        have h := hb.2
        change crossedDetect₂ x.2 at h
        rw [hs] at h
        simp [crossedDetect₂] at h
      · exact ht (congrArg (fun z : CrossedGrid p r => z.1) hx)
    · intro hx
      by_cases ht : x.1 = 0
      · have hs : x.2 ≠ 0 := fun h => hx (Prod.ext ht h)
        by_cases h : crossedDetect₁ x.2
        · exact Or.inl (Or.inl ⟨h,Or.inl ht⟩)
        · exact Or.inl (Or.inr ⟨⟨h,(crossed_detect_of_ne_zero hs).resolve_left h⟩,Or.inl ht⟩)
      · by_cases hk : keep x.1 x.2
        · exact Or.inr ⟨ht,hk⟩
        · change ¬ ¬ (_ ∨ _) at hk
          rcases not_not.mp hk with ⟨h,he⟩ | ⟨h,he⟩
          · exact Or.inl (Or.inl ⟨h,Or.inr he⟩)
          · exact Or.inl (Or.inr ⟨h,Or.inr he⟩)
  rw [← hSet]
  exact (hA.union hB hAB).union hR hABR

end NonorthogonalSums

#print axioms NonorthogonalSums.crossed_detect_of_ne_zero
#print axioms NonorthogonalSums.cover_crossed_matchings
