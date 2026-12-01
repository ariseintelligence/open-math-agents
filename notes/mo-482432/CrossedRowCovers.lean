import AffineRowCover

namespace NonorthogonalSums

/-- The uncovered part of a simultaneous cyclic shift can be matched after
deleting one entire level of an odd coordinate. -/
theorem diagonal_cover_except_second {a b : ℕ} [NeZero b] (hb : b % 2 = 1) (c : ZMod b) :
    HasCover (@diagonalStep a b) {x | x.2 ≠ c} := by
  classical
  obtain ⟨g,hMap,hInj,hMove⟩ := unit_cycle_single_hole hb c
  let f (x : ZMod a × ZMod b) :=
    (if g x.2 = x.2 + 1 then x.1 + 1 else x.1 - 1,g x.2)
  refine ⟨f,fun x hx => hMap hx,?_,?_⟩
  · intro x hx y hy he
    have hSecond : x.2 = y.2 :=
      hInj hx hy (congrArg (fun z : ZMod a × ZMod b => z.2) he)
    apply Prod.ext _ hSecond
    have hFirst := congrArg (fun z : ZMod a × ZMod b => z.1) he
    change (if g x.2 = x.2+1 then x.1+1 else x.1-1) =
      (if g y.2 = y.2+1 then y.1+1 else y.1-1) at hFirst
    rw [hSecond] at hFirst
    by_cases hp : g y.2 = y.2+1
    · exact add_right_cancel (by simpa only [if_pos hp] using hFirst)
    · exact sub_left_inj.mp (by simpa only [if_neg hp] using hFirst)
  · intro x hx
    by_cases hp : g x.2 = x.2+1
    · exact Or.inl (Prod.ext (if_pos hp) hp)
    · obtain hp' | hn := hMove x.2 hx
      · exact (hp hp').elim
      · exact Or.inr (Prod.ext (if_neg hp) hn)

theorem diagonal_cover_except_first {a b : ℕ} [NeZero a] (ha : a % 2 = 1) (c : ZMod a) :
    HasCover (@diagonalStep a b) {x | x.1 ≠ c} := by
  let e := Equiv.prodComm (ZMod b) (ZMod a)
  have hSet : e '' {x : ZMod b × ZMod a | x.2 ≠ c} = {x : ZMod a × ZMod b | x.1 ≠ c} := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy
    · intro hx
      exact ⟨(x.2,x.1),hx,rfl⟩
  rw [← hSet]
  apply (diagonal_cover_except_second (a := b) ha c).image e e.injective
  rintro x y (rfl | rfl)
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem diagonal_cover_two_first_levels {a b : ℕ} [Nontrivial (ZMod a)] :
    HasCover (@diagonalStep a b) {x | x.1 = 0 ∨ x.1 = 1} := by
  classical
  let f (x : ZMod a × ZMod b) := if x.1 = 0 then x + (1,1) else x - (1,1)
  apply HasCover.of_involution f
  · rintro x (h | h)
    · right
      simp [f,h]
    · left
      simp [f,h,one_ne_zero]
  · rintro x (h | h)
    · have hp : (x+(1,1)).1 = 1 := by simp [h]
      have hn : (x+(1,1)).1 ≠ 0 := hp.trans_ne one_ne_zero
      simp only [f,if_pos h,if_neg hn,add_sub_cancel_right]
    · have hn : x.1 ≠ 0 := h.trans_ne one_ne_zero
      have hp : (x-(1,1)).1 = 0 := by simp [h]
      simp only [f,if_neg hn,if_pos hp,sub_add_cancel]
  · intro x _
    by_cases h : x.1 = 0
    · exact Or.inl (if_pos h)
    · exact Or.inr (if_neg h)

def crossedFirstSide {a : ℕ} (other : Prop) [Decidable other] (s : ZMod a) : ZMod a :=
  if other ∨ s = 1 then 1 else -1

theorem crossed_first_row_cover {a b : ℕ} [NeZero a] [Nontrivial (ZMod a)]
    (ha : 2 < a) (haOdd : a % 2 = 1) (other : Prop) [Decidable other] (t : ZMod a) :
    HasCover (@diagonalStep a b)
      {x | ¬ ((other ∨ x.1 ≠ 0) ∧ t = crossedFirstSide other x.1)} := by
  let : Fact (2 < a) := ⟨ha⟩
  have hSign : (-1 : ZMod a) ≠ 1 := ZMod.neg_one_ne_one
  by_cases h : other
  · by_cases ht : t = 1
    · simpa [crossedFirstSide,h,ht] using (HasCover.empty (R := @diagonalStep a b))
    · simpa [crossedFirstSide,h,ht] using (@diagonal_full_cover a b)
  · by_cases hp : t = 1
    · have hSet : {x : ZMod a × ZMod b | ¬ ((other ∨ x.1 ≠ 0) ∧
          t = crossedFirstSide other x.1)} = {x | x.1 ≠ 1} := by
        ext x
        by_cases hx : x.1 = 1 <;> simp [crossedFirstSide,h,hp,hx,hSign.symm]
      rw [hSet]
      exact diagonal_cover_except_first haOdd 1
    · by_cases hn : t = -1
      · have hSet : {x : ZMod a × ZMod b | ¬ ((other ∨ x.1 ≠ 0) ∧
            t = crossedFirstSide other x.1)} = {x | x.1 = 0 ∨ x.1 = 1} := by
          ext x
          by_cases hx : x.1 = 1 <;> simp [crossedFirstSide,h,hn,hx,hSign]
        rw [hSet]
        exact diagonal_cover_two_first_levels
      · have hSet : {x : ZMod a × ZMod b | ¬ ((other ∨ x.1 ≠ 0) ∧
            t = crossedFirstSide other x.1)} = Set.univ := by
          ext x
          by_cases hx : x.1 = 1 <;> simp [crossedFirstSide,h,hp,hn,hx]
        rw [hSet]
        exact diagonal_full_cover

def crossedSecondSide {a : ℕ} (b : ℕ) (other : Prop) [Decidable other] (s : ZMod a) : ZMod a :=
  if other then 1 else slotSide b s

theorem crossed_second_row_cover {a b : ℕ} [NeZero (a*b)] [NeZero b] [Nontrivial (ZMod a)]
    (cop : a.Coprime b) (ha : 2 < a) (hb : 0 < b) (haOdd : a % 2 = 1) (hbOdd : b % 2 = 1)
    (σ : (b : ZMod a) ≠ 0) (other : Prop) [Decidable other] (t : ZMod a) :
    HasCover (@diagonalStep a b)
      {x | ¬ (x.2 = 0 ∧ (other ∨ x.1 ≠ 0) ∧ t = crossedSecondSide b other x.1)} := by
  by_cases h : other
  · by_cases ht : t = 1
    · simpa [crossedSecondSide,h,ht] using (diagonal_cover_except_second (a := a) hbOdd (0 : ZMod b))
    · simpa [crossedSecondSide,h,ht] using (@diagonal_full_cover a b)
  · simpa [crossedSecondSide,h] using crt_row_cover cop ha hb haOdd hbOdd σ t (0 : ZMod b)

end NonorthogonalSums

#print axioms NonorthogonalSums.diagonal_cover_except_second
#print axioms NonorthogonalSums.diagonal_cover_except_first
#print axioms NonorthogonalSums.diagonal_cover_two_first_levels
#print axioms NonorthogonalSums.crossed_first_row_cover
#print axioms NonorthogonalSums.crossed_second_row_cover
