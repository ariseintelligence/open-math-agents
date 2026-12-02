import ThreeRowBoard

namespace NonorthogonalSums

set_option maxHeartbeats 1700000 in
/-- Cover a three-row region with arbitrary full or absent middle rows.
The shifts of the two directions may differ in the spectator group. -/
theorem cover_three_shifted_rows {H : Type*} [AddCommGroup H] [Finite H]
    (R : Grid 3 × H → Grid 3 × H → Prop)
    (symm : ∀ ⦃x y⦄, R x y → R y x)
    (J M : Set H) (k l : H) (b : ZMod 3) (hb : b ≠ 0)
    (hk : ∀ h, h+k ∈ J ↔ h ∈ J) (hl : ∀ h, h+l ∈ J ↔ h ∈ J)
    (horizontal : ∀ (x z y : ZMod 3) (h : H), x ≠ z → y ≠ 0 → R ((x,y),h) ((z,y),h))
    (vStep : ∀ (x : ZMod 3) (h : H), x ≠ 0 → h ∈ J →
      R ((x,0),h) ((x,1),h+k) ∧ R ((x,0),h) ((x,-1),h-k))
    (wStep : ∀ (x : ZMod 3) (h : H), x+b ≠ 0 → h ∈ J →
      R ((x,0),h) ((x+b,1),h+l) ∧ R ((x,0),h) ((x-b,-1),h-l)) :
    HasCover R {x | x.2 ∈ J ∧ (x.1.2 ≠ 0 ∨ x.2 ∈ M)} := by
  classical
  let I := {h : H // h ∈ J}
  let : Fintype I := Fintype.ofFinite I
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hmK (h : H) : h-k ∈ J ↔ h ∈ J := by simpa using (hk (h-k)).symm
  have hmL (h : H) : h-l ∈ J ↔ h ∈ J := by simpa using (hl (h-l)).symm
  let σ : I ≃ I :=
    { toFun := fun h => ⟨h.1+l-k,(hmK _).mpr ((hl _).mpr h.2)⟩
      invFun := fun h => ⟨h.1+k-l,(hmL _).mpr ((hk _).mpr h.2)⟩
      left_inv := fun h => Subtype.ext (by dsimp; abel)
      right_inv := fun h => Subtype.ext (by dsimp; abel) }
  let row : Fin 3 ≃ ZMod 3 := (ZMod.finEquiv 3).toEquiv
  have r0 : row 0 = 0 := by decide
  have r1 : row 1 = 1 := by decide
  have r2 : row 2 = -1 := by decide
  have rZero (i : Fin 3) : row i = 0 ↔ i = 0 := by rw [← r0]; exact row.injective.eq_iff
  let off (i : Fin 3) : H := if i = 1 then k else if i = 2 then -k else 0
  have stable (i : Fin 3) (h : H) : h+off i ∈ J ↔ h ∈ J := by
    fin_cases i <;> simp [off,hk,hmK,← sub_eq_add_neg]
  let F (s : ThreeRowBoard I) : Grid 3 × H :=
    ((b * row s.1.2,row s.1.1),s.2.1 + off s.1.1)
  have FInj : Function.Injective F := by
    rintro ⟨⟨i,a⟩,h⟩ ⟨⟨j,c⟩,t⟩ he
    have hy : i = j := row.injective (congrArg (fun z : Grid 3 × H => z.1.2) he)
    have hx : a = c := row.injective (mul_left_cancel₀ hb (congrArg (fun z : Grid 3 × H => z.1.1) he))
    subst j
    subst c
    have ht : h = t := Subtype.ext (add_right_cancel (congrArg Prod.snd he))
    subst t
    rfl
  have Fmid (a : Fin 3) (h : I) : F ((0,a),h) = ((b*row a,0),h.1) := by
    simp [F,off,r0]
  have Fhigh (a : Fin 3) (h : I) : F ((1,a),h) = ((b*row a,1),h.1+k) := by
    simp [F,off,r1]
  have Flow (a : Fin 3) (h : I) : F ((2,a),h) = ((b*row a,-1),h.1-k) := by
    simp [F,off,r2,sub_eq_add_neg]
  have hσ (h : I) : (σ h).1+k = h.1+l := by simp [σ]
  have hσsymm (h : I) : (σ.symm h).1-k = h.1-l := by
    change h.1+k-l-k = h.1-l
    abel
  let S : Set I := {h | h.1 ∈ M}
  let P (x y : ThreeRowBoard I) := R (F x) (F y)
  have cover : HasCover P {x | x.1.1 ≠ 0 ∨ x.2 ∈ S} := by
    apply cover_three_row_board S σ P (fun _ _ he => symm he)
    · intro i a c h hi hc
      exact horizontal _ _ _ _ (fun he => hc (row.injective (mul_left_cancel₀ hb he)))
        (fun he => hi ((rZero i).mp he))
    · intro h _
      rw [show P ((0,0),h) ((1,1),σ h) = R (F ((0,0),h)) (F ((1,1),σ h)) from rfl,
        show P ((0,0),h) ((2,2),σ.symm h) = R (F ((0,0),h)) (F ((2,2),σ.symm h)) from rfl,
        Fmid,Fhigh,Flow,hσ,hσsymm,r0,r1,r2]
      simpa using wStep 0 h.1 (by simpa using hb) h.2
    · intro h _
      change R (F ((0,1),h)) (F ((2,1),h)) ∧ R (F ((0,1),h)) (F ((2,0),σ.symm h))
      rw [Fmid,Flow,Flow,hσsymm,r0,r1]
      have hSum : b+b ≠ 0 := by
        have hTwo : (2 : ZMod 3) ≠ 0 := by decide
        simpa only [two_mul] using mul_ne_zero hTwo hb
      simpa using And.intro (vStep b h.1 hb h.2).2 (wStep b h.1 hSum h.2).2
    · intro h _
      change R (F ((0,2),h)) (F ((1,2),h)) ∧ R (F ((0,2),h)) (F ((2,2),h))
      rw [Fmid,Fhigh,Flow,r2]
      simpa using vStep (-b) h.1 (neg_ne_zero.mpr hb) h.2
  have hImage : F '' {x | x.1.1 ≠ 0 ∨ x.2 ∈ S} =
      {x | x.2 ∈ J ∧ (x.1.2 ≠ 0 ∨ x.2 ∈ M)} := by
    ext x
    constructor
    · rintro ⟨⟨⟨i,a⟩,h⟩,hi,rfl⟩
      refine ⟨(stable i h.1).mpr h.2,?_⟩
      by_cases hz : i = 0
      · subst i
        rw [Fmid]
        exact Or.inr (hi.resolve_left (not_not.mpr rfl))
      · exact Or.inl (fun he => hz ((rZero i).mp he))
    · rintro ⟨hx,ha⟩
      let i := row.symm x.1.2
      let a := row.symm (b⁻¹*x.1.1)
      let h := x.2-off i
      have hh : h ∈ J := (stable i h).mp (by simpa [h] using hx)
      have he : F ((i,a),(⟨h,hh⟩ : I)) = x := by
        refine Prod.ext (Prod.ext ?_ (row.apply_symm_apply _)) ?_
        · change b*row (row.symm (b⁻¹*x.1.1)) = x.1.1
          rw [row.apply_symm_apply,← mul_assoc,mul_inv_cancel₀ hb,one_mul]
        · simp [F,h]
      refine ⟨((i,a),⟨h,hh⟩),?_,he⟩
      change i ≠ 0 ∨ h ∈ M
      by_cases hi : i = 0
      · have hy : x.1.2 = 0 := (row.apply_symm_apply x.1.2).symm.trans ((congrArg row hi).trans r0)
        right
        simpa [h,hi,off] using ha.resolve_left (not_not.mpr hy)
      · exact Or.inl hi
  rw [← hImage]
  exact cover.image F FInj (fun _ _ he => he)

end NonorthogonalSums

#print axioms NonorthogonalSums.cover_three_shifted_rows
