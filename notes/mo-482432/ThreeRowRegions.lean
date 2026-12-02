import ThreeRowGrid
import PureLeafGrid

namespace NonorthogonalSums

theorem zmod_three_cases (y : ZMod 3) : y = 0 ∨ y = -1 ∨ y = 1 := by
  fin_cases y
  · exact Or.inl rfl
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl rfl)

private theorem unitCycleStep_ne_three {x y : ZMod 3} (h : unitCycleStep x y) : x ≠ y := by
  rintro rfl
  rcases h with h | h
  · have hn : (0 : ZMod 3) = 1 := add_left_cancel ((add_zero x).trans h)
    exact zero_ne_one hn
  · have hn : (0 : ZMod 3) = -1 := add_left_cancel ((add_zero x).trans (by simpa only [sub_eq_add_neg] using h))
    exact (neg_ne_zero.mpr one_ne_zero) hn.symm

set_option maxHeartbeats 1300000 in
/-- On the ternary grid, all rows are in one of the three levels.
A transverse direction with a fixed witness in each middle row
permits the ordinary three-row construction inside any stable region. -/
theorem cover_regular_three_rows {H : Type*} [AddCommGroup H]
    (R : Grid 3 × H → Grid 3 × H → Prop)
    (symm : ∀ ⦃x y⦄, R x y → R y x)
    (J : Set H) (k : H) (c : ZMod 3)
    (hk : ∀ h, h+k ∈ J ↔ h ∈ J)
    (horizontal : ∀ (x z y : ZMod 3) (h : H), x ≠ z → y ≠ 0 → R ((x,y),h) ((z,y),h))
    (kept : H → Set (ZMod 3))
    (hShape : ∀ h ∈ J, kept h = ∅ ∨ kept h = Set.univ ∨ ∃ a, kept h = {x | x ≠ a})
    (traverse : ∀ h ∈ J, ∀ x ∈ kept h,
      R ((x,0),h) ((x-c,-1),h-k) ∧ R ((x,0),h) ((x+c,1),h+k)) :
    HasCover R {x | x.2 ∈ J ∧ (x.1.2 ≠ 0 ∨ x.1.1 ∈ kept x.2)} := by
  classical
  have hNeg : (-1 : ZMod 3) ≠ 0 := by decide
  have hRows : (-1 : ZMod 3) ≠ 1 := by decide
  have hm (h : H) : h-k ∈ J ↔ h ∈ J := by simpa using (hk (h-k)).symm
  let point (y : ZMod 3) (h : H) (d x : ZMod 3) : Grid 3 × H := ((x+d,y),h)
  let mid (h : H) := point 0 h 0
  let low (h : H) := point (-1) (h-k) (-c)
  let high (h : H) := point 1 (h+k) c
  have inj (y : ZMod 3) (h : H) (d : ZMod 3) : Function.Injective (point y h d) :=
    fun _ _ he => add_right_cancel (congrArg (fun w : Grid 3 × H => w.1.1) he)
  have sep (i j : ZMod 3) (h t : H) (d e : ZMod 3) (hne : i ≠ j) :
      Disjoint (point i h d '' Set.univ) (point j t e '' Set.univ) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨_,_,rfl⟩ ⟨_,_,he⟩
    exact hne (congrArg (fun w : Grid 3 × H => w.1.2) he).symm
  have step (y : ZMod 3) (h : H) (d : ZMod 3) (hy : y ≠ 0) :
      ∀ x z, unitCycleStep x z → R (point y h d x) (point y h d z) :=
    fun _ _ he => horizontal _ _ _ _ (fun hn => unitCycleStep_ne_three he (add_right_cancel hn)) hy
  let I := {h : H // h ∈ J}
  let rows (h : I) :=
    mid h.1 '' kept h.1 ∪ low h.1 '' Set.univ ∪ high h.1 '' Set.univ
  have coverRows (h : I) : HasCover R (rows h) := by
    apply cover_leaf_rows (by decide) (by decide) R symm (mid h.1) (low h.1) (high h.1)
      (inj _ _ _) (inj _ _ _) (inj _ _ _)
      (sep _ _ _ _ _ _ hNeg.symm) (sep _ _ _ _ _ _ zero_ne_one) (sep _ _ _ _ _ _ hRows)
      (step _ _ _ hNeg) (step _ _ _ one_ne_zero) (kept h.1) (hShape _ h.2)
    · intro x hx
      simpa [mid,low,point,sub_eq_add_neg] using (traverse _ h.2 x hx).1
    · intro x hx
      simpa [mid,high,point] using (traverse _ h.2 x hx).2
  let slot (x : Grid 3 × H) := x.2 + (if x.1.2 = -1 then k else if x.1.2 = 1 then -k else 0)
  have identify (h : I) (x : Grid 3 × H) (hx : x ∈ rows h) : slot x = h.1 := by
    rcases hx with (⟨a,_,rfl⟩ | ⟨a,_,rfl⟩) | ⟨a,_,rfl⟩
    · simp [slot,mid,point,hNeg.symm]
    · simp [slot,low,point]
    · simp [slot,high,point,hRows.symm]
  have hCover : HasCover R (⋃ h, rows h) := by
    apply HasCover.iUnion_of_disjoint (S := rows) coverRows
    intro h t hn
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hn (Subtype.ext ((identify _ _ hx).symm.trans (identify _ _ hy)))
  have hAll : (⋃ h, rows h) = {x | x.2 ∈ J ∧ (x.1.2 ≠ 0 ∨ x.1.1 ∈ kept x.2)} := by
    ext x
    constructor
    · intro hx
      obtain ⟨h,hh⟩ := Set.mem_iUnion.mp hx
      rcases hh with (⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩) | ⟨a,ha,rfl⟩
      · exact ⟨h.2,Or.inr (by simpa [mid,point] using ha)⟩
      · exact ⟨(hm h.1).mpr h.2, Or.inl hNeg⟩
      · exact ⟨(hk h.1).mpr h.2, Or.inl one_ne_zero⟩
    · rintro ⟨hh,hx⟩
      rcases zmod_three_cases x.1.2 with h0 | hL | hH
      · have he : mid x.2 x.1.1 = x := Prod.ext
          (Prod.ext (by simp [mid,point]) h0.symm) rfl
        exact Set.mem_iUnion.mpr ⟨⟨x.2,hh⟩,Or.inl (Or.inl
          ⟨x.1.1,hx.resolve_left (not_not.mpr h0),he⟩)⟩
      · let h := x.2+k
        have he : low h (x.1.1+c) = x := Prod.ext
          (Prod.ext (by simp [low,point]) hL.symm) (by simp [h,low,point])
        exact Set.mem_iUnion.mpr ⟨⟨h,(hk _).mpr hh⟩,Or.inl (Or.inr ⟨_,Set.mem_univ _,he⟩)⟩
      · let h := x.2-k
        have he : high h (x.1.1-c) = x := Prod.ext
          (Prod.ext (by simp [high,point]) hH.symm) (by simp [h,high,point])
        exact Set.mem_iUnion.mpr ⟨⟨h,(hm _).mpr hh⟩,Or.inr ⟨_,Set.mem_univ _,he⟩⟩
  rw [← hAll]
  exact hCover

end NonorthogonalSums

#print axioms NonorthogonalSums.cover_regular_three_rows
