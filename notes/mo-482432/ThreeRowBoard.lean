import WeightedHall

namespace NonorthogonalSums

/-- On a board over three columns, label layers as middle, upper and lower,
and label columns as zero, the shifted column and its negative. -/
abbrev ThreeRowBoard (H : Type*) := (Fin 3 × Fin 3) × H

private noncomputable def present {H : Type*} (S : Set H) (h : H) : ℕ := by
  classical
  exact if h ∈ S then 1 else 0

private def routed {H : Type*} (σ : H ≃ H) (x y : ThreeRowBoard H) : Prop :=
  (x.1 = (0,0) ∧ ((y.1 = (1,1) ∧ y.2 = σ x.2) ∨
    (y.1 = (2,2) ∧ y.2 = σ.symm x.2))) ∨
  (x.1 = (0,1) ∧ ((y.1 = (2,1) ∧ y.2 = x.2) ∨
    (y.1 = (2,0) ∧ y.2 = σ.symm x.2))) ∨
  (x.1 = (0,2) ∧ ((y.1 = (1,2) ∧ y.2 = x.2) ∨
    (y.1 = (2,2) ∧ y.2 = x.2)))

private noncomputable def routeWeight {H : Type*} (S : Set H) (σ : H ≃ H)
    (x y : ThreeRowBoard H) : ℕ := by
  classical
  exact if routed σ x y then 2 * present S x.2 else 0

private def columnEdge (a b c d : Fin 3) : Prop :=
  (a = c ∧ b = d) ∨ (a = d ∧ b = c)

private theorem columnEdge_symm (a b c d : Fin 3) : columnEdge a b c d ↔ columnEdge b a c d := by
  unfold columnEdge
  tauto

private noncomputable def horizontalWeight {H : Type*} (S : Set H) (σ : H ≃ H)
    (x y : ThreeRowBoard H) : ℕ := by
  classical
  exact if x.1.1 = y.1.1 ∧ x.2 = y.2 then
    let a := x.1.2
    let b := y.1.2
    let e := present S x.2
    if x.1.1 = 1 then
      let d := present S (σ.symm x.2)
      (if columnEdge a b 0 1 then 2 + e - d else 0) +
      (if columnEdge a b 0 2 then 2 + d - e else 0) +
      (if columnEdge a b 1 2 then 2 - e - d else 0)
    else if x.1.1 = 2 then
      let d := present S (σ x.2)
      (if columnEdge a b 0 1 then 2 else 0) +
      (if columnEdge a b 0 2 then 2 - 2 * d else 0) +
      (if columnEdge a b 1 2 then 2 - 2 * e else 0)
    else 0
  else 0

private theorem horizontalWeight_symm {H : Type*} (S : Set H) (σ : H ≃ H)
    (x y : ThreeRowBoard H) : horizontalWeight S σ x y = horizontalWeight S σ y x := by
  classical
  rcases x with ⟨⟨i,a⟩,h⟩
  rcases y with ⟨⟨j,b⟩,t⟩
  by_cases hi : i = j
  · subst j
    by_cases hh : h = t
    · subst t
      dsimp only [horizontalWeight]
      simp only [true_and,if_true,columnEdge_symm a b]
    · simp [horizontalWeight,hh,Ne.symm hh]
  · simp [horizontalWeight,hi,Ne.symm hi]

private theorem horizontalWeight_support {H : Type*} (S : Set H) (σ : H ≃ H)
    (x y : ThreeRowBoard H) (hw : horizontalWeight S σ x y ≠ 0) :
    x.1.1 = y.1.1 ∧ x.2 = y.2 ∧ x.1.1 ≠ 0 ∧ x.1.2 ≠ y.1.2 := by
  classical
  have hSame : x.1.1 = y.1.1 ∧ x.2 = y.2 := by
    by_contra hn
    exact hw (by simp [horizontalWeight,hn])
  have hRow : x.1.1 ≠ 0 := by
    intro hz
    exact hw (by rw [horizontalWeight,if_pos hSame,hz]; simp)
  have hCol : x.1.2 ≠ y.1.2 := by
    intro he
    have hh : ∀ a : Fin 3, ¬ columnEdge a a 0 1 ∧ ¬ columnEdge a a 0 2 ∧ ¬ columnEdge a a 1 2 := by
      intro a
      fin_cases a <;> simp [columnEdge]
    obtain ⟨h01,h02,h12⟩ := hh y.1.2
    exact hw (by simp [horizontalWeight,hSame,he,h01,h02,h12])
  exact ⟨hSame.1,hSame.2,hRow,hCol⟩

private theorem routeWeight_support {H : Type*} (S : Set H) (σ : H ≃ H)
    (x y : ThreeRowBoard H) (hw : routeWeight S σ x y ≠ 0) :
    x.2 ∈ S ∧ routed σ x y := by
  classical
  have hRoute : routed σ x y := by
    by_contra hn
    exact hw (by simp [routeWeight,hn])
  have hS : x.2 ∈ S := by
    by_contra hn
    exact hw (by simp [routeWeight,present,hn])
  exact ⟨hS,hRoute⟩

private theorem sum_routeWeight {H : Type*} [Fintype H] (S : Set H) (σ : H ≃ H)
    (i a : Fin 3) (h : H) :
    (∑ y : ThreeRowBoard H, routeWeight S σ ((i,a),h) y) =
      if i = 0 then 4 * present S h else 0 := by
  classical
  fin_cases i <;> fin_cases a <;>
    simp [routeWeight,routed,Fintype.sum_prod_type,Fin.sum_univ_three] <;> omega

private theorem sum_reverseRouteWeight {H : Type*} [Fintype H] (S : Set H) (σ : H ≃ H)
    (i a : Fin 3) (h : H) :
    (∑ y : ThreeRowBoard H, routeWeight S σ y ((i,a),h)) =
    if i = 1 then
      if a = 0 then 0 else if a = 1 then 2 * present S (σ.symm h) else 2 * present S h
    else if i = 2 then
      if a = 0 then 2 * present S (σ h) else if a = 1 then 2 * present S h
      else 2 * present S (σ h) + 2 * present S h
    else 0 := by
  classical
  have hForward (g : H) : h = σ g ↔ g = σ.symm h := by
    constructor
    · rintro rfl
      exact (σ.symm_apply_apply g).symm
    · rintro rfl
      exact (σ.apply_symm_apply h).symm
  have hBackward (g : H) : h = σ.symm g ↔ g = σ h := by
    constructor
    · rintro rfl
      exact (σ.apply_symm_apply g).symm
    · rintro rfl
      exact (σ.symm_apply_apply h).symm
  fin_cases i <;> fin_cases a <;>
    simp [routeWeight,routed,Fintype.sum_prod_type,Fin.sum_univ_three,hForward,hBackward,
      Finset.sum_ite_eq',add_comm]

private theorem sum_horizontalWeight {H : Type*} [Fintype H] (S : Set H) (σ : H ≃ H)
    (i a : Fin 3) (h : H) :
    (∑ y : ThreeRowBoard H, horizontalWeight S σ ((i,a),h) y) =
    if i = 1 then
      if a = 0 then 4 else if a = 1 then 4 - 2 * present S (σ.symm h) else 4 - 2 * present S h
    else if i = 2 then
      if a = 0 then 4 - 2 * present S (σ h) else if a = 1 then 4 - 2 * present S h
      else 4 - (2 * present S (σ h) + 2 * present S h)
    else 0 := by
  classical
  have hc (t : H) : present S t ≤ 1 := by simp [present]; split <;> decide
  have hCurrent := hc h
  have hNext := hc (σ h)
  have hPrevious := hc (σ.symm h)
  fin_cases i <;> fin_cases a <;>
    simp [horizontalWeight,columnEdge,Fintype.sum_prod_type,Fin.sum_univ_three] <;> omega

/-- Each middle vertex sends weight two through each of its two indicated
edges. The triangle in each outer row supplies the remaining weights for
degree four, for any pattern of present middle rows. -/
theorem cover_three_row_board {H : Type*} [Fintype H] (S : Set H) (σ : H ≃ H)
    (R : ThreeRowBoard H → ThreeRowBoard H → Prop)
    (symm : ∀ ⦃x y⦄, R x y → R y x)
    (hRow : ∀ (i a b : Fin 3) (h : H), i ≠ 0 → a ≠ b → R ((i,a),h) ((i,b),h))
    (hZero : ∀ h ∈ S, R ((0,0),h) ((1,1),σ h) ∧ R ((0,0),h) ((2,2),σ.symm h))
    (hOne : ∀ h ∈ S, R ((0,1),h) ((2,1),h) ∧ R ((0,1),h) ((2,0),σ.symm h))
    (hTwo : ∀ h ∈ S, R ((0,2),h) ((1,2),h) ∧ R ((0,2),h) ((2,2),h)) :
    HasCover R {x | x.1.1 ≠ 0 ∨ x.2 ∈ S} := by
  classical
  let A : Set (ThreeRowBoard H) := {x | x.1.1 ≠ 0 ∨ x.2 ∈ S}
  let w (x y : ThreeRowBoard H) :=
    routeWeight S σ x y + routeWeight S σ y x + horizontalWeight S σ x y
  have hArc (x y : ThreeRowBoard H) (hw : routeWeight S σ x y ≠ 0) :
      x ∈ A ∧ y ∈ A ∧ R x y := by
    obtain ⟨hs,he⟩ := routeWeight_support S σ x y hw
    rcases x with ⟨s,h⟩
    rcases y with ⟨t,g⟩
    change h ∈ S at hs
    change routed σ (s,h) (t,g) at he
    rcases he with ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ |
      ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact ⟨Or.inr hs,Or.inl (by simp),(hZero _ hs).1⟩
    · exact ⟨Or.inr hs,Or.inl (by simp),(hZero _ hs).2⟩
    · exact ⟨Or.inr hs,Or.inl (by simp),(hOne _ hs).1⟩
    · exact ⟨Or.inr hs,Or.inl (by simp),(hOne _ hs).2⟩
    · exact ⟨Or.inr hs,Or.inl (by simp),(hTwo _ hs).1⟩
    · exact ⟨Or.inr hs,Or.inl (by simp),(hTwo _ hs).2⟩
  refine HasCover.of_symmetric_weights R A w 4 (by decide) ?_ ?_ ?_
  · intro x y
    simp only [w,horizontalWeight_symm S σ x y]
    rw [add_comm (routeWeight S σ x y) (routeWeight S σ y x)]
  · intro x y hw
    by_cases hf : routeWeight S σ x y = 0
    · by_cases hb : routeWeight S σ y x = 0
      · have hh : horizontalWeight S σ x y ≠ 0 := by simpa [w,hf,hb] using hw
        obtain ⟨hi,hs,hr,hc⟩ := horizontalWeight_support S σ x y hh
        rcases x with ⟨⟨i,a⟩,h⟩
        rcases y with ⟨⟨j,b⟩,t⟩
        change i = j at hi
        change h = t at hs
        subst j
        subst t
        exact ⟨Or.inl hr,Or.inl hr,hRow i a b h hr hc⟩
      · obtain ⟨hy,hx,hr⟩ := hArc y x hb
        exact ⟨hx,hy,symm hr⟩
    · exact hArc x y hf
  · rintro ⟨⟨i,a⟩,h⟩ hx
    change i ≠ 0 ∨ h ∈ S at hx
    simp only [w,Finset.sum_add_distrib,sum_routeWeight,sum_reverseRouteWeight,sum_horizontalWeight]
    have hc (t : H) : present S t ≤ 1 := by simp [present]; split <;> decide
    have hCurrent := hc h
    have hNext := hc (σ h)
    have hPrevious := hc (σ.symm h)
    by_cases hMid : i = 0
    · subst i
      have hHere : h ∈ S := hx.resolve_left (by simp)
      simp [present,hHere]
    · clear hc
      fin_cases i <;> fin_cases a <;> simp at hMid ⊢ <;> omega

end NonorthogonalSums

#print axioms NonorthogonalSums.cover_three_row_board
