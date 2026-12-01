import ThreeDirectionsMO

namespace NonorthogonalSums

variable {G C I : Type*} [AddCommGroup G] [AddCommGroup C]

def indexedSignedDirections (q : I → G) : Set G :=
  {u | ∃ i, u = q i ∨ u = -q i}

def directionProfile (B : Pairing G C) (q : I → G) : G →+ (I → C) where
  toFun x i := B x (q i)
  map_zero' := by
    funext i
    change B 0 (q i) = 0
    simp
  map_add' x y := by
    funext i
    exact DFunLike.congr_fun (map_add B x y) (q i)

def profileStep (M : I → I → C) (x y : I → C) : Prop :=
  ∃ i, x i ≠ 0 ∧ (y = x + M i ∨ y = x - M i)

/-- The profile records all pairings with the given directions. If the
matrix of direction pairings has a cover on nonzero profiles, the same
choice of signed direction lifts simultaneously over each profile fiber. -/
theorem cover_from_direction_matrix (B : Pairing G C) (q : I → G)
    (hCover : HasCover (profileStep (fun i j => B (q i) (q j))) {x : I → C | x ≠ 0}) :
    HasCover (directionStep B (indexedSignedDirections q)) (active B (indexedSignedDirections q)) := by
  classical
  let p := directionProfile B q
  let T := indexedSignedDirections q
  let S := active B T
  obtain ⟨f,hf,hInj,hStep⟩ := hCover
  have hTest (x : G) : x ∈ S ↔ p x ≠ 0 := by
    constructor
    · rintro ⟨w,⟨i,h | h⟩,hB⟩ hz
      · subst w
        exact hB (congrFun hz i)
      · subst w
        apply hB
        rw [map_neg]
        exact neg_eq_zero.mpr (congrFun hz i)
    · intro hn
      by_contra hS
      apply hn
      funext i
      change B x (q i) = 0
      by_contra hB
      exact hS ⟨q i,⟨i,Or.inl rfl⟩,hB⟩
  let permits (y : I → C) (u : G) : Prop :=
    ∃ i, y i ≠ 0 ∧ (u = q i ∨ u = -q i) ∧ f y = y + p u
  let move (y : I → C) : G := if h : ∃ u, permits y u then Classical.choose h else 0
  have hMove (y : I → C) (hy : y ≠ 0) : permits y (move y) := by
    obtain ⟨i,hn,h | h⟩ := hStep y hy
    · have he : ∃ u, permits y u := ⟨q i,i,hn,Or.inl rfl,h⟩
      simpa only [move,dif_pos he] using Classical.choose_spec he
    · have he : ∃ u, permits y u :=
        ⟨-q i,i,hn,Or.inr rfl,by
          change f y = y - p (q i) at h
          rwa [map_neg,← sub_eq_add_neg]⟩
      simpa only [move,dif_pos he] using Classical.choose_spec he
  let F (x : G) := x + move (p x)
  refine ⟨F,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,_,he⟩ := hMove (p x) ((hTest x).mp hx)
    apply (hTest _).mpr
    change p (x + move (p x)) ≠ 0
    rw [map_add,← he]
    exact hf ((hTest x).mp hx)
  · apply lift_signed_move p S move
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
    have hx0 := (hTest x).mp hx
    have hy0 := (hTest y).mp hy
    obtain ⟨_,_,_,hxEq⟩ := hMove (p x) hx0
    obtain ⟨_,_,_,hyEq⟩ := hMove (p y) hy0
    exact hInj hx0 hy0 (hxEq.trans (he.trans hyEq.symm))
  · intro x hx
    obtain ⟨i,hB,hq,_⟩ := hMove (p x) ((hTest x).mp hx)
    refine ⟨move (p x),⟨i,hq⟩,?_,rfl⟩
    rcases hq with h | h
    · rw [h]
      exact hB
    · rw [h,map_neg,neg_ne_zero]
      exact hB

open OMA.S_mo_482432

/-- A finite direction set in the original problem reduces to a graph
on one coefficient coordinate per direction. -/
theorem mo_482432_from_direction_matrix {m n : ℕ} (hm : 0 < m)
    (P Q : Finset (Vec m n))
    (hCover : HasCover
      (profileStep (fun i j : {q : Vec m n // q ∈ Q} => pairing i.1 j.1))
      {x : {q : Vec m n // q ∈ Q} → ZMod m | x ≠ 0})
    (detects : ∀ x ∈ P, ∃ q ∈ Q, pairing x q ≠ 0) :
    P.card ≤ (values P Q).ncard := by
  let : NeZero m := ⟨hm.ne'⟩
  let q : {z : Vec m n // z ∈ Q} → Vec m n := Subtype.val
  let T := indexedSignedDirections q
  have hDir (x : Vec m n) : x ∈ T ↔ ∃ z ∈ Q, x = z ∨ x = -z := by
    constructor
    · rintro ⟨⟨z,hz⟩,he⟩
      exact ⟨z,hz,he⟩
    · rintro ⟨z,hz,he⟩
      exact ⟨⟨z,hz⟩,he⟩
  exact matrix_values_bound_of_cover P Q T hDir (cover_from_direction_matrix matrixPairing q hCover) detects

end NonorthogonalSums

#print axioms NonorthogonalSums.cover_from_direction_matrix
#print axioms NonorthogonalSums.mo_482432_from_direction_matrix