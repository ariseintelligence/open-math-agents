import IsotropicDependency

namespace NonorthogonalSums

variable {G C : Type*} [AddCommGroup G] [AddCommGroup C]

/-- An isotropic family of directions can be replaced by any subfamily
that determines its tests up to linear residuals invariant under every
allowed step. A nonzero residual is covered by the isotropic family. -/
theorem cover_of_isotropic_test_subfamily (B : Pairing G C)
    (A T S : Set G) (hST : S ⊆ T) (iso : ∀ u ∈ T,∀ v ∈ T,B u v = 0)
    (hRows : ∀ t ∈ T,∃ d : G,
      (∀ q ∈ A ∪ T,B q d = 0) ∧ ∀ x,(∀ q ∈ S,B x q = 0) → B x t = B x d)
    (hCover : HasCover (directionStep B (A ∪ S)) (active B (A ∪ S))) :
    HasCover (directionStep B (A ∪ T)) (active B (A ∪ T)) := by
  classical
  let Q := A ∪ T
  let R := A ∪ S
  have hPick (t : T) : ∃ d : G,(∀ q ∈ Q,B q d = 0) ∧
      ∀ x,(∀ q ∈ S,B x q = 0) → B x t.1 = B x d := hRows t.1 t.2
  choose d kills tests using hPick
  let zero (x : G) : Prop := ∀ t : T,B x (d t) = 0
  let Z : Set G := {x | x ∈ active B R ∧ zero x}
  let N : Set G := {x | ¬ zero x}
  have hSub : R ⊆ Q := by
    rintro q (hq | hq)
    · exact Or.inl hq
    · exact Or.inr (hST hq)
  have hTail : T ⊆ Q := fun _ h => Or.inr h
  have hMoves (U : Set G) (hU : U ⊆ Q) (x y : G) (h : directionStep B U x y) :
      directionStep B Q x y := by
    obtain ⟨q,hq,hd,he⟩ := h
    exact ⟨q,hU hq,hd,he⟩
  have hSame (x y : G) (h : directionStep B Q x y) : zero y ↔ zero x := by
    obtain ⟨q,hq,_,rfl⟩ := h
    have he (t : T) : B (x + q) (d t) = B x (d t) := by
      rw [map_add,AddMonoidHom.add_apply,kills t q hq,add_zero]
    exact ⟨fun hz t => (he t).symm.trans (hz t),fun hz t => (he t).trans (hz t)⟩
  have hAll (x : G) (hx : x ∈ N) : x ∈ active B T := by
    by_contra h
    have hz (t : G) (ht : t ∈ T) : B x t = 0 := by
      by_contra hn
      exact h ⟨t,ht,hn⟩
    exact hx (fun t => (tests t x (fun q hq => hz q (hST hq))).symm.trans (hz t.1 t.2))
  have hLeft : HasCover (directionStep B Q) Z := by
    obtain ⟨f,hm,hi,hs⟩ := hCover
    let move (x : G) (hx : x ∈ Z) := hMoves R hSub x (f x) (hs x hx.1)
    exact ⟨f,fun x hx => ⟨hm hx.1,(hSame x (f x) (move x hx)).mpr hx.2⟩,
      fun _ hx _ hy he => hi hx.1 hy.1 he,move⟩
  have hRight : HasCover (directionStep B Q) N := by
    obtain ⟨f,_,hi,hs⟩ := isotropic_cover B T iso
    let move (x : G) (hx : x ∈ N) := hMoves T hTail x (f x) (hs x (hAll x hx))
    exact ⟨f,fun x hx hz => hx ((hSame x (f x) (move x hx)).mp hz),
      fun x hx y hy he => hi (hAll x hx) (hAll y hy) he,move⟩
  have hReduce (x : G) (hx : x ∈ active B Q) (hz : zero x) : x ∈ active B R := by
    obtain ⟨t,ht | ht,hd⟩ := hx
    · exact ⟨t,Or.inl ht,hd⟩
    · by_contra h
      apply hd
      refine (tests ⟨t,ht⟩ x (fun q hq => ?_)).trans (hz ⟨t,ht⟩)
      by_contra hn
      exact h ⟨q,Or.inr hq,hn⟩
  have hUnion : active B Q = Z ∪ N := by
    ext x
    constructor
    · intro hx
      by_cases hz : zero x
      · exact Or.inl ⟨hReduce x hx hz,hz⟩
      · exact Or.inr hz
    · rintro (hx | hx)
      · obtain ⟨q,hq,hd⟩ := hx.1
        exact ⟨q,hSub hq,hd⟩
      · obtain ⟨q,hq,hd⟩ := hAll x hx
        exact ⟨q,hTail hq,hd⟩
  change HasCover (directionStep B Q) (active B Q)
  rw [hUnion]
  exact hLeft.union hRight (Set.disjoint_left.mpr (fun _ hz hn => hn hz.2))

end NonorthogonalSums

#print axioms NonorthogonalSums.cover_of_isotropic_test_subfamily
