import TwoAxisLane
import LeafLaneCovers

namespace NonorthogonalSums

variable {G K : Type*} [AddCommGroup G] [AddCommGroup K]

private theorem adjoinSigned_comm (u v : G) (T : Set G) :
    adjoinSigned u (adjoinSigned v T) = adjoinSigned v (adjoinSigned u T) := by
  ext q
  change ((q ∈ T ∨ q = v ∨ q = -v) ∨ q = u ∨ q = -u) ↔
    ((q ∈ T ∨ q = u ∨ q = -u) ∨ q = v ∨ q = -v)
  tauto

/-- Directions with zero pairings against the family in the second factor
can be used as pure axes after removing the regions where they already detect. -/
theorem cover_two_orthogonal_axes {p r : ℕ} [Fact p.Prime] [NeZero r] [Finite K]
    (hp : 2 < p) (hpo : p % 2 = 1) (hr : r.Prime) (hro : r % 2 = 1)
    (hpr : p ≠ r) (hKill : ∀ y : K,r • y = 0)
    (D : Pairing K (ZMod r)) (hAlt : ∀ y,D y y = 0)
    (u v : TwoAxisGrid p K) (T : Set (TwoAxisGrid p K))
    (hU : u.1 = ((1,0),0)) (hV : v.1 = ((0,1),0))
    (hNeg : ∀ q ∈ T,-q ∈ T) (hLane : ∀ q ∈ T,q.1.1 = 0)
    (hSpan : ∀ t ≠ 0, ∃ q ∈ T, gridDot t q.1.2 ≠ 0)
    (hOrthU : ∀ q ∈ adjoinSigned v T,D u.2 q.2 = 0)
    (hOrthV : ∀ q ∈ T,D v.2 q.2 = 0) :
    HasCover (directionStep (productPairing (axisPairing p) D) (adjoinSigned u (adjoinSigned v T)))
      (active (productPairing (axisPairing p) D) (adjoinSigned u (adjoinSigned v T))) := by
  apply cover_product_from_pure_models_preserving hKill (axisPairing p) D hAlt u
    (adjoinSigned v T) hOrthU
  intro K' _ _ hAnn D' hAlt' f hFst hFNeg hFPair _
  let U : TwoAxisGrid p K' := pureCoordinate (1,0)
  have hU' : ((u.1,0) : TwoAxisGrid p K') = U := Prod.ext hU rfl
  have hv : v ∈ adjoinSigned v T := Or.inr (Or.inl rfl)
  have hImg := image_adjoinSigned_of_map_neg f v T (hFNeg v hv)
  rw [hU',hImg,adjoinSigned_comm]
  let T₁ := adjoinSigned U (f '' T)
  have hOrth' : ∀ q ∈ T₁,D' (f v).2 q.2 = 0 := by
    rintro q (⟨w,hw,rfl⟩ | rfl | rfl)
    · rw [hFPair v hv w (Or.inl hw), hOrthV w hw]
    · change D' (f v).2 0 = 0
      simp
    · change D' (f v).2 (-0) = 0
      simp
  apply cover_product_from_pure_models_preserving hAnn (axisPairing p) D' hAlt'
    (f v) T₁ hOrth'
  intro K'' _ _ hAnn' D'' hAlt'' g hGFst hGNeg _ hGZero
  let V : TwoAxisGrid p K'' := pureCoordinate (0,1)
  have hV' : ((f v).1,0) = V := Prod.ext ((hFst v hv).trans hV) rfl
  rw [hV']
  let Q := adjoinSigned V (g '' T₁)
  have hNeg' : ∀ q ∈ f '' T,-q ∈ f '' T := by
    rintro _ ⟨q,hq,rfl⟩
    exact ⟨-q,hNeg q hq,hFNeg q (Or.inl hq)⟩
  have hNeg'' : ∀ q ∈ g '' T₁,-q ∈ g '' T₁ := by
    rintro _ ⟨q,hq,rfl⟩
    exact ⟨-q,adjoinSigned_neg U (f '' T) hNeg' q hq,hGNeg q hq⟩
  have hUMem : U ∈ T₁ := Or.inr (Or.inl rfl)
  have hUG : g U = pureCoordinate (1,0) :=
    Prod.ext (hGFst U hUMem) (hGZero U hUMem rfl)
  refine cover_two_pure_axes hp hpo hr hro hpr hAnn' D'' hAlt'' Q
    (adjoinSigned_neg V _ hNeg'') (Or.inl ⟨U,hUMem,hUG⟩) (Or.inr (Or.inl rfl)) ?_ ?_
  · rintro q (⟨w,hw,rfl⟩ | rfl | rfl)
    · rcases hw with ⟨z,hz,rfl⟩ | rfl | rfl
      · left
        rw [hGFst _ (Or.inl ⟨z,hz,rfl⟩),hFst z (Or.inl hz)]
        exact hLane z hz
      · exact Or.inr (hGZero U hUMem rfl)
      · exact Or.inr (hGZero (-U) (Or.inr (Or.inr rfl)) (by change -(0 : K') = 0; simp))
    · exact Or.inr rfl
    · right
      change -(0 : K'') = 0
      simp
  · intro t ht
    obtain ⟨q,hq,hDet⟩ := hSpan t ht
    have hMem : f q ∈ T₁ := Or.inl ⟨q,hq,rfl⟩
    refine ⟨g (f q),Or.inl ⟨f q,hMem,rfl⟩,?_,?_⟩
    · rw [hGFst _ hMem,hFst q (Or.inl hq)]
      exact hLane q hq
    · rwa [hGFst _ hMem,hFst q (Or.inl hq)]

end NonorthogonalSums

#print axioms NonorthogonalSums.cover_two_orthogonal_axes
