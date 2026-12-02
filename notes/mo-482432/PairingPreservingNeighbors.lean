import TwinTransverseOriginal
import PureNeighborProjection

namespace NonorthogonalSums

universe u v

variable {G : Type u} {K : Type v} [AddCommGroup G] [AddCommGroup K]

set_option maxHeartbeats 1500000 in
/-- Removing the two neighbors preserves the full two-prime
pairing matrix of all remaining directions. -/
theorem cover_product_with_two_neighbors_preserving [Finite G] [Finite K] {p r : ℕ}
    (hp : p.Prime) (hpo : p % 2 = 1) (hG : ∀ x : G, p • x = 0) (hK : ∀ y : K, r • y = 0)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ x, B x x = 0) (hAltD : ∀ x, D x x = 0)
    (u v w : G × K) (T : Set (G × K)) (negT : ∀ q ∈ T, -q ∈ T)
    (hPair : B u.1 v.1 ≠ 0) (hLeaf : ∀ q ∈ T, B q.1 u.1 = 0)
    (hOther : B u.1 w.1 ≠ 0)
    (hV : D u.2 v.2 = 0) (hW : D u.2 w.2 = 0) (hOrth : ∀ q ∈ T, D u.2 q.2 = 0)
    (rest : ∀ (L : AddSubgroup G) (K' : Type v) [AddCommGroup K'] [Finite K'],
      (∀ y : K', r • y = 0) →
      ∀ (D' : Pairing K' (ZMod r)), (∀ y, D' y y = 0) →
      ∀ f : G × K → L × K', (∀ q ∈ T, f (-q) = -(f q)) →
      (∀ a ∈ T, ∀ b ∈ T, B (f a).1.1 (f b).1.1 = B a.1 b.1) →
      (∀ a ∈ T, ∀ b ∈ T, D' (f a).2 (f b).2 = D a.2 b.2) →
      HasCover (directionStep (productPairing (pullPairing B L.subtype) D') (f '' T))
        (active (productPairing (pullPairing B L.subtype) D') (f '' T))) :
    HasCover (directionStep (productPairing B D) (adjoinSigned w (adjoinSigned u (adjoinSigned v T))))
      (active (productPairing B D) (adjoinSigned w (adjoinSigned u (adjoinSigned v T)))) := by
  let Q₀ := adjoinSigned v T
  let Q := adjoinSigned w Q₀
  have vQ : v ∈ Q := Or.inl (Or.inr (Or.inl rfl))
  have wQ : w ∈ Q := Or.inr (Or.inl rfl)
  have tailQ (x : G × K) (hx : x ∈ T) : x ∈ Q := Or.inl (Or.inl hx)
  have hU : ∀ a ∈ Q, D u.2 a.2 = 0 := by
    rintro a ((ha | rfl | rfl) | rfl | rfl)
    · exact hOrth a ha
    · exact hV
    · simpa only [Prod.snd_neg,map_neg,neg_eq_zero] using hV
    · exact hW
    · simpa only [Prod.snd_neg,map_neg,neg_eq_zero] using hW
  rw [← swap_adjoined_directions u w]
  change HasCover (directionStep (productPairing B D) (adjoinSigned u Q))
    (active (productPairing B D) (adjoinSigned u Q))
  apply cover_product_from_pure_models_preserving hK B D hAltD u Q hU
  intro K' _ _ hAnn D' hAltD' f hFst hNeg hSecond _
  have hImage : f '' Q = adjoinSigned (f w) (adjoinSigned (f v) (f '' T)) := by
    change f '' adjoinSigned w (adjoinSigned v T) = _
    rw [image_adjoinSigned_of_map_neg f w Q₀ (hNeg w wQ),
      image_adjoinSigned_of_map_neg f v T (hNeg v vQ)]
  rw [hImage,swap_adjoined_directions (u.1,0) (f w)]
  have hfSign : ∀ a ∈ f '' T, -a ∈ f '' T := by
    rintro a ⟨z,hz,rfl⟩
    exact ⟨-z,negT z hz,hNeg z (tailQ z hz)⟩
  have hLane : ∀ a ∈ f '' T, B a.1 u.1 = 0 := by
    rintro _ ⟨a,ha,rfl⟩
    rw [hFst a (tailQ a ha)]
    exact hLeaf a ha
  apply cover_product_pure_leaf_two_neighbors_preserving hp hpo hG B D' hAltB hAltD'
    u.1 (f v) (f w) (f '' T) hfSign
    (by rwa [hFst v vQ]) hLane (by rwa [hFst w wQ])
  intro L g hSnd hFirst
  rw [Set.image_image]
  apply rest L K' hAnn D' hAltD' (g ∘ f)
  · intro a ha
    change g (f (-a)) = -g (f a)
    rw [hNeg a (tailQ a ha),map_neg]
  · intro a ha b hb
    have he := hFirst (f a) ⟨a,ha,rfl⟩ (f b) ⟨b,hb,rfl⟩
    change B (g (f a)).1.1 (g (f b)).1.1 = B a.1 b.1
    rwa [hFst a (tailQ a ha),hFst b (tailQ b hb)] at he
  · intro a ha b hb
    change D' (g (f a)).2 (g (f b)).2 = D a.2 b.2
    rw [hSnd,hSnd]
    exact hSecond a (tailQ a ha) b (tailQ b hb)

theorem cover_product_with_shifted_neighbor_preserving [Finite G] [Finite K] {p r : ℕ}
    (hp : p.Prime) (hpo : p % 2 = 1) (hG : ∀ x : G, p • x = 0) (hK : ∀ y : K, r • y = 0)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ x, B x x = 0) (hAltD : ∀ x, D x x = 0)
    (u v w : G × K) (T : Set (G × K)) (negT : ∀ q ∈ T, -q ∈ T)
    (hPair : B u.1 v.1 ≠ 0) (hLeaf : ∀ q ∈ T, B q.1 u.1 = 0)
    (hSame : B u.1 w.1 = B u.1 v.1) (_hShift : B w.1 v.1 ≠ 0)
    (hV : D u.2 v.2 = 0) (hW : D u.2 w.2 = 0) (hOrth : ∀ q ∈ T, D u.2 q.2 = 0)
    (rest : ∀ (L : AddSubgroup G) (K' : Type v) [AddCommGroup K'] [Finite K'],
      (∀ y : K', r • y = 0) →
      ∀ (D' : Pairing K' (ZMod r)), (∀ y, D' y y = 0) →
      ∀ f : G × K → L × K', (∀ q ∈ T, f (-q) = -(f q)) →
      (∀ a ∈ T, ∀ b ∈ T, B (f a).1.1 (f b).1.1 = B a.1 b.1) →
      (∀ a ∈ T, ∀ b ∈ T, D' (f a).2 (f b).2 = D a.2 b.2) →
      HasCover (directionStep (productPairing (pullPairing B L.subtype) D') (f '' T))
        (active (productPairing (pullPairing B L.subtype) D') (f '' T))) :
    HasCover (directionStep (productPairing B D) (adjoinSigned w (adjoinSigned u (adjoinSigned v T))))
      (active (productPairing B D) (adjoinSigned w (adjoinSigned u (adjoinSigned v T)))) :=
  cover_product_with_two_neighbors_preserving hp hpo hG hK B D hAltB hAltD u v w T negT
    hPair hLeaf (fun he => hPair (hSame.symm.trans he)) hV hW hOrth rest

set_option maxHeartbeats 1200000 in
/-- Peel the shifted triple and then any second triple with two neighbors,
leaving four directions or fewer. -/
theorem cover_product_with_two_successive_triples [Finite G] [Finite K] {p r l : ℕ}
    (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r) (hpo : p % 2 = 1) (hro : r % 2 = 1)
    (hG : ∀ x : G, p • x = 0) (hK : ∀ y : K, r • y = 0)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ x, B x x = 0) (hAltD : ∀ x, D x x = 0)
    (a b c u v w : G × K) (q : Fin l → G × K) (hl : l ≤ 4)
    (hPair₁ : B a.1 b.1 ≠ 0) (hSame₁ : B a.1 c.1 = B a.1 b.1) (hShift₁ : B c.1 b.1 ≠ 0)
    (hV₁ : D a.2 b.2 = 0) (hW₁ : D a.2 c.2 = 0)
    (hLeaf₁ : ∀ z ∈ adjoinSigned w (adjoinSigned u (adjoinSigned v (indexedSignedDirections q))), B z.1 a.1 = 0)
    (hOrth₁ : ∀ z ∈ adjoinSigned w (adjoinSigned u (adjoinSigned v (indexedSignedDirections q))), D a.2 z.2 = 0)
    (hPair₂ : B u.1 v.1 ≠ 0) (hOther₂ : B u.1 w.1 ≠ 0)
    (hV₂ : D u.2 v.2 = 0) (hW₂ : D u.2 w.2 = 0)
    (hLeaf₂ : ∀ i, B (q i).1 u.1 = 0) (hOrth₂ : ∀ i, D u.2 (q i).2 = 0) :
    HasCover (directionStep (productPairing B D)
      (adjoinSigned c (adjoinSigned a (adjoinSigned b
        (adjoinSigned w (adjoinSigned u (adjoinSigned v (indexedSignedDirections q))))))))
      (active (productPairing B D)
        (adjoinSigned c (adjoinSigned a (adjoinSigned b
          (adjoinSigned w (adjoinSigned u (adjoinSigned v (indexedSignedDirections q)))))))) := by
  let S := indexedSignedDirections q
  let T := adjoinSigned w (adjoinSigned u (adjoinSigned v S))
  have vT : v ∈ T := Or.inl (Or.inl (Or.inr (Or.inl rfl)))
  have uT : u ∈ T := Or.inl (Or.inr (Or.inl rfl))
  have wT : w ∈ T := Or.inr (Or.inl rfl)
  have qT (i : Fin l) : q i ∈ T := Or.inl (Or.inl (Or.inl ⟨i,Or.inl rfl⟩))
  have negS : ∀ z ∈ S, -z ∈ S := by
    rintro z ⟨i,rfl | rfl⟩
    · exact ⟨i,Or.inr rfl⟩
    · exact ⟨i,Or.inl (neg_neg _)⟩
  have negT : ∀ z ∈ T, -z ∈ T := adjoinSigned_neg _ _
    (adjoinSigned_neg _ _ (adjoinSigned_neg _ _ negS))
  apply cover_product_with_shifted_neighbor_preserving hp hpo hG hK B D hAltB hAltD
    a b c T negT hPair₁ hLeaf₁ hSame₁ hShift₁ hV₁ hW₁ hOrth₁
  intro L K' _ _ hAnn D' hAltD' f hNeg hFirst hSecond
  have hS : f '' S = indexedSignedDirections (f ∘ q) :=
    image_indexed_signed_of_neg q f (fun i => hNeg _ (qT i))
  have hT : f '' T = adjoinSigned (f w) (adjoinSigned (f u)
      (adjoinSigned (f v) (indexedSignedDirections (f ∘ q)))) := by
    change f '' adjoinSigned w (adjoinSigned u (adjoinSigned v S)) = _
    rw [image_adjoinSigned_of_map_neg f w _ (hNeg w wT),image_adjoinSigned_of_map_neg f u _ (hNeg u uT),
      image_adjoinSigned_of_map_neg f v _ (hNeg v vT),hS]
  rw [hT]
  apply cover_product_with_two_neighbors_odd hp hr cop hpo hro (fun x => Subtype.ext (hG x.1)) hAnn
    (pullPairing B L.subtype) D' (fun x => hAltB x.1) hAltD' (f u) (f v) (f w) (f ∘ q) hl
  · change B (f u).1.1 (f v).1.1 ≠ 0
    rwa [hFirst _ uT _ vT]
  · intro i
    exact (hFirst _ (qT i) _ uT).trans (hLeaf₂ i)
  · change B (f u).1.1 (f w).1.1 ≠ 0
    rwa [hFirst _ uT _ wT]
  · exact (hSecond _ uT _ vT).trans hV₂
  · exact (hSecond _ uT _ wT).trans hW₂
  · intro i
    exact (hSecond _ uT _ (qT i)).trans (hOrth₂ i)

end NonorthogonalSums

#print axioms NonorthogonalSums.cover_product_with_shifted_neighbor_preserving
#print axioms NonorthogonalSums.cover_product_with_two_successive_triples
#print axioms NonorthogonalSums.cover_product_with_two_neighbors_preserving
