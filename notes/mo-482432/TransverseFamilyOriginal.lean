import PureLeafReduction
import SecondSupportBasis
import TwinTransverseReduction

namespace NonorthogonalSums

private theorem adjoinSigned_family_comm {X : Type*} [AddCommGroup X]
    (u : X) (W Q : Set X) :
    adjoinSigned u (adjoinSignedFamily W Q) = adjoinSignedFamily W (adjoinSigned u Q) := by
  ext x
  change (x ∈ Q ∨ x ∈ W ∨ x ∈ Neg.neg '' W) ∨ x = u ∨ x = -u ↔
    (x ∈ Q ∨ x = u ∨ x = -u) ∨ x ∈ W ∨ x ∈ Neg.neg '' W
  tauto

theorem image_signed_family_of_neg {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (f : X → Y) (W Q : Set X) (hNeg : ∀ w ∈ W,f (-w) = -(f w)) :
    f '' adjoinSignedFamily W Q = adjoinSignedFamily (f '' W) (f '' Q) := by
  have hImage : f '' (Neg.neg '' W) = Neg.neg '' (f '' W) := by
    ext x
    constructor
    · rintro ⟨_,⟨w,hw,rfl⟩,he⟩
      exact ⟨f w,⟨w,hw,rfl⟩,(hNeg w hw).symm.trans he⟩
    · rintro ⟨_,⟨w,hw,rfl⟩,he⟩
      exact ⟨-w,⟨w,hw,rfl⟩,(hNeg w hw).trans he⟩
  simp only [adjoinSignedFamily,Set.image_union,hImage]

universe u v

variable {G : Type u} {K : Type v} [AddCommGroup G] [AddCommGroup K]

set_option maxHeartbeats 1700000 in
/-- Opposite signed levels may share a first-prime magnitude when
coincident reservations correspond to a common inactive column.
The tail retains both original pairing matrices. -/
theorem cover_product_with_two_sided_neighbors_preserving [Finite G] [Finite K] {p r : ℕ}
    (hp : p.Prime) (hpo : p % 2 = 1)
    (hG : ∀ x : G, p • x = 0) (hK : ∀ y : K, r • y = 0)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ x, B x x = 0) (hAltD : ∀ x, D x x = 0)
    (u v : G × K) (T : Set (G × K)) (hNegT : ∀ a ∈ T, -a ∈ T)
    (hPair : B u.1 v.1 ≠ 0) (tailOrth : ∀ a ∈ T, B a.1 u.1 = 0)
    (hV : D u.2 v.2 = 0) (hOrth : ∀ a ∈ T, D u.2 a.2 = 0)
    (W : Set (G × K))
    (outer : ∀ a ∈ W, B u.1 a.1 ≠ 0)
    (compatible : ∀ a ∈ W, (B u.1 a.1 = B u.1 v.1 ∨ B u.1 a.1 = -(B u.1 v.1)) → B a.1 v.1 = 0 ∨ D a.2 v.2 ≠ 0)
    (compatibleReads : ∀ a ∈ W, ∀ b ∈ W, B u.1 a.1 = B u.1 v.1 → B u.1 b.1 = -(B u.1 v.1) →
      D a.2 v.2 = D b.2 v.2 → D a.2 v.2 = 0)
    (distinct : Set.InjOn (fun a : G × K => B u.1 a.1) W)
    (orthW : ∀ a ∈ W, D u.2 a.2 = 0)
    (rest : ∀ (L : AddSubgroup G) (K' : Type v) [AddCommGroup K'] [Finite K'],
      (∀ y : K', r • y = 0) →
      ∀ (D' : Pairing K' (ZMod r)), (∀ y, D' y y = 0) →
      ∀ f : G × K → L × K', (∀ a ∈ T, f (-a) = -(f a)) →
      (∀ a ∈ T, ∀ b ∈ T, B (f a).1.1 (f b).1.1 = B a.1 b.1) →
      (∀ a ∈ T, ∀ b ∈ T, D' (f a).2 (f b).2 = D a.2 b.2) →
      HasCover (directionStep (productPairing (pullPairing B L.subtype) D') (f '' T))
        (active (productPairing (pullPairing B L.subtype) D') (f '' T))) :
    HasCover (directionStep (productPairing B D) (adjoinSignedFamily W (adjoinSigned u (adjoinSigned v T))))
      (active (productPairing B D) (adjoinSignedFamily W (adjoinSigned u (adjoinSigned v T)))) := by
  let Q₀ := adjoinSigned v T
  let Q := adjoinSignedFamily W Q₀
  have vQ : v ∈ Q := Or.inl (Or.inr (Or.inl rfl))
  have tailQ (a : G × K) (ha : a ∈ T) : a ∈ Q := Or.inl (Or.inl ha)
  have hBase : ∀ a ∈ Q₀, D u.2 a.2 = 0 := by
    rintro a (ha | rfl | rfl)
    · exact hOrth a ha
    · exact hV
    · simpa only [Prod.snd_neg,map_neg,neg_eq_zero] using hV
  have hU : ∀ a ∈ Q,D u.2 a.2 = 0 := by
    rintro a (ha | ha | ⟨w,hw,rfl⟩)
    · exact hBase _ ha
    · exact orthW _ ha
    · simpa only [Prod.snd_neg,map_neg,neg_eq_zero] using orthW _ hw
  rw [← adjoinSigned_family_comm]
  apply cover_product_from_pure_models_preserving hK B D hAltD u Q hU
  intro K' _ _ hK' D' hAltD' f hFst hNeg hSecond _
  have hImage : f '' Q = adjoinSignedFamily (f '' W) (adjoinSigned (f v) (f '' T)) := by
    change f '' adjoinSignedFamily W Q₀ = _
    rw [image_signed_family_of_neg f W Q₀ (fun w hw => hNeg w (Or.inr (Or.inl hw)))]
    rw [show f '' Q₀ = adjoinSigned (f v) (f '' T) from
      image_adjoinSigned_of_map_neg f v T (hNeg v vQ)]
  rw [hImage,adjoinSigned_family_comm]
  have hNonzero : B u.1 (f v).1 ≠ 0 := by simpa only [hFst v vQ] using hPair
  have hfSign : ∀ a ∈ f '' T,-a ∈ f '' T := by
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨-a,hNegT a ha,hNeg a (Or.inl (Or.inl ha))⟩
  have hLane : ∀ a ∈ f '' T,B a.1 u.1 = 0 := by
    rintro _ ⟨a,ha,rfl⟩
    rw [hFst a (Or.inl (Or.inl ha))]
    exact tailOrth a ha
  have hfOuter : ∀ a ∈ f '' W,B u.1 a.1 ≠ 0 := by
    rintro _ ⟨a,ha,rfl⟩
    simpa only [hFst a (Or.inr (Or.inl ha)),hFst v vQ] using outer a ha
  have hfCompatible : ∀ a ∈ f '' W, (B u.1 a.1 = B u.1 (f v).1 ∨ B u.1 a.1 = -(B u.1 (f v).1)) →
      B a.1 (f v).1 = 0 ∨ D' a.2 (f v).2 ≠ 0 := by
    rintro _ ⟨a,ha,rfl⟩ he
    have inQ : a ∈ Q := Or.inr (Or.inl ha)
    simp only [hFst a inQ,hFst v vQ] at he
    rcases compatible a ha he with hp | hr
    · exact Or.inl (by simpa only [hFst a inQ,hFst v vQ] using hp)
    · exact Or.inr (fun hz => hr ((hSecond a inQ v vQ).symm.trans hz))
  have hfReads : ∀ a ∈ f '' W, ∀ b ∈ f '' W, B u.1 a.1 = B u.1 (f v).1 →
      B u.1 b.1 = -(B u.1 (f v).1) → D' a.2 (f v).2 = D' b.2 (f v).2 → D' a.2 (f v).2 = 0 := by
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ hPos hNegLevel
    have aQ : a ∈ Q := Or.inr (Or.inl ha)
    have bQ : b ∈ Q := Or.inr (Or.inl hb)
    simp only [hFst a aQ, hFst b bQ, hFst v vQ] at hPos hNegLevel
    simpa only [hSecond a aQ v vQ, hSecond b bQ v vQ] using compatibleReads a ha b hb hPos hNegLevel
  have hfDistinct : Set.InjOn (fun a : G × K' => B u.1 a.1) (f '' W) := by
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ he
    exact congrArg f (distinct ha hb (by
      simpa only [hFst a (Or.inr (Or.inl ha)),hFst b (Or.inr (Or.inl hb))] using he))
  apply cover_product_pure_leaf_two_sided_family_preserving hp hpo hG B D' hAltB hAltD'
    u.1 (f v) (f '' T) hfSign hNonzero hLane (f '' W) hfOuter hfCompatible hfReads hfDistinct
  intro L g hSnd hFirst
  rw [Set.image_image]
  apply rest L K' hK' D' hAltD' (g ∘ f)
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
    exact hSecond _ (tailQ a ha) _ (tailQ b hb)

set_option maxHeartbeats 1700000 in
/-- Removing a pure direction and an aligned family of its neighbors
preserves both pairing matrices among the remaining directions. -/
theorem cover_product_with_compatible_neighbors_preserving [Finite G] [Finite K] {p r : ℕ}
    (hp : p.Prime) (hpo : p % 2 = 1)
    (hG : ∀ x : G, p • x = 0) (hK : ∀ y : K, r • y = 0)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ x, B x x = 0) (hAltD : ∀ x, D x x = 0)
    (u v : G × K) (T : Set (G × K)) (hNegT : ∀ a ∈ T, -a ∈ T)
    (hPair : B u.1 v.1 ≠ 0) (tailOrth : ∀ a ∈ T, B a.1 u.1 = 0)
    (hV : D u.2 v.2 = 0) (hOrth : ∀ a ∈ T, D u.2 a.2 = 0)
    (W : Set (G × K))
    (outer : ∀ a ∈ W, B u.1 a.1 ≠ 0 ∧ B u.1 a.1 ≠ -(B u.1 v.1))
    (compatible : ∀ a ∈ W, B u.1 a.1 = B u.1 v.1 → B a.1 v.1 = 0 ∨ D a.2 v.2 ≠ 0)
    (distinct : Set.InjOn (fun a : G × K => B u.1 a.1) W)
    (orthW : ∀ a ∈ W, D u.2 a.2 = 0)
    (rest : ∀ (L : AddSubgroup G) (K' : Type v) [AddCommGroup K'] [Finite K'],
      (∀ y : K', r • y = 0) →
      ∀ (D' : Pairing K' (ZMod r)), (∀ y, D' y y = 0) →
      ∀ f : G × K → L × K', (∀ a ∈ T, f (-a) = -(f a)) →
      (∀ a ∈ T, ∀ b ∈ T, B (f a).1.1 (f b).1.1 = B a.1 b.1) →
      (∀ a ∈ T, ∀ b ∈ T, D' (f a).2 (f b).2 = D a.2 b.2) →
      HasCover (directionStep (productPairing (pullPairing B L.subtype) D') (f '' T))
        (active (productPairing (pullPairing B L.subtype) D') (f '' T))) :
    HasCover (directionStep (productPairing B D) (adjoinSignedFamily W (adjoinSigned u (adjoinSigned v T))))
      (active (productPairing B D) (adjoinSignedFamily W (adjoinSigned u (adjoinSigned v T)))) :=
  cover_product_with_two_sided_neighbors_preserving hp hpo hG hK B D hAltB hAltD
    u v T hNegT hPair tailOrth hV hOrth W (fun a ha => (outer a ha).1)
    (fun a ha he => he.elim (compatible a ha) (fun hn => ((outer a ha).2 hn).elim))
    (fun _ _ b hb _ hn => ((outer b hb).2 hn).elim) distinct orthW rest

theorem cover_product_with_aligned_neighbors_preserving [Finite G] [Finite K] {p r : ℕ}
    (hp : p.Prime) (hpo : p % 2 = 1)
    (hG : ∀ x : G, p • x = 0) (hK : ∀ y : K, r • y = 0)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ x, B x x = 0) (hAltD : ∀ x, D x x = 0)
    (u v : G × K) (T : Set (G × K)) (hNegT : ∀ a ∈ T, -a ∈ T)
    (hPair : B u.1 v.1 ≠ 0) (tailOrth : ∀ a ∈ T, B a.1 u.1 = 0)
    (hV : D u.2 v.2 = 0) (hOrth : ∀ a ∈ T, D u.2 a.2 = 0)
    (W : Set (G × K))
    (outer : ∀ a ∈ W, B u.1 a.1 ≠ 0 ∧ B u.1 a.1 ≠ -(B u.1 v.1))
    (aligned : ∀ a ∈ W, B u.1 a.1 = B u.1 v.1 → B a.1 v.1 = 0)
    (distinct : Set.InjOn (fun a : G × K => B u.1 a.1) W)
    (orthW : ∀ a ∈ W, D u.2 a.2 = 0)
    (rest : ∀ (L : AddSubgroup G) (K' : Type v) [AddCommGroup K'] [Finite K'],
      (∀ y : K', r • y = 0) →
      ∀ (D' : Pairing K' (ZMod r)), (∀ y, D' y y = 0) →
      ∀ f : G × K → L × K', (∀ a ∈ T, f (-a) = -(f a)) →
      (∀ a ∈ T, ∀ b ∈ T, B (f a).1.1 (f b).1.1 = B a.1 b.1) →
      (∀ a ∈ T, ∀ b ∈ T, D' (f a).2 (f b).2 = D a.2 b.2) →
      HasCover (directionStep (productPairing (pullPairing B L.subtype) D') (f '' T))
        (active (productPairing (pullPairing B L.subtype) D') (f '' T))) :
    HasCover (directionStep (productPairing B D) (adjoinSignedFamily W (adjoinSigned u (adjoinSigned v T))))
      (active (productPairing B D) (adjoinSignedFamily W (adjoinSigned u (adjoinSigned v T)))) :=
  cover_product_with_compatible_neighbors_preserving hp hpo hG hK B D hAltB hAltD
    u v T hNegT hPair tailOrth hV hOrth W outer (fun a ha he => Or.inl (aligned a ha he))
    distinct orthW rest

set_option maxHeartbeats 2100000 in
/-- A shifted neighbor and a family of distinct outward neighbors can be
removed together when the second pairing separates reserved positions. -/
theorem cover_product_with_shifted_family_with_probes_preserving [Finite G] [Finite K] {p r : ℕ}
    (hp : p.Prime) (hpo : p % 2 = 1)
    (hG : ∀ x : G, p • x = 0) (hK : ∀ y : K, r • y = 0)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ x, B x x = 0) (hAltD : ∀ x, D x x = 0)
    (u v w : G × K) (T : Set (G × K)) (hNegT : ∀ z ∈ T, -z ∈ T)
    (hPair : B u.1 v.1 ≠ 0) (hLeaf : ∀ z ∈ T, B z.1 u.1 = 0)
    (hSame : B u.1 w.1 = B u.1 v.1) (hShift : B w.1 v.1 ≠ 0)
    (hV : D u.2 v.2 = 0) (hW : D u.2 w.2 = 0) (hOrth : ∀ z ∈ T, D u.2 z.2 = 0)
    (More : Set (G × K))
    (outer : ∀ z ∈ More, B u.1 z.1 ≠ 0 ∧ B u.1 z.1 ≠ -(B u.1 v.1) ∧ B u.1 z.1 ≠ B u.1 v.1)
    (reservations :
      (∀ z ∈ More, B u.1 z.1 ≠ -(B u.1 v.1 + B u.1 v.1) ∧ B u.1 z.1 ≠ B u.1 v.1 + B u.1 v.1) ∨
      (D w.2 v.2 = 0 ∧ ∀ z ∈ More,
        (B u.1 z.1 = -(B u.1 v.1 + B u.1 v.1) → D z.2 v.2 ≠ 0) ∧
        (B u.1 z.1 = B u.1 v.1 + B u.1 v.1 → D z.2 v.2 ≠ 0 ∨ D z.2 w.2 ≠ 0)))
    (distinct : Set.InjOn (fun z : G × K => B u.1 z.1) More) (orthMore : ∀ z ∈ More, D u.2 z.2 = 0)
    (rest : ∀ (L : AddSubgroup G) (K' : Type v) [AddCommGroup K'] [Finite K'],
      (∀ y : K', r • y = 0) →
      ∀ (D' : Pairing K' (ZMod r)), (∀ y, D' y y = 0) →
      ∀ f : G × K → L × K', (∀ a ∈ T, f (-a) = -(f a)) →
      (∀ a ∈ T, ∀ b ∈ T, B (f a).1.1 (f b).1.1 = B a.1 b.1) →
      (∀ a ∈ T, ∀ b ∈ T, D' (f a).2 (f b).2 = D a.2 b.2) →
      HasCover (directionStep (productPairing (pullPairing B L.subtype) D') (f '' T))
        (active (productPairing (pullPairing B L.subtype) D') (f '' T))) :
    HasCover (directionStep (productPairing B D)
        (adjoinSignedFamily More (adjoinSigned w (adjoinSigned u (adjoinSigned v T)))))
      (active (productPairing B D)
        (adjoinSignedFamily More (adjoinSigned w (adjoinSigned u (adjoinSigned v T))))) := by
  let Q₀ := adjoinSigned v T
  let Q₁ := adjoinSigned w Q₀
  let Q := adjoinSignedFamily More Q₁
  have vQ : v ∈ Q := Or.inl (Or.inl (Or.inr (Or.inl rfl)))
  have wQ : w ∈ Q := Or.inl (Or.inr (Or.inl rfl))
  have tailQ (z : G × K) (hz : z ∈ T) : z ∈ Q := Or.inl (Or.inl (Or.inl hz))
  have moreQ (z : G × K) (hz : z ∈ More) : z ∈ Q := Or.inr (Or.inl hz)
  have hU : ∀ z ∈ Q, D u.2 z.2 = 0 := by
    rintro z (((ht | rfl | rfl) | rfl | rfl) | hm | ⟨a,ha,rfl⟩)
    · exact hOrth z ht
    · exact hV
    · simpa only [Prod.snd_neg,map_neg,neg_eq_zero] using hV
    · exact hW
    · simpa only [Prod.snd_neg,map_neg,neg_eq_zero] using hW
    · exact orthMore z hm
    · simpa only [Prod.snd_neg,map_neg,neg_eq_zero] using orthMore a ha
  have reorder {X : Type (max u v)} [AddCommGroup X] (a b : X) (S : Set X) :
      adjoinSigned a (adjoinSigned b S) = adjoinSigned b (adjoinSigned a S) := by
    rw [← adjoinSignedFamily_singleton b S,adjoinSigned_family_comm,adjoinSignedFamily_singleton]
  rw [reorder w u (adjoinSigned v T),← adjoinSigned_family_comm]
  change HasCover (directionStep (productPairing B D) (adjoinSigned u Q))
    (active (productPairing B D) (adjoinSigned u Q))
  apply cover_product_from_pure_models_preserving hK B D hAltD u Q hU
  intro K' _ _ hK' D' hAltD' f hFst hNeg hSecond _
  have hImage : f '' Q = adjoinSignedFamily (f '' More) (adjoinSigned (f w) (adjoinSigned (f v) (f '' T))) := by
    change f '' adjoinSignedFamily More (adjoinSigned w (adjoinSigned v T)) = _
    rw [image_signed_family_of_neg f More Q₁ (fun z hz => hNeg z (moreQ z hz)),
      image_adjoinSigned_of_map_neg f w Q₀ (hNeg w wQ),
      image_adjoinSigned_of_map_neg f v T (hNeg v vQ)]
  rw [hImage,adjoinSigned_family_comm,reorder (u.1,0) (f w) (adjoinSigned (f v) (f '' T))]
  have hfNeg : ∀ z ∈ f '' T, -z ∈ f '' T := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨-z,hNegT _ hz,hNeg z (tailQ z hz)⟩
  have hLane : ∀ z ∈ f '' T, B z.1 u.1 = 0 := by
    rintro _ ⟨z,hz,rfl⟩
    rw [hFst z (tailQ z hz)]
    exact hLeaf z hz
  have hfOuter : ∀ z ∈ f '' More, B u.1 z.1 ≠ 0 ∧ B u.1 z.1 ≠ -(B u.1 (f v).1) ∧
      B u.1 z.1 ≠ B u.1 (f v).1 := by
    rintro _ ⟨z,hz,rfl⟩
    simpa only [hFst z (moreQ z hz), hFst v vQ] using outer z hz
  have hfReservations :
      (∀ z ∈ f '' More, B u.1 z.1 ≠ -(B u.1 (f v).1 + B u.1 (f v).1) ∧
        B u.1 z.1 ≠ B u.1 (f v).1 + B u.1 (f v).1) ∨
      (D' (f w).2 (f v).2 = 0 ∧ ∀ z ∈ f '' More,
        (B u.1 z.1 = -(B u.1 (f v).1 + B u.1 (f v).1) → D' z.2 (f v).2 ≠ 0) ∧
        (B u.1 z.1 = B u.1 (f v).1 + B u.1 (f v).1 →
          D' z.2 (f v).2 ≠ 0 ∨ D' z.2 (f w).2 ≠ 0)) := by
    rcases reservations with separated | ⟨orthVW, cross⟩
    · left
      rintro _ ⟨z, hz, rfl⟩
      simpa only [hFst z (moreQ z hz), hFst v vQ] using separated z hz
    · right
      refine ⟨(hSecond w wQ v vQ).trans orthVW, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      simpa only [hFst z (moreQ z hz), hFst v vQ,
        hSecond z (moreQ z hz) v vQ, hSecond z (moreQ z hz) w wQ] using cross z hz
  have hfDistinct : Set.InjOn (fun z : G × K' => B u.1 z.1) (f '' More) := by
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ he
    change B u.1 (f a).1 = B u.1 (f b).1 at he
    rw [hFst a (moreQ a ha),hFst b (moreQ b hb)] at he
    exact congrArg f (distinct ha hb he)
  apply cover_product_pure_leaf_shifted_family_with_probes_preserving hp hpo hG B D' hAltB hAltD'
    u.1 (f v) (f w) (f '' T) hfNeg (by rwa [hFst v vQ]) hLane
    (by rwa [hFst w wQ,hFst v vQ]) (by rwa [hFst w wQ,hFst v vQ]) (f '' More) hfOuter hfReservations hfDistinct
  intro L g hSnd hFirst
  rw [Set.image_image]
  apply rest L K' hK' D' hAltD' (g ∘ f)
  · intro z hz
    change g (f (-z)) = -g (f z)
    rw [hNeg z (tailQ z hz),map_neg]
  · intro a ha b hb
    have he := hFirst (f a) ⟨a,ha,rfl⟩ (f b) ⟨b,hb,rfl⟩
    change B (g (f a)).1.1 (g (f b)).1.1 = B a.1 b.1
    rwa [hFst a (tailQ a ha),hFst b (tailQ b hb)] at he
  · intro a ha b hb
    change D' (g (f a)).2 (g (f b)).2 = D a.2 b.2
    rw [hSnd,hSnd]
    exact hSecond _ (tailQ a ha) _ (tailQ b hb)

set_option maxHeartbeats 2100000 in
/-- A shifted neighbor and a family of distinct outward neighbors can be
removed together. Both pairing matrices are kept on the remaining family. -/
theorem cover_product_with_shifted_family_preserving [Finite G] [Finite K] {p r : ℕ}
    (hp : p.Prime) (hpo : p % 2 = 1)
    (hG : ∀ x : G, p • x = 0) (hK : ∀ y : K, r • y = 0)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ x, B x x = 0) (hAltD : ∀ x, D x x = 0)
    (u v w : G × K) (T : Set (G × K)) (hNegT : ∀ z ∈ T, -z ∈ T)
    (hPair : B u.1 v.1 ≠ 0) (hLeaf : ∀ z ∈ T, B z.1 u.1 = 0)
    (hSame : B u.1 w.1 = B u.1 v.1) (hShift : B w.1 v.1 ≠ 0)
    (hV : D u.2 v.2 = 0) (hW : D u.2 w.2 = 0) (hOrth : ∀ z ∈ T, D u.2 z.2 = 0)
    (More : Set (G × K))
    (outer : ∀ z ∈ More, B u.1 z.1 ≠ 0 ∧ B u.1 z.1 ≠ -(B u.1 v.1) ∧ B u.1 z.1 ≠ B u.1 v.1 ∧
      B u.1 z.1 ≠ -(B u.1 v.1 + B u.1 v.1) ∧ B u.1 z.1 ≠ B u.1 v.1 + B u.1 v.1)
    (distinct : Set.InjOn (fun z : G × K => B u.1 z.1) More) (orthMore : ∀ z ∈ More, D u.2 z.2 = 0)
    (rest : ∀ (L : AddSubgroup G) (K' : Type v) [AddCommGroup K'] [Finite K'],
      (∀ y : K', r • y = 0) →
      ∀ (D' : Pairing K' (ZMod r)), (∀ y, D' y y = 0) →
      ∀ f : G × K → L × K', (∀ a ∈ T, f (-a) = -(f a)) →
      (∀ a ∈ T, ∀ b ∈ T, B (f a).1.1 (f b).1.1 = B a.1 b.1) →
      (∀ a ∈ T, ∀ b ∈ T, D' (f a).2 (f b).2 = D a.2 b.2) →
      HasCover (directionStep (productPairing (pullPairing B L.subtype) D') (f '' T))
        (active (productPairing (pullPairing B L.subtype) D') (f '' T))) :
    HasCover (directionStep (productPairing B D)
        (adjoinSignedFamily More (adjoinSigned w (adjoinSigned u (adjoinSigned v T)))))
      (active (productPairing B D)
        (adjoinSignedFamily More (adjoinSigned w (adjoinSigned u (adjoinSigned v T))))) :=
  cover_product_with_shifted_family_with_probes_preserving hp hpo hG hK B D hAltB hAltD
    u v w T hNegT hPair hLeaf hSame hShift hV hW hOrth More
    (fun z hz => ⟨(outer z hz).1, (outer z hz).2.1, (outer z hz).2.2.1⟩)
    (Or.inl fun z hz => (outer z hz).2.2.2) distinct orthMore rest


set_option maxHeartbeats 1000000 in
theorem cover_product_with_aligned_neighbors [Finite G] [Finite K] {p r l : ℕ}
    (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r) (hpo : p % 2 = 1) (hro : r % 2 = 1)
    (hG : ∀ x : G,p • x = 0) (hK : ∀ y : K,r • y = 0)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ x,B x x = 0) (hAltD : ∀ x,D x x = 0)
    (u v : G × K) (q : Fin l → G × K) (hl : l ≤ 4)
    (hPair : B u.1 v.1 ≠ 0) (tailOrth : ∀ i,B (q i).1 u.1 = 0)
    (hV : D u.2 v.2 = 0) (hOrth : ∀ i,D u.2 (q i).2 = 0)
    (W : Set (G × K))
    (outer : ∀ a ∈ W,B u.1 a.1 ≠ 0 ∧ B u.1 a.1 ≠ -(B u.1 v.1))
    (aligned : ∀ a ∈ W,B u.1 a.1 = B u.1 v.1 → B a.1 v.1 = 0)
    (distinct : Set.InjOn (fun a : G × K => B u.1 a.1) W)
    (orthW : ∀ a ∈ W,D u.2 a.2 = 0) :
    HasCover (directionStep (productPairing B D)
      (adjoinSignedFamily W (adjoinSigned u (adjoinSigned v (indexedSignedDirections q)))))
      (active (productPairing B D)
        (adjoinSignedFamily W (adjoinSigned u (adjoinSigned v (indexedSignedDirections q))))) := by
  let T := indexedSignedDirections q
  have negT : ∀ a ∈ T, -a ∈ T := by
    rintro a ⟨i,rfl | rfl⟩
    · exact ⟨i,Or.inr rfl⟩
    · exact ⟨i,Or.inl (neg_neg _)⟩
  have hLeaf (a : G × K) (ha : a ∈ T) : B a.1 u.1 = 0 := by
    obtain ⟨i,rfl | rfl⟩ := ha
    · exact tailOrth i
    · simpa only [Prod.fst_neg,map_neg,AddMonoidHom.neg_apply,neg_eq_zero] using tailOrth i
  have hOrthT (a : G × K) (ha : a ∈ T) : D u.2 a.2 = 0 := by
    obtain ⟨i,rfl | rfl⟩ := ha
    · exact hOrth i
    · simpa only [Prod.snd_neg,map_neg,neg_eq_zero] using hOrth i
  apply cover_product_with_aligned_neighbors_preserving hp hpo hG hK B D hAltB hAltD
    u v T negT hPair hLeaf hV hOrthT W outer aligned distinct orthW
  intro L K' _ _ _ D' hAltD' f hNeg _ _
  have hRemain : f '' T = indexedSignedDirections (f ∘ q) :=
    image_indexed_signed_of_neg q f (fun i => hNeg _ ⟨i,Or.inl rfl⟩)
  rw [hRemain]
  exact cover_product_at_most_four hp hr cop hpo hro (pullPairing B L.subtype) D'
    (fun z => hAltB z.1) hAltD' (f ∘ q) hl

set_option maxHeartbeats 1000000 in
theorem cover_product_with_distinct_neighbors [Finite G] [Finite K] {p r l : ℕ}
    (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r) (hpo : p % 2 = 1) (hro : r % 2 = 1)
    (hG : ∀ x : G,p • x = 0) (hK : ∀ y : K,r • y = 0)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ x,B x x = 0) (hAltD : ∀ x,D x x = 0)
    (u v : G × K) (q : Fin l → G × K) (hl : l ≤ 4)
    (hPair : B u.1 v.1 ≠ 0) (tailOrth : ∀ i,B (q i).1 u.1 = 0)
    (hV : D u.2 v.2 = 0) (hOrth : ∀ i,D u.2 (q i).2 = 0)
    (W : Set (G × K))
    (outer : ∀ a ∈ W,B u.1 a.1 ≠ 0 ∧ B u.1 a.1 ≠ B u.1 v.1 ∧ B u.1 a.1 ≠ -(B u.1 v.1))
    (distinct : Set.InjOn (fun a : G × K => B u.1 a.1) W)
    (orthW : ∀ a ∈ W,D u.2 a.2 = 0) :
    HasCover (directionStep (productPairing B D)
      (adjoinSignedFamily W (adjoinSigned u (adjoinSigned v (indexedSignedDirections q)))))
      (active (productPairing B D)
        (adjoinSignedFamily W (adjoinSigned u (adjoinSigned v (indexedSignedDirections q))))) := by
  exact cover_product_with_aligned_neighbors hp hr cop hpo hro hG hK B D hAltB hAltD u v q hl
    hPair tailOrth hV hOrth W (fun a ha => ⟨(outer a ha).1,(outer a ha).2.2⟩)
    (fun a ha he => ((outer a ha).2.1 he).elim) distinct orthW
open OMA.S_mo_482432

set_option maxHeartbeats 1400000 in
/-- The original inequality follows with arbitrarily many distinct
transverse neighbors of a direction isolated in the second prime,
as long as at most four other directions remain. -/
theorem mo_482432_two_prime_with_aligned_neighbors {p r l n : ℕ}
    (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r) (hpo : p % 2 = 1) (hro : r % 2 = 1)
    (P Q W : Finset (Vec (p*r) n)) (u v : Vec (p*r) n) (q : Fin l → Vec (p*r) n) (hl : l ≤ 4)
    (hQ : Q = W ∪ insert u (insert v (Finset.univ.image q)))
    (hPair : (ZMod.chineseRemainder cop (pairing u v)).1 ≠ 0)
    (tailOrth : ∀ i,(ZMod.chineseRemainder cop (pairing (q i) u)).1 = 0)
    (outer : ∀ a ∈ W,(ZMod.chineseRemainder cop (pairing u a)).1 ≠ 0 ∧
      (ZMod.chineseRemainder cop (pairing u a)).1 ≠ -(ZMod.chineseRemainder cop (pairing u v)).1)
    (aligned : ∀ a ∈ W,(ZMod.chineseRemainder cop (pairing u a)).1 =
      (ZMod.chineseRemainder cop (pairing u v)).1 → (ZMod.chineseRemainder cop (pairing a v)).1 = 0)
    (distinct : Set.InjOn (fun a => (ZMod.chineseRemainder cop (pairing u a)).1) (W : Set (Vec (p*r) n)))
    (hSecond : ∀ w ∈ Q,(ZMod.chineseRemainder cop (pairing u w)).2 = 0)
    (detect : ∀ x ∈ P,∃ w ∈ Q,pairing x w ≠ 0) :
    P.card ≤ (values P Q).ncard := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero r := ⟨hr.ne_zero⟩
  let : NeZero (p*r) := ⟨mul_ne_zero hp.ne_zero hr.ne_zero⟩
  let F := vectorsCRT cop n
  let e := F.symm
  let B : Pairing (Vec p n) (ZMod p) := matrixPairing
  let D : Pairing (Vec r n) (ZMod r) := matrixPairing
  let S := adjoinSignedFamily (W : Set (Vec (p*r) n))
    (adjoinSigned u (adjoinSigned v (indexedSignedDirections q)))
  have hSigned : signedDirectionsOfFinset Q = S := by
    rw [hQ,signedDirectionsOfFinset_union,signedDirectionsOfFinset_insert,signedDirectionsOfFinset_insert,
      signed_image_indexed]
    ext x
    change (∃ y ∈ W,x = y ∨ x = -y) ∨
      x ∈ adjoinSigned u (adjoinSigned v (indexedSignedDirections q)) ↔ x ∈ S
    constructor
    · rintro (⟨y,hy,h | h⟩ | hs)
      · exact Or.inr (Or.inl (h.symm ▸ hy))
      · exact Or.inr (Or.inr ⟨y,hy,h.symm⟩)
      · exact Or.inl hs
    · rintro (h | h | ⟨y,hy,he⟩)
      · exact Or.inr h
      · exact Or.inl ⟨x,h,Or.inl rfl⟩
      · exact Or.inl ⟨y,hy,Or.inr he.symm⟩
  have first (x y : Vec (p*r) n) :
      B (F x).1 (F y).1 = (ZMod.chineseRemainder cop (pairing x y)).1 :=
    (congrArg Prod.fst (vectorsCRT_pairing cop x y)).symm
  have second (x y : Vec (p*r) n) :
      D (F x).2 (F y).2 = (ZMod.chineseRemainder cop (pairing x y)).2 :=
    (congrArg Prod.snd (vectorsCRT_pairing cop x y)).symm
  have vQ : v ∈ Q := by
    rw [hQ]
    exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have qQ (i : Fin l) : q i ∈ Q := by
    rw [hQ]
    exact Finset.mem_union_right _ (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
  apply matrix_values_bound_of_cover P Q S (fun x => by rw [← hSigned]; exact Iff.rfl) ?_ detect
  apply cover_via_zero_equiv e (productPairing B D) matrixPairing S
  · intro x y
    have h : ZMod.chineseRemainder cop (matrixPairing (e x) (e y)) =
        productPairing B D x y := by
      simpa only [F,e,AddEquiv.apply_symm_apply] using vectorsCRT_pairing cop (e x) (e y)
    rw [← h]
    constructor
    · intro hz
      exact (ZMod.chineseRemainder cop).injective (hz.trans (map_zero _).symm)
    · intro hz
      rw [hz,map_zero]
  · have hPre : e ⁻¹' indexedSignedDirections q = indexedSignedDirections (F ∘ q) := by
      have hMinus (i : Fin l) : e (-(F (q i))) = -(q i) :=
        (map_neg e _).trans (congrArg Neg.neg (F.symm_apply_apply _))
      ext x
      constructor
      · rintro ⟨i,h | h⟩
        · exact ⟨i,Or.inl (e.injective (h.trans (F.symm_apply_apply _).symm))⟩
        · exact ⟨i,Or.inr (e.injective (h.trans (hMinus i).symm))⟩
      · rintro ⟨i,rfl | rfl⟩
        · exact ⟨i,Or.inl (F.symm_apply_apply _)⟩
        · exact ⟨i,Or.inr (hMinus i)⟩
    have hW : e ⁻¹' (W : Set (Vec (p*r) n)) = F '' (W : Set (Vec (p*r) n)) := by
      ext x
      constructor
      · intro hx
        exact ⟨e x,hx,F.apply_symm_apply x⟩
      · rintro ⟨w,hw,rfl⟩
        change e (F w) ∈ W
        rwa [F.symm_apply_apply]
    change HasCover (directionStep (productPairing B D) (e ⁻¹' adjoinSignedFamily (W : Set _)
      (adjoinSigned u (adjoinSigned v (indexedSignedDirections q))))) _
    rw [preimage_signed_family_equiv,hW,preimage_adjoinSigned_equiv,preimage_adjoinSigned_equiv,hPre]
    apply cover_product_with_aligned_neighbors hp hr cop hpo hro
      (fun x => funext (fun j => ZModModule.char_nsmul_eq_zero p (x j)))
      (fun x => funext (fun j => ZModModule.char_nsmul_eq_zero r (x j)))
      B D matrixPairing_alt matrixPairing_alt (F u) (F v) (F ∘ q) hl
      (by rwa [first]) (fun i => (first (q i) u).trans (tailOrth i))
      ((second u v).trans (hSecond v vQ)) (fun i => (second u (q i)).trans (hSecond _ (qQ i)))
      (F '' (W : Set (Vec (p*r) n)))
    · rintro _ ⟨a,ha,rfl⟩
      simpa only [first] using outer a ha
    · rintro _ ⟨a,ha,rfl⟩ he
      simp only [first] at he ⊢
      exact aligned a ha he
    · rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ he
      exact congrArg F (distinct ha hb (by simpa only [first] using he))
    · rintro _ ⟨a,ha,rfl⟩
      rw [second]
      apply hSecond a
      rw [hQ]
      exact Finset.mem_union_left _ ha

set_option maxHeartbeats 1000000 in
theorem mo_482432_two_prime_with_distinct_neighbors {p r l n : ℕ}
    (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r) (hpo : p % 2 = 1) (hro : r % 2 = 1)
    (P Q W : Finset (Vec (p*r) n)) (u v : Vec (p*r) n) (q : Fin l → Vec (p*r) n) (hl : l ≤ 4)
    (hQ : Q = W ∪ insert u (insert v (Finset.univ.image q)))
    (hPair : (ZMod.chineseRemainder cop (pairing u v)).1 ≠ 0)
    (tailOrth : ∀ i,(ZMod.chineseRemainder cop (pairing (q i) u)).1 = 0)
    (outer : ∀ a ∈ W,(ZMod.chineseRemainder cop (pairing u a)).1 ≠ 0 ∧
      (ZMod.chineseRemainder cop (pairing u a)).1 ≠ (ZMod.chineseRemainder cop (pairing u v)).1 ∧
      (ZMod.chineseRemainder cop (pairing u a)).1 ≠ -(ZMod.chineseRemainder cop (pairing u v)).1)
    (distinct : Set.InjOn (fun a => (ZMod.chineseRemainder cop (pairing u a)).1) (W : Set (Vec (p*r) n)))
    (hSecond : ∀ w ∈ Q,(ZMod.chineseRemainder cop (pairing u w)).2 = 0)
    (detect : ∀ x ∈ P,∃ w ∈ Q,pairing x w ≠ 0) :
    P.card ≤ (values P Q).ncard := by
  exact mo_482432_two_prime_with_aligned_neighbors hp hr cop hpo hro P Q W u v q hl hQ hPair tailOrth
    (fun a ha => ⟨(outer a ha).1,(outer a ha).2.2⟩)
    (fun a ha he => ((outer a ha).2.1 he).elim) distinct hSecond detect
end NonorthogonalSums

#print axioms NonorthogonalSums.cover_product_with_aligned_neighbors
#print axioms NonorthogonalSums.cover_product_with_distinct_neighbors
#print axioms NonorthogonalSums.mo_482432_two_prime_with_aligned_neighbors
#print axioms NonorthogonalSums.mo_482432_two_prime_with_distinct_neighbors
#print axioms NonorthogonalSums.cover_product_with_aligned_neighbors_preserving
#print axioms NonorthogonalSums.cover_product_with_shifted_family_preserving
#print axioms NonorthogonalSums.cover_product_with_compatible_neighbors_preserving

#print axioms NonorthogonalSums.cover_product_with_shifted_family_with_probes_preserving

#print axioms NonorthogonalSums.cover_product_with_two_sided_neighbors_preserving
