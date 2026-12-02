import NeighborRemoval

namespace NonorthogonalSums

universe u v

variable {G : Type u} {K : Type v} [AddCommGroup G] [AddCommGroup K]

/-- A tail may be covered in any finite ambient group that carries its
two original pairing matrices on the projected directions. -/
def ProjectedTailCover {p r : ℕ} (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (T : Set (G × K)) : Prop :=
  ∀ (G' : Type u) (K' : Type v) [AddCommGroup G'] [AddCommGroup K'] [Finite G'] [Finite K'],
    (∀ x : G', p • x = 0) → (∀ x : K', r • x = 0) →
    ∀ (B' : Pairing G' (ZMod p)) (D' : Pairing K' (ZMod r)),
    (∀ x, B' x x = 0) → (∀ x, D' x x = 0) →
    ∀ f : G × K → G' × K', (∀ x ∈ T, f (-x) = -(f x)) →
    (∀ x ∈ T, ∀ y ∈ T, B' (f x).1 (f y).1 = B x.1 y.1) →
    (∀ x ∈ T, ∀ y ∈ T, D' (f x).2 (f y).2 = D x.2 y.2) →
    HasCover (directionStep (productPairing B' D') (f '' T))
      (active (productPairing B' D') (f '' T))

theorem cover_product_swap {p r : ℕ} (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (S : Set (G × K)) (h : HasCover (directionStep (productPairing B D) S) (active (productPairing B D) S)) :
    HasCover (directionStep (productPairing D B) (Prod.swap '' S))
      (active (productPairing D B) (Prod.swap '' S)) := by
  let e : G × K ≃+ K × G := AddEquiv.prodComm
  apply cover_via_zero_equiv e (productPairing B D) (productPairing D B) (e '' S)
  · intro x y
    change (B x.1 y.1,D x.2 y.2) = 0 ↔ (D x.2 y.2,B x.1 y.1) = 0
    exact ⟨fun he => Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he),
      fun he => Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he)⟩
  · rw [Set.preimage_image_eq _ e.injective]
    exact h

private theorem swap_projected_tail {p r : ℕ} (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (T : Set (G × K)) (h : ProjectedTailCover B D T) :
    ProjectedTailCover D B (Prod.swap '' T) := by
  intro V U _ _ _ _ hV hU D' B' hD' hB' f hf hSecond hFirst
  let g (x : G × K) : U × V := (f x.swap).swap
  have hg (x : G × K) (hx : x ∈ T) : g (-x) = -(g x) := by
    have he := hf x.swap (Set.mem_image_of_mem Prod.swap hx)
    exact congrArg Prod.swap he
  have hc := h U V hU hV B' D' hB' hD' g hg
    (fun x hx y hy => hFirst x.swap (Set.mem_image_of_mem Prod.swap hx) y.swap (Set.mem_image_of_mem Prod.swap hy))
    (fun x hx y hy => hSecond x.swap (Set.mem_image_of_mem Prod.swap hx) y.swap (Set.mem_image_of_mem Prod.swap hy))
  have hSet : Prod.swap '' (g '' T) = f '' (Prod.swap '' T) := by
    ext y
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,he⟩
      exact ⟨x.swap,⟨x,hx,rfl⟩,by simpa only [g,Prod.swap_swap] using he⟩
    · rintro ⟨_,⟨x,hx,rfl⟩,he⟩
      exact ⟨g x,⟨x,hx,rfl⟩,by simpa only [g,Prod.swap_swap] using he⟩
  rw [← hSet]
  exact cover_product_swap B' D' _ hc

theorem cover_adjoin_orthogonal_direction {X C : Type*} [AddCommGroup X] [AddCommGroup C]
    (B : Pairing X C) (T : Set X) (a : X) (hAlt : B a a = 0)
    (hOrth : ∀ q ∈ T, B a q = 0)
    (hCover : HasCover (directionStep B T) (active B T)) :
    HasCover (directionStep B (adjoinSigned a T)) (active B (adjoinSigned a T)) := by
  classical
  let R := directionStep B (adjoinSigned a T)
  let A := active B T
  let E : Set X := {x | x ∉ A ∧ B x a ≠ 0}
  have hOld : HasCover R A := hCover.mono_rel (by
    rintro x y ⟨q,hq,hn,he⟩
    exact ⟨q,Or.inl hq,hn,he⟩)
  have hNew : HasCover R E := by
    refine ⟨fun x => x+a,?_,fun x hx y hy he => add_right_cancel he,?_⟩
    · rintro x ⟨hx,hn⟩
      refine ⟨?_,?_⟩
      · rintro ⟨q,hq,hq0⟩
        apply hx
        exact ⟨q,hq,by simpa only [map_add,AddMonoidHom.add_apply,hOrth q hq,add_zero] using hq0⟩
      · simpa only [map_add,AddMonoidHom.add_apply,hAlt,add_zero] using hn
    · intro x hx
      exact ⟨a,Or.inr (Or.inl rfl),hx.2,rfl⟩
  have hWhole : active B (adjoinSigned a T) = A ∪ E := by
    ext x
    constructor
    · rintro ⟨q,hq,hn⟩
      by_cases hx : x ∈ A
      · exact Or.inl hx
      rcases hq with hq | rfl | rfl
      · exact (hx ⟨q,hq,hn⟩).elim
      · exact Or.inr ⟨hx,hn⟩
      · exact Or.inr ⟨hx,by simpa only [map_neg,neg_ne_zero] using hn⟩
    · rintro (⟨q,hq,hn⟩ | hx)
      · exact ⟨q,Or.inl hq,hn⟩
      · exact ⟨a,Or.inr (Or.inl rfl),hx.2⟩
  rw [hWhole]
  exact hOld.union hNew (Set.disjoint_left.mpr (fun _ hx hy => hy.1 hx))

private theorem cover_primary_two [Finite G] [Finite K] {p r : ℕ}
    (hp : p.Prime) (hpo : p % 2 = 1)
    (hG : ∀ x : G, p • x = 0) (hK : ∀ x : K, r • x = 0)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ x, B x x = 0) (hAltD : ∀ x, D x x = 0)
    (a b c : G × K) (T : Set (G × K)) (negT : ∀ x ∈ T, -x ∈ T)
    (hValid : NeighborRemoval.twoConditions (fun x y => B x.1 y.1)
      (fun x y => D x.2 y.2) T a b c)
    (rest : ProjectedTailCover B D T) :
    HasCover (directionStep (productPairing B D) (adjoinSigned c (adjoinSigned a (adjoinSigned b T))))
      (active (productPairing B D) (adjoinSigned c (adjoinSigned a (adjoinSigned b T)))) := by
  obtain ⟨hB,hC,hD,hE,hTail⟩ := hValid
  apply cover_product_with_two_neighbors_preserving hp hpo hG hK B D hAltB hAltD a b c T
    negT hB (fun x hx => (hTail x hx).1) hC hD hE (fun x hx => (hTail x hx).2)
  intro L K' _ _ hAnn D' hAltD' f hNeg first second
  exact rest L K' (fun x => Subtype.ext (hG x.1)) hAnn (pullPairing B L.subtype) D'
    (fun x => hAltB x.1) hAltD' f hNeg first second

private theorem cover_primary_aligned [Finite G] [Finite K] {p r : ℕ}
    (hp : p.Prime) (hpo : p % 2 = 1)
    (hG : ∀ x : G, p • x = 0) (hK : ∀ x : K, r • x = 0)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ x, B x x = 0) (hAltD : ∀ x, D x x = 0)
    (a b : G × K) (W T : Set (G × K)) (negT : ∀ x ∈ T, -x ∈ T)
    (hValid : NeighborRemoval.alignedConditions (fun x y => B x.1 y.1)
      (fun x y => D x.2 y.2) T a b W)
    (rest : ProjectedTailCover B D T) :
    HasCover (directionStep (productPairing B D) (adjoinSignedFamily W (adjoinSigned a (adjoinSigned b T))))
      (active (productPairing B D) (adjoinSignedFamily W (adjoinSigned a (adjoinSigned b T)))) := by
  obtain ⟨hB,hD,hTail,hOuter,hAlign,hDistinct,hOrth⟩ := hValid
  apply cover_product_with_compatible_neighbors_preserving hp hpo hG hK B D hAltB hAltD a b T
    negT hB (fun x hx => (hTail x hx).1) hD (fun x hx => (hTail x hx).2) W hOuter hAlign hDistinct hOrth
  intro L K' _ _ hAnn D' hAltD' f hNeg first second
  exact rest L K' (fun x => Subtype.ext (hG x.1)) hAnn (pullPairing B L.subtype) D'
    (fun x => hAltB x.1) hAltD' f hNeg first second

private theorem cover_primary_two_sided [Finite G] [Finite K] {p r : ℕ}
    (hp : p.Prime) (hpo : p % 2 = 1)
    (hG : ∀ x : G, p • x = 0) (hK : ∀ x : K, r • x = 0)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ x, B x x = 0) (hAltD : ∀ x, D x x = 0)
    (a b : G × K) (W T : Set (G × K)) (negT : ∀ x ∈ T, -x ∈ T)
    (hValid : NeighborRemoval.twoSidedConditions (fun x y => B x.1 y.1)
      (fun x y => D x.2 y.2) T a b W)
    (rest : ProjectedTailCover B D T) :
    HasCover (directionStep (productPairing B D) (adjoinSignedFamily W (adjoinSigned a (adjoinSigned b T))))
      (active (productPairing B D) (adjoinSignedFamily W (adjoinSigned a (adjoinSigned b T)))) := by
  obtain ⟨hB,hD,hTail,hOuter,hAlign,hReads,hDistinct,hOrth⟩ := hValid
  apply cover_product_with_two_sided_neighbors_preserving hp hpo hG hK B D hAltB hAltD a b T
    negT hB (fun x hx => (hTail x hx).1) hD (fun x hx => (hTail x hx).2) W hOuter hAlign hReads hDistinct hOrth
  intro L K' _ _ hAnn D' hAltD' f hNeg first second
  exact rest L K' (fun x => Subtype.ext (hG x.1)) hAnn (pullPairing B L.subtype) D'
    (fun x => hAltB x.1) hAltD' f hNeg first second

private theorem cover_primary_shifted [Finite G] [Finite K] {p r : ℕ}
    (hp : p.Prime) (hpo : p % 2 = 1)
    (hG : ∀ x : G, p • x = 0) (hK : ∀ x : K, r • x = 0)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ x, B x x = 0) (hAltD : ∀ x, D x x = 0)
    (a b c : G × K) (W T : Set (G × K)) (negT : ∀ x ∈ T, -x ∈ T)
    (hValid : NeighborRemoval.shiftedConditions (fun x y => B x.1 y.1)
      (fun x y => D x.2 y.2) T a b c W)
    (rest : ProjectedTailCover B D T) :
    HasCover (directionStep (productPairing B D)
        (adjoinSignedFamily W (adjoinSigned c (adjoinSigned a (adjoinSigned b T)))))
      (active (productPairing B D)
        (adjoinSignedFamily W (adjoinSigned c (adjoinSigned a (adjoinSigned b T))))) := by
  obtain ⟨⟨hPair,_,hV,hW,hTail⟩,hSame,hShift,hOut,hDistinct,hOrth⟩ := hValid
  apply cover_product_with_shifted_family_preserving hp hpo hG hK B D hAltB hAltD a b c T
    negT hPair (fun x hx => (hTail x hx).1) hSame hShift hV hW (fun x hx => (hTail x hx).2)
    W hOut hDistinct hOrth
  intro L K' _ _ hAnn D' hAltD' f hNeg first second
  exact rest L K' (fun x => Subtype.ext (hG x.1)) hAnn (pullPairing B L.subtype) D'
    (fun x => hAltB x.1) hAltD' f hNeg first second

set_option maxHeartbeats 1700000 in
theorem NeighborRemoval.cover_product [Finite G] [Finite K] {p r : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hpo : p % 2 = 1) (hro : r % 2 = 1)
    (hG : ∀ x : G, p • x = 0) (hK : ∀ x : K, r • x = 0)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ x, B x x = 0) (hAltD : ∀ x, D x x = 0)
    (s : NeighborRemoval (G × K)) (T : Set (G × K)) (negT : ∀ x ∈ T, -x ∈ T)
    (hValid : s.valid (fun x y => B x.1 y.1) (fun x y => D x.2 y.2) T)
    (rest : ProjectedTailCover B D T) :
    HasCover (directionStep (productPairing B D) (s.add T)) (active (productPairing B D) (s.add T)) := by
  have negSwap : ∀ x ∈ Prod.swap '' T, -x ∈ Prod.swap '' T := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨-x,negT _ hx,rfl⟩
  have swappedValid : (s.map Prod.swap).valid (fun x y : K × G => B x.2 y.2)
      (fun x y : K × G => D x.1 y.1) (Prod.swap '' T) :=
    s.valid_map T Prod.swap (fun x y => B x.1 y.1) (fun x y => D x.2 y.2)
      _ _ hValid (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
  have bringBack (h : HasCover
      (directionStep (productPairing D B) ((s.map Prod.swap).add (Prod.swap '' T)))
      (active (productPairing D B) ((s.map Prod.swap).add (Prod.swap '' T)))) :
      HasCover (directionStep (productPairing B D) (s.add T)) (active (productPairing B D) (s.add T)) := by
    have hs : Prod.swap '' ((s.map Prod.swap).add (Prod.swap '' T)) = s.add T := by
      rw [← s.image_add T Prod.swap (fun _ _ => rfl),Set.image_image]
      change id '' s.add T = s.add T
      exact Set.image_id _
    have hc := cover_product_swap D B _ h
    rwa [hs] at hc
  cases s with
  | isolated a =>
    have hBase := rest G K hG hK B D hAltB hAltD id (fun _ _ => rfl)
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    rw [Set.image_id] at hBase
    exact cover_adjoin_orthogonal_direction (productPairing B D) T a
      (Prod.ext (hAltB a.1) (hAltD a.2)) (fun q hq => Prod.ext (hValid q hq).1 (hValid q hq).2) hBase
  | two side a b c =>
    cases side
    · exact cover_primary_two hp hpo hG hK B D hAltB hAltD a b c T negT hValid rest
    · exact bringBack (cover_primary_two hr hro hK hG D B hAltD hAltB a.swap b.swap c.swap
        (Prod.swap '' T) negSwap swappedValid (swap_projected_tail B D T rest))
  | aligned side a b W =>
    cases side
    · exact cover_primary_aligned hp hpo hG hK B D hAltB hAltD a b {x | x ∈ W} T negT hValid rest
    · exact bringBack (cover_primary_aligned hr hro hK hG D B hAltD hAltB a.swap b.swap
        {x | x ∈ W.map Prod.swap} (Prod.swap '' T) negSwap swappedValid (swap_projected_tail B D T rest))
  | twoSided side a b W =>
    cases side
    · exact cover_primary_two_sided hp hpo hG hK B D hAltB hAltD a b {x | x ∈ W} T negT hValid rest
    · exact bringBack (cover_primary_two_sided hr hro hK hG D B hAltD hAltB a.swap b.swap
        {x | x ∈ W.map Prod.swap} (Prod.swap '' T) negSwap swappedValid (swap_projected_tail B D T rest))
  | shifted side a b c W =>
    cases side
    · exact cover_primary_shifted hp hpo hG hK B D hAltB hAltD a b c {x | x ∈ W} T negT hValid rest
    · exact bringBack (cover_primary_shifted hr hro hK hG D B hAltD hAltB a.swap b.swap c.swap
        {x | x ∈ W.map Prod.swap} (Prod.swap '' T) negSwap swappedValid (swap_projected_tail B D T rest))


end NonorthogonalSums

#print axioms NonorthogonalSums.NeighborRemoval.cover_product
