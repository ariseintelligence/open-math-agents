import AdaptiveNeighborCores

namespace NonorthogonalSums

open OMA.S_mo_482432

set_option maxHeartbeats 1600000 in
/-- The original inequality for any compatible family at distinct signed
first-prime levels. Its representatives may have either sign, and every
direction outside the family is among the center, its principal neighbor,
and at most four directions orthogonal to the center at both primes. -/
theorem mo_482432_two_prime_two_sided_neighbor_family {p r l n : ℕ}
    (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r) (hpo : p % 2 = 1) (hro : r % 2 = 1)
    (P Q : Finset (Vec (p*r) n)) (u v : Vec (p*r) n) (q : Fin l → Vec (p*r) n)
    (W : Set (Vec (p*r) n)) (hl : l ≤ 4)
    (hQ : signedDirectionsOfFinset Q = adjoinSignedFamily W
      (adjoinSigned u (adjoinSigned v (indexedSignedDirections q))))
    (hPair : (ZMod.chineseRemainder cop (pairing u v)).1 ≠ 0)
    (hTail : ∀ i, (ZMod.chineseRemainder cop (pairing (q i) u)).1 = 0)
    (outer : ∀ a ∈ W, (ZMod.chineseRemainder cop (pairing u a)).1 ≠ 0)
    (compatible : ∀ a ∈ W,
      ((ZMod.chineseRemainder cop (pairing u a)).1 = (ZMod.chineseRemainder cop (pairing u v)).1 ∨
        (ZMod.chineseRemainder cop (pairing u a)).1 = -(ZMod.chineseRemainder cop (pairing u v)).1) →
      (ZMod.chineseRemainder cop (pairing a v)).1 = 0 ∨ (ZMod.chineseRemainder cop (pairing a v)).2 ≠ 0)
    (compatibleReads : ∀ a ∈ W, ∀ b ∈ W,
      (ZMod.chineseRemainder cop (pairing u a)).1 = (ZMod.chineseRemainder cop (pairing u v)).1 →
      (ZMod.chineseRemainder cop (pairing u b)).1 = -(ZMod.chineseRemainder cop (pairing u v)).1 →
      (ZMod.chineseRemainder cop (pairing a v)).2 = (ZMod.chineseRemainder cop (pairing b v)).2 →
      (ZMod.chineseRemainder cop (pairing a v)).2 = 0)
    (distinct : Set.InjOn (fun a => (ZMod.chineseRemainder cop (pairing u a)).1) W)
    (hSecond : ∀ a ∈ Q, (ZMod.chineseRemainder cop (pairing u a)).2 = 0)
    (detect : ∀ z ∈ P, ∃ t ∈ Q, pairing z t ≠ 0) :
    P.card ≤ (values P Q).ncard := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero r := ⟨hr.ne_zero⟩
  let F := vectorsCRT cop n
  let B : Pairing (Vec p n) (ZMod p) := matrixPairing
  let D : Pairing (Vec r n) (ZMod r) := matrixPairing
  let T := indexedSignedDirections (F ∘ q)
  have first (a b : Vec (p*r) n) :
      B (F a).1 (F b).1 = (ZMod.chineseRemainder cop (pairing a b)).1 :=
    (congrArg Prod.fst (vectorsCRT_pairing cop a b)).symm
  have second (a b : Vec (p*r) n) :
      D (F a).2 (F b).2 = (ZMod.chineseRemainder cop (pairing a b)).2 :=
    (congrArg Prod.snd (vectorsCRT_pairing cop a b)).symm
  have orthogonal (a : Vec (p*r) n) (ha : a ∈ signedDirectionsOfFinset Q) :
      D (F u).2 (F a).2 = 0 := by
    rcases ha with ⟨t,ht,he | he⟩ <;> subst a
    · exact (second u t).trans (hSecond t ht)
    · simpa only [map_neg, Prod.snd_neg, neg_eq_zero] using (second u t).trans (hSecond t ht)
  have vQ : v ∈ signedDirectionsOfFinset Q := by
    rw [hQ]
    exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
  have qQ (i : Fin l) : q i ∈ signedDirectionsOfFinset Q := by
    rw [hQ]
    exact Or.inl (Or.inl (Or.inl ⟨i,Or.inl rfl⟩))
  have wQ (a : Vec (p*r) n) (ha : a ∈ W) : a ∈ signedDirectionsOfFinset Q := by
    rw [hQ]
    exact Or.inr (Or.inl ha)
  apply matrix_values_bound_of_crt_image_cover hp hr cop P Q ?_ detect
  change HasCover (directionStep (productPairing B D) (F '' signedDirectionsOfFinset Q))
    (active (productPairing B D) (F '' signedDirectionsOfFinset Q))
  rw [hQ, image_signed_family_of_neg F W _ (fun a _ => map_neg F a),
    image_adjoinSigned_of_map_neg F u _ (map_neg F u), image_adjoinSigned_of_map_neg F v _ (map_neg F v),
    image_indexed_signed_of_neg q F (fun i => map_neg F (q i))]
  refine cover_product_with_two_sided_neighbors_preserving hp hpo
    (fun a => funext (fun i => ZModModule.char_nsmul_eq_zero p (a i)))
    (fun a => funext (fun i => ZModModule.char_nsmul_eq_zero r (a i)))
    B D matrixPairing_alt matrixPairing_alt (F u) (F v) T ?_ (by rwa [first]) ?_ (orthogonal v vQ) ?_
    (F '' W) ?_ ?_ ?_ ?_ ?_ ?_
  · rintro _ ⟨i,rfl | rfl⟩
    · exact ⟨i,Or.inr rfl⟩
    · exact ⟨i,Or.inl (neg_neg _)⟩
  · rintro _ ⟨i,rfl | rfl⟩
    · exact (first (q i) u).trans (hTail i)
    · simpa only [Function.comp_apply, Prod.fst_neg, map_neg, AddMonoidHom.neg_apply, neg_eq_zero]
        using (first (q i) u).trans (hTail i)
  · rintro _ ⟨i,rfl | rfl⟩
    · exact orthogonal _ (qQ i)
    · simpa only [Function.comp_apply, Prod.snd_neg, map_neg, neg_eq_zero]
        using orthogonal _ (qQ i)
  · rintro _ ⟨a,ha,rfl⟩
    simpa only [first] using outer a ha
  · rintro _ ⟨a,ha,rfl⟩
    simpa only [first,second] using compatible a ha
  · rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    simpa only [first,second] using compatibleReads a ha b hb
  · rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ he
    exact congrArg F (distinct ha hb (by simpa only [first] using he))
  · rintro _ ⟨a,ha,rfl⟩
    exact orthogonal a (wQ a ha)
  · intro L K' _ _ hAnn E hAltE f hSign hFirst hSecond'
    exact ProjectedTailCover.small_indexed hp hr cop hpo hro B D (F ∘ q) hl
      L K' (fun a => Subtype.ext (funext (fun i => ZModModule.char_nsmul_eq_zero p (a.1 i))))
      hAnn (pullPairing B L.subtype) E (fun a => matrixPairing_alt a.1) hAltE f hSign hFirst hSecond'

#print axioms mo_482432_two_prime_two_sided_neighbor_family

end NonorthogonalSums
