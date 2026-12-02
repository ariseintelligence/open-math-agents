import AdaptiveNeighborCores

namespace NonorthogonalSums

universe u v
variable {G : Type u} {K : Type v} [AddCommGroup G] [AddCommGroup K] [Finite G] [Finite K]

set_option maxHeartbeats 1500000 in
/-- A pure center can be removed with three compatible neighbors in
one magnitude and a fourth in another. If the second-prime readings
of the two signed extra copies coincide, their common value is zero. -/
theorem cover_product_three_repeated_neighbors {p r : ℕ}
    (hp : p.Prime) (hpo : p % 2 = 1)
    (hG : ∀ a : G, p • a = 0) (hK : ∀ a : K, r • a = 0)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ a, B a a = 0) (hAltD : ∀ a, D a a = 0)
    (u v w x y : G × K) (T : Set (G × K)) (negT : ∀ z ∈ T, -z ∈ T)
    (hVval : B u.1 v.1 ≠ 0)
    (hWval : B u.1 w.1 = B u.1 v.1) (hXval : B u.1 x.1 = -(B u.1 v.1))
    (hYval : B u.1 y.1 ≠ 0 ∧ B u.1 y.1 ≠ B u.1 v.1 ∧ B u.1 y.1 ≠ -(B u.1 v.1))
    (hFitW : B w.1 v.1 = 0 ∨ D w.2 v.2 ≠ 0) (hFitX : B x.1 v.1 = 0 ∨ D x.2 v.2 ≠ 0)
    (hRead : D w.2 v.2 = D x.2 v.2 → D w.2 v.2 = 0)
    (hV : D u.2 v.2 = 0) (hW : D u.2 w.2 = 0) (hX : D u.2 x.2 = 0) (hY : D u.2 y.2 = 0)
    (hTail : ∀ z ∈ T, B z.1 u.1 = 0 ∧ D u.2 z.2 = 0)
    (core : ProjectedTailCover B D T) :
    HasCover (directionStep (productPairing B D) (adjoinSignedFamily {z | z ∈ [u,v,w,x,y]} T))
      (active (productPairing B D) (adjoinSignedFamily {z | z ∈ [u,v,w,x,y]} T)) := by
  let : Fact p.Prime := ⟨hp⟩
  have pLarge : 2 < p := by
    have hp2 := hp.two_le
    omega
  have twoNonzero : (2 : ZMod p) ≠ 0 := by
    intro he
    exact Nat.not_dvd_of_pos_of_lt (by decide) pLarge ((ZMod.natCast_eq_zero_iff 2 p).mp he)
  have opposite : B u.1 v.1 ≠ -(B u.1 v.1) := by
    intro he
    apply (mul_ne_zero twoNonzero hVval).elim
    linear_combination he
  let W : Set (G × K) := {w,x,y}
  have members (z : G × K) (hz : z ∈ W) : z = w ∨ z = x ∨ z = y := hz
  have hSet : adjoinSignedFamily W (adjoinSigned u (adjoinSigned v T)) =
      adjoinSignedFamily {z | z ∈ [u,v,w,x,y]} T := by
    ext z
    simp only [W, mem_adjoinSignedFamily, adjoinSigned, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff, List.mem_cons, List.not_mem_nil, false_or,
      neg_eq_iff_eq_neg, or_comm, or_assoc, or_left_comm]
  have uniqueUp (z : G × K) (hz : z ∈ W) (he : B u.1 z.1 = B u.1 v.1) : z = w := by
    rcases members z hz with hw | hx | hy
    · exact hw
    · subst z
      exact (opposite (he.symm.trans hXval)).elim
    · subst z
      exact (hYval.2.1 he).elim
  have uniqueDown (z : G × K) (hz : z ∈ W) (he : B u.1 z.1 = -(B u.1 v.1)) : z = x := by
    rcases members z hz with hw | hx | hy
    · subst z
      exact (opposite (hWval.symm.trans he)).elim
    · exact hx
    · subst z
      exact (hYval.2.2 he).elim
  rw [← hSet]
  apply cover_product_with_two_sided_neighbors_preserving hp hpo hG hK B D hAltB hAltD
    u v T negT hVval (fun z hz => (hTail z hz).1) hV (fun z hz => (hTail z hz).2) W
  · intro z hz
    rcases members z hz with hw | hx | hy
    · rw [hw, hWval]; exact hVval
    · rw [hx, hXval]; exact neg_ne_zero.mpr hVval
    · rw [hy]; exact hYval.1
  · intro z hz he
    rcases he with up | down
    · rw [uniqueUp z hz up]; exact hFitW
    · rw [uniqueDown z hz down]; exact hFitX
  · intro a ha b hb up down
    rw [uniqueUp a ha up, uniqueDown b hb down]
    exact hRead
  · intro a ha b hb he
    rcases members a ha with ha' | ha' | ha' <;> rcases members b hb with hb' | hb' | hb' <;>
      subst a <;> subst b
    · rfl
    · exact (opposite (hWval.symm.trans (he.trans hXval))).elim
    · exact (hYval.2.1 (he.symm.trans hWval)).elim
    · exact (opposite (hWval.symm.trans (he.symm.trans hXval))).elim
    · rfl
    · exact (hYval.2.2 (he.symm.trans hXval)).elim
    · exact (hYval.2.1 (he.trans hWval)).elim
    · exact (hYval.2.2 (he.trans hXval)).elim
    · rfl
  · intro z hz
    rcases members z hz with hw | hx | hy
    · rwa [hw]
    · rwa [hx]
    · rwa [hy]
  · intro L K' _ _ hAnn D' hD f hNeg hFirst hSecond
    exact core L K' (fun z => Subtype.ext (hG z.1)) hAnn (pullPairing B L.subtype) D'
      (fun z => hAltB z.1) hD f hNeg hFirst hSecond

open OMA.S_mo_482432

set_option maxHeartbeats 1800000 in
/-- The original bound for three neighbors of a common magnitude and one
of a distinct magnitude. Each listed vector may be a signed representative
of a direction in the problem. The second-prime readings may coincide at zero. -/
theorem mo_482432_three_repeated_neighbors_signed {p r l n : ℕ}
    (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r) (hpo : p % 2 = 1) (hro : r % 2 = 1)
    (P Q : Finset (Vec (p*r) n)) (u v w x y : Vec (p*r) n) (q : Fin l → Vec (p*r) n)
    (hl : l ≤ 4)
    (hQ : signedDirectionsOfFinset Q = adjoinSignedFamily {z | z ∈ [u,v,w,x,y]} (indexedSignedDirections q))
    (hVval : (ZMod.chineseRemainder cop (pairing u v)).1 ≠ 0)
    (hWval : (ZMod.chineseRemainder cop (pairing u w)).1 = (ZMod.chineseRemainder cop (pairing u v)).1)
    (hXval : (ZMod.chineseRemainder cop (pairing u x)).1 = -(ZMod.chineseRemainder cop (pairing u v)).1)
    (hYval : (ZMod.chineseRemainder cop (pairing u y)).1 ≠ 0 ∧
      (ZMod.chineseRemainder cop (pairing u y)).1 ≠ (ZMod.chineseRemainder cop (pairing u v)).1 ∧
      (ZMod.chineseRemainder cop (pairing u y)).1 ≠ -(ZMod.chineseRemainder cop (pairing u v)).1)
    (hFitW : (ZMod.chineseRemainder cop (pairing w v)).1 = 0 ∨
      (ZMod.chineseRemainder cop (pairing w v)).2 ≠ 0)
    (hFitX : (ZMod.chineseRemainder cop (pairing x v)).1 = 0 ∨
      (ZMod.chineseRemainder cop (pairing x v)).2 ≠ 0)
    (hRead : (ZMod.chineseRemainder cop (pairing w v)).2 = (ZMod.chineseRemainder cop (pairing x v)).2 →
      (ZMod.chineseRemainder cop (pairing w v)).2 = 0)
    (hOrth : ∀ z ∈ Q, (ZMod.chineseRemainder cop (pairing u z)).2 = 0)
    (hTail : ∀ i, (ZMod.chineseRemainder cop (pairing (q i) u)).1 = 0)
    (detect : ∀ z ∈ P, ∃ t ∈ Q, pairing z t ≠ 0) :
    P.card ≤ (values P Q).ncard := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero r := ⟨hr.ne_zero⟩
  let F := vectorsCRT cop n
  let B : Pairing (Vec p n) (ZMod p) := matrixPairing
  let D : Pairing (Vec r n) (ZMod r) := matrixPairing
  let L := [u,v,w,x,y]
  let T := indexedSignedDirections q
  let W : Set (Vec (p*r) n) := {z | z ∈ L}
  have hImageW : F '' W = {z | z ∈ [F u,F v,F w,F x,F y]} := by
    ext z
    change (∃ a ∈ L, F a = z) ↔ _
    exact List.mem_map.symm
  have hImageT : F '' T = indexedSignedDirections (F ∘ q) :=
    image_indexed_signed_of_neg q F (fun i => map_neg F (q i))
  have inQ (z : Vec (p*r) n) (hz : z ∈ L) : z ∈ signedDirectionsOfFinset Q := by
    rw [hQ]
    exact Or.inr (Or.inl hz)
  have qQ (i : Fin l) : q i ∈ signedDirectionsOfFinset Q := by
    rw [hQ]
    exact Or.inl ⟨i, Or.inl rfl⟩
  have first (a b : Vec (p*r) n) :
      B (F a).1 (F b).1 = (ZMod.chineseRemainder cop (pairing a b)).1 :=
    (congrArg Prod.fst (vectorsCRT_pairing cop a b)).symm
  have second (a b : Vec (p*r) n) :
      D (F a).2 (F b).2 = (ZMod.chineseRemainder cop (pairing a b)).2 :=
    (congrArg Prod.snd (vectorsCRT_pairing cop a b)).symm
  have secondOrth (z : Vec (p*r) n) (hz : z ∈ signedDirectionsOfFinset Q) :
      D (F u).2 (F z).2 = 0 := by
    rcases hz with ⟨b,hb,he | he⟩ <;> subst z
    · exact (second u b).trans (hOrth b hb)
    · have hb0 := (second u b).trans (hOrth b hb)
      simpa only [map_neg, Prod.snd_neg, neg_eq_zero] using hb0
  apply matrix_values_bound_of_crt_image_cover hp hr cop P Q ?_ detect
  change HasCover (directionStep (productPairing B D) (F '' signedDirectionsOfFinset Q))
    (active (productPairing B D) (F '' signedDirectionsOfFinset Q))
  rw [hQ,image_signed_family_of_neg F W T (fun z _ => map_neg F z),hImageW,hImageT]
  apply cover_product_three_repeated_neighbors hp hpo
    (fun a => funext (fun i => ZModModule.char_nsmul_eq_zero p (a i)))
    (fun a => funext (fun i => ZModModule.char_nsmul_eq_zero r (a i)))
    B D matrixPairing_alt matrixPairing_alt (F u) (F v) (F w) (F x) (F y)
    (indexedSignedDirections (F ∘ q)) ?_
    (by rwa [first]) (by simpa only [first] using hWval) (by simpa only [first] using hXval)
    (by simpa only [first] using hYval)
    (by simpa only [first,second] using hFitW) (by simpa only [first,second] using hFitX)
    (by simpa only [second] using hRead)
    (secondOrth v (inQ v (by simp [L])))
    (secondOrth w (inQ w (by simp [L])))
    (secondOrth x (inQ x (by simp [L])))
    (secondOrth y (inQ y (by simp [L])))
    ?_ (ProjectedTailCover.small_indexed hp hr cop hpo hro B D (F ∘ q) hl)
  · rintro _ ⟨i,rfl | rfl⟩
    · exact ⟨i,Or.inr rfl⟩
    · exact ⟨i,Or.inl (neg_neg _)⟩
  · rintro _ ⟨i,rfl | rfl⟩
    · exact ⟨(first (q i) u).trans (hTail i),secondOrth _ (qQ i)⟩
    · have hFirst := (first (q i) u).trans (hTail i)
      have hSecond := secondOrth _ (qQ i)
      refine ⟨?_,?_⟩
      · simpa only [Function.comp_apply,Prod.fst_neg,map_neg,AddMonoidHom.neg_apply,neg_eq_zero] using hFirst
      · simpa only [Function.comp_apply,Prod.snd_neg,map_neg,neg_eq_zero] using hSecond

set_option maxHeartbeats 1800000 in
/-- The original bound for a center, three neighbors of a common magnitude
and one of a distinct magnitude, with up to four additional directions
orthogonal to the center in both primes. The second-prime readings
of the two signed extra copies may coincide at zero. -/
theorem mo_482432_two_prime_three_repeated_neighbors {p r l n : ℕ}
    (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r) (hpo : p % 2 = 1) (hro : r % 2 = 1)
    (P Q : Finset (Vec (p*r) n)) (u v w x y : Vec (p*r) n) (q : Fin l → Vec (p*r) n)
    (hl : l ≤ 4) (hQ : Q = [u,v,w,x,y].toFinset ∪ Finset.univ.image q)
    (hVval : (ZMod.chineseRemainder cop (pairing u v)).1 ≠ 0)
    (hWval : (ZMod.chineseRemainder cop (pairing u w)).1 = (ZMod.chineseRemainder cop (pairing u v)).1)
    (hXval : (ZMod.chineseRemainder cop (pairing u x)).1 = -(ZMod.chineseRemainder cop (pairing u v)).1)
    (hYval : (ZMod.chineseRemainder cop (pairing u y)).1 ≠ 0 ∧
      (ZMod.chineseRemainder cop (pairing u y)).1 ≠ (ZMod.chineseRemainder cop (pairing u v)).1 ∧
      (ZMod.chineseRemainder cop (pairing u y)).1 ≠ -(ZMod.chineseRemainder cop (pairing u v)).1)
    (hFitW : (ZMod.chineseRemainder cop (pairing w v)).1 = 0 ∨
      (ZMod.chineseRemainder cop (pairing w v)).2 ≠ 0)
    (hFitX : (ZMod.chineseRemainder cop (pairing x v)).1 = 0 ∨
      (ZMod.chineseRemainder cop (pairing x v)).2 ≠ 0)
    (hRead : (ZMod.chineseRemainder cop (pairing w v)).2 = (ZMod.chineseRemainder cop (pairing x v)).2 →
      (ZMod.chineseRemainder cop (pairing w v)).2 = 0)
    (hOrth : ∀ z ∈ Q, (ZMod.chineseRemainder cop (pairing u z)).2 = 0)
    (hTail : ∀ i, (ZMod.chineseRemainder cop (pairing (q i) u)).1 = 0)
    (detect : ∀ z ∈ P, ∃ t ∈ Q, pairing z t ≠ 0) :
    P.card ≤ (values P Q).ncard := by
  classical
  apply mo_482432_three_repeated_neighbors_signed hp hr cop hpo hro P Q u v w x y q hl ?_
    hVval hWval hXval hYval hFitW hFitX hRead hOrth hTail detect
  let L := [u,v,w,x,y]
  let W : Set (Vec (p*r) n) := {z | z ∈ L}
  have signedFam : signedDirectionsOfFinset L.toFinset = W ∪ Neg.neg '' W := by
    ext z
    constructor
    · rintro ⟨a,ha,h | h⟩
      · exact Or.inl (h.symm ▸ List.mem_toFinset.mp ha)
      · exact Or.inr ⟨a,List.mem_toFinset.mp ha,h.symm⟩
    · rintro (hz | ⟨a,ha,he⟩)
      · exact ⟨z,List.mem_toFinset.mpr hz,Or.inl rfl⟩
      · exact ⟨a,List.mem_toFinset.mpr ha,Or.inr he.symm⟩
  rw [hQ, signedDirectionsOfFinset_union, signed_image_indexed]
  change signedDirectionsOfFinset L.toFinset ∪ indexedSignedDirections q =
    indexedSignedDirections q ∪ (W ∪ Neg.neg '' W)
  rw [signedFam, Set.union_comm (W ∪ Neg.neg '' W)]

#print axioms mo_482432_three_repeated_neighbors_signed
#print axioms cover_product_three_repeated_neighbors
#print axioms mo_482432_two_prime_three_repeated_neighbors

end NonorthogonalSums
