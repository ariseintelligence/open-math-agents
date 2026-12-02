import AdaptiveNeighborCores

namespace NonorthogonalSums

private theorem small_cast_nonzero {p k : ℕ} [NeZero p] (hk : 0 < k) (hp : k < p) :
    (k : ZMod p) ≠ 0 := fun h =>
  Nat.not_dvd_of_pos_of_lt hk hp ((ZMod.natCast_eq_zero_iff k p).mp h)

private theorem doubled_overlap_one_way {p : ℕ} [NeZero p]
    (hp : p.Prime) (hLarge : 5 < p) (a b : ZMod p) (ha : a ≠ 0)
    (h : b = -(a+a) ∨ b = a+a) :
    a ≠ -(b+b) ∧ a ≠ b+b := by
  let : Fact p.Prime := ⟨hp⟩
  have hThree : (3 : ZMod p) ≠ 0 := small_cast_nonzero (p := p) (k := 3) (by decide) (lt_trans (by decide) hLarge)
  have hFive : (5 : ZMod p) ≠ 0 := small_cast_nonzero (p := p) (k := 5) (by decide) hLarge
  rcases h with he | he <;> constructor <;> intro hh <;> rw [he] at hh
  · apply (mul_ne_zero hThree ha).elim
    linear_combination -hh
  · apply (mul_ne_zero hFive ha).elim
    linear_combination hh
  · apply (mul_ne_zero hFive ha).elim
    linear_combination hh
  · apply (mul_ne_zero hThree ha).elim
    linear_combination -hh

universe u v
variable {G : Type u} {K : Type v} [AddCommGroup G] [AddCommGroup K] [Finite G] [Finite K]

set_option maxHeartbeats 1500000 in
private theorem cover_two_repeated_values_separate {p r : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hpo : p % 2 = 1) (hro : r % 2 = 1) (pLarge : 5 < p)
    (hG : ∀ a : G, p • a = 0) (hK : ∀ a : K, r • a = 0)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ a, B a a = 0) (hAltD : ∀ a, D a a = 0)
    (u v w x y : G × K) (T : Set (G × K)) (negT : ∀ z ∈ T, -z ∈ T)
    (hA : B u.1 v.1 ≠ 0) (hB : B u.1 x.1 ≠ 0)
    (hAeq : B u.1 w.1 = B u.1 v.1) (hBeq : B u.1 y.1 = B u.1 x.1)
    (hSkew : B w.1 v.1 ≠ 0)
    (hSep : B u.1 x.1 ≠ B u.1 v.1 ∧ B u.1 x.1 ≠ -(B u.1 v.1) ∧
      B u.1 x.1 ≠ B u.1 v.1+B u.1 v.1 ∧ B u.1 x.1 ≠ -(B u.1 v.1+B u.1 v.1))
    (hV : D u.2 v.2 = 0) (hW : D u.2 w.2 = 0) (hX : D u.2 x.2 = 0) (hY : D u.2 y.2 = 0)
    (hTail : ∀ z ∈ T, B z.1 u.1 = 0 ∧ D u.2 z.2 = 0)
    (core : ProjectedTailCover B D T) :
    HasCover (directionStep (productPairing B D) (adjoinSignedFamily {z | z ∈ [u,v,w,x,y]} T))
      (active (productPairing B D) (adjoinSignedFamily {z | z ∈ [u,v,w,x,y]} T)) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : Fact p.Prime := ⟨hp⟩
  have hNegValue : B u.1 (-y).1 = -(B u.1 x.1) := by rw [Prod.fst_neg,map_neg,hBeq]
  have hNegOuter {a b : ZMod p} (h : a ≠ -b) : -a ≠ b :=
    fun he => h (by simpa only [neg_neg] using congrArg Neg.neg he)
  have hOpp : B u.1 x.1 ≠ -(B u.1 x.1) := by
    intro he
    have hTwo : (2 : ZMod p) ≠ 0 := small_cast_nonzero (p := p) (k := 2) (by decide) (lt_trans (by decide) pLarge)
    apply (mul_ne_zero hTwo hB).elim
    linear_combination he
  let s : NeighborRemoval (G × K) := .shifted .first u v w [x,-y]
  have hValid : s.valid (fun a b => B a.1 b.1) (fun a b => D a.2 b.2) T := by
    change NeighborRemoval.shiftedConditions
      (fun a b : G × K => B a.1 b.1) (fun a b : G × K => D a.2 b.2) T u v w {z | z ∈ [x,-y]}
    refine ⟨⟨hA,(fun he => hA (hAeq.symm.trans he)),hV,hW,hTail⟩,hAeq,hSkew,?_,?_,?_⟩
    · intro q hq
      have he : q = x ∨ q = -y := by simpa using hq
      rcases he with rfl | rfl
      · exact ⟨hB,hSep.2.1,hSep.1,hSep.2.2.2,hSep.2.2.1⟩
      · change B u.1 (-y).1 ≠ 0 ∧ B u.1 (-y).1 ≠ -(B u.1 v.1) ∧
          B u.1 (-y).1 ≠ B u.1 v.1 ∧ B u.1 (-y).1 ≠ -(B u.1 v.1+B u.1 v.1) ∧
          B u.1 (-y).1 ≠ B u.1 v.1+B u.1 v.1
        rw [hNegValue]
        exact ⟨neg_ne_zero.mpr hB,fun h => hSep.1 (neg_injective h),
          hNegOuter hSep.2.1,fun h => hSep.2.2.1 (neg_injective h),hNegOuter hSep.2.2.2⟩
    · intro a ha b hb he
      have h₁ : a = x ∨ a = -y := by simpa using ha
      have h₂ : b = x ∨ b = -y := by simpa using hb
      rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
      · rfl
      · exact (hOpp (he.trans hNegValue)).elim
      · exact (hOpp (he.symm.trans hNegValue)).elim
      · rfl
    · intro q hq
      have he : q = x ∨ q = -y := by simpa using hq
      rcases he with rfl | rfl
      · exact hX
      · change D u.2 (-y).2 = 0
        rw [Prod.snd_neg,map_neg,hY,neg_zero]
  have hSame : s.add T = adjoinSignedFamily {z | z ∈ [u,v,w,x,y]} T := by
    ext z
    rw [NeighborRemoval.mem_add_iff]
    change (z ∈ T ∨ ∃ a ∈ [x,-y,w,u,v], z = a ∨ z = -a) ↔
      z ∈ T ∨ z ∈ [u,v,w,x,y] ∨ z ∈ Neg.neg '' {a | a ∈ [u,v,w,x,y]}
    simp only [List.mem_cons,List.not_mem_nil,or_false,Set.mem_image,Set.mem_ofPred_eq]
    aesop
  rw [← hSame]
  exact s.cover_product hp hr hpo hro hG hK B D hAltB hAltD T negT hValid core

set_option maxHeartbeats 1100000 in
/-- At a first prime greater than five, two distinct magnitudes can each
occur twice among the neighbors of a pure direction. If the two pairs
are internally nonorthogonal, choose the magnitude whose double is
outside the other pair. All remaining pairings survive the removal. -/
theorem cover_product_two_skew_neighbor_pairs {p r : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hpo : p % 2 = 1) (hro : r % 2 = 1) (pLarge : 5 < p)
    (hG : ∀ a : G, p • a = 0) (hK : ∀ a : K, r • a = 0)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ a, B a a = 0) (hAltD : ∀ a, D a a = 0)
    (u v w x y : G × K) (T : Set (G × K)) (negT : ∀ z ∈ T, -z ∈ T)
    (hA : B u.1 v.1 ≠ 0) (hB : B u.1 x.1 ≠ 0)
    (hAeq : B u.1 w.1 = B u.1 v.1) (hBeq : B u.1 y.1 = B u.1 x.1)
    (hSkew₁ : B w.1 v.1 ≠ 0) (hSkew₂ : B y.1 x.1 ≠ 0)
    (hSep : B u.1 x.1 ≠ B u.1 v.1 ∧ B u.1 x.1 ≠ -(B u.1 v.1))
    (hV : D u.2 v.2 = 0) (hW : D u.2 w.2 = 0) (hX : D u.2 x.2 = 0) (hY : D u.2 y.2 = 0)
    (hTail : ∀ z ∈ T, B z.1 u.1 = 0 ∧ D u.2 z.2 = 0)
    (core : ProjectedTailCover B D T) :
    HasCover (directionStep (productPairing B D) (adjoinSignedFamily {z | z ∈ [u,v,w,x,y]} T))
      (active (productPairing B D) (adjoinSignedFamily {z | z ∈ [u,v,w,x,y]} T)) := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  let a := B u.1 v.1
  let b := B u.1 x.1
  by_cases hDouble : b = -(a+a) ∨ b = a+a
  · obtain ⟨hn,hp'⟩ := doubled_overlap_one_way hp pLarge a b hA hDouble
    have hn' : a ≠ -b := fun he => hSep.2 (by simpa only [neg_neg] using (congrArg Neg.neg he).symm)
    have hc := cover_two_repeated_values_separate hp hr hpo hro pLarge hG hK B D hAltB hAltD
      u x y v w T negT hB hA hBeq hAeq hSkew₂ ⟨hSep.1.symm,hn',hp',hn⟩ hX hY hV hW hTail core
    have hs : {z : G × K | z ∈ [u,x,y,v,w]} = {z | z ∈ [u,v,w,x,y]} := by
      ext z
      simp only [Set.mem_ofPred_eq,List.mem_cons,List.not_mem_nil,or_false]
      tauto
    rwa [hs] at hc
  · exact cover_two_repeated_values_separate hp hr hpo hro pLarge hG hK B D hAltB hAltD
      u v w x y T negT hA hB hAeq hBeq hSkew₁
      ⟨hSep.1,hSep.2,fun h => hDouble (Or.inr h),fun h => hDouble (Or.inl h)⟩ hV hW hX hY hTail core

set_option maxHeartbeats 1600000 in
private theorem cover_two_repeated_values_compatible {p r : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hpo : p % 2 = 1) (hro : r % 2 = 1)
    (hG : ∀ a : G, p • a = 0) (hK : ∀ a : K, r • a = 0)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ a, B a a = 0) (hAltD : ∀ a, D a a = 0)
    (u v w x y : G × K) (T : Set (G × K)) (negT : ∀ z ∈ T, -z ∈ T)
    (hA : B u.1 v.1 ≠ 0) (hB : B u.1 x.1 ≠ 0)
    (hAeq : B u.1 w.1 = B u.1 v.1) (hBeq : B u.1 y.1 = B u.1 x.1)
    (hCompared : B w.1 v.1 = 0 ∨ D w.2 v.2 ≠ 0)
    (hSep : B u.1 x.1 ≠ B u.1 v.1 ∧ B u.1 x.1 ≠ -(B u.1 v.1))
    (hV : D u.2 v.2 = 0) (hW : D u.2 w.2 = 0) (hX : D u.2 x.2 = 0) (hY : D u.2 y.2 = 0)
    (hTail : ∀ z ∈ T, B z.1 u.1 = 0 ∧ D u.2 z.2 = 0)
    (core : ProjectedTailCover B D T) :
    HasCover (directionStep (productPairing B D) (adjoinSignedFamily {z | z ∈ [u,v,w,x,y]} T))
      (active (productPairing B D) (adjoinSignedFamily {z | z ∈ [u,v,w,x,y]} T)) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : Fact p.Prime := ⟨hp⟩
  have hLarge : 2 < p := by have h := hp.two_le; omega
  have notOpposite (c : ZMod p) (hc : c ≠ 0) : c ≠ -c := by
    intro he
    have hTwo : (2 : ZMod p) ≠ 0 := small_cast_nonzero (p := p) (k := 2) (by decide) hLarge
    apply (mul_ne_zero hTwo hc).elim
    linear_combination he
  have hNegValue : B u.1 (-y).1 = -(B u.1 x.1) := by rw [Prod.fst_neg,map_neg,hBeq]
  have hAgainst : -(B u.1 x.1) ≠ B u.1 v.1 :=
    fun he => hSep.2 (by simpa only [neg_neg] using congrArg Neg.neg he)
  have distinctA : B u.1 w.1 ≠ B u.1 x.1 := hAeq.symm ▸ hSep.1.symm
  have distinctB : B u.1 w.1 ≠ B u.1 (-y).1 := by rw [hAeq,hNegValue]; exact hAgainst.symm
  have distinctC : B u.1 x.1 ≠ B u.1 (-y).1 := by rw [hNegValue]; exact notOpposite _ hB
  let S : NeighborRemoval (G × K) := .aligned .first u v [w,x,-y]
  have hValid : S.valid (fun a b => B a.1 b.1) (fun a b => D a.2 b.2) T := by
    change NeighborRemoval.alignedConditions
      (fun a b : G × K => B a.1 b.1) (fun a b : G × K => D a.2 b.2) T u v {z | z ∈ [w,x,-y]}
    refine ⟨hA,hV,hTail,?_,?_,?_,?_⟩
    · intro z hz
      have he : z = w ∨ z = x ∨ z = -y := by simpa using hz
      rcases he with rfl | rfl | rfl
      · exact ⟨fun he => hA (hAeq.symm.trans he),
          fun he => notOpposite _ hA (hAeq.symm.trans he)⟩
      · exact ⟨hB,hSep.2⟩
      · exact ⟨fun hz => hB (neg_eq_zero.mp (hNegValue.symm.trans hz)),fun he => hSep.1 (neg_injective (hNegValue.symm.trans he))⟩
    · intro z hz he
      have hz' : z = w ∨ z = x ∨ z = -y := by simpa using hz
      rcases hz' with rfl | rfl | rfl
      · exact hCompared
      · exact (hSep.1 he).elim
      · exact (hAgainst (hNegValue.symm.trans he)).elim
    · intro z hz t ht he
      have hz' : z = w ∨ z = x ∨ z = -y := by simpa using hz
      have ht' : t = w ∨ t = x ∨ t = -y := by simpa using ht
      rcases hz' with rfl | rfl | rfl <;> rcases ht' with rfl | rfl | rfl
      · rfl
      · exact (distinctA he).elim
      · exact (distinctB he).elim
      · exact (distinctA he.symm).elim
      · rfl
      · exact (distinctC he).elim
      · exact (distinctB he.symm).elim
      · exact (distinctC he.symm).elim
      · rfl
    · intro z hz
      have he : z = w ∨ z = x ∨ z = -y := by simpa using hz
      rcases he with rfl | rfl | rfl
      · exact hW
      · exact hX
      · change D u.2 (-y).2 = 0
        rw [Prod.snd_neg,map_neg,hY,neg_zero]
  have hSame : S.add T = adjoinSignedFamily {z | z ∈ [u,v,w,x,y]} T := by
    ext z
    rw [NeighborRemoval.mem_add_iff]
    change (z ∈ T ∨ ∃ a ∈ [w,x,-y,u,v], z = a ∨ z = -a) ↔
      z ∈ T ∨ z ∈ [u,v,w,x,y] ∨ z ∈ Neg.neg '' {a | a ∈ [u,v,w,x,y]}
    simp only [List.mem_cons,List.not_mem_nil,or_false,Set.mem_image,Set.mem_ofPred_eq]
    aesop
  rw [← hSame]
  exact S.cover_product hp hr hpo hro hG hK B D hAltB hAltD T negT hValid core

set_option maxHeartbeats 2200000 in
/-- Two repeated magnitudes are permitted if one pair is compatible in its
shared row, or if the first prime is greater than five. -/
theorem cover_product_two_repeated_neighbor_pairs {p r : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hpo : p % 2 = 1) (hro : r % 2 = 1)
    (hG : ∀ a : G, p • a = 0) (hK : ∀ a : K, r • a = 0)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ a, B a a = 0) (hAltD : ∀ a, D a a = 0)
    (u v w x y : G × K) (T : Set (G × K)) (negT : ∀ z ∈ T, -z ∈ T)
    (hA : B u.1 v.1 ≠ 0) (hB : B u.1 x.1 ≠ 0)
    (hAeq : B u.1 w.1 = B u.1 v.1) (hBeq : B u.1 y.1 = B u.1 x.1)
    (hAllowed : (B w.1 v.1 = 0 ∨ D w.2 v.2 ≠ 0) ∨
      (B y.1 x.1 = 0 ∨ D y.2 x.2 ≠ 0) ∨ 5 < p)
    (hSep : B u.1 x.1 ≠ B u.1 v.1 ∧ B u.1 x.1 ≠ -(B u.1 v.1))
    (hV : D u.2 v.2 = 0) (hW : D u.2 w.2 = 0) (hX : D u.2 x.2 = 0) (hY : D u.2 y.2 = 0)
    (hTail : ∀ z ∈ T, B z.1 u.1 = 0 ∧ D u.2 z.2 = 0)
    (core : ProjectedTailCover B D T) :
    HasCover (directionStep (productPairing B D) (adjoinSignedFamily {z | z ∈ [u,v,w,x,y]} T))
      (active (productPairing B D) (adjoinSignedFamily {z | z ∈ [u,v,w,x,y]} T)) := by
  classical
  by_cases hLeft : B w.1 v.1 = 0 ∨ D w.2 v.2 ≠ 0
  · exact cover_two_repeated_values_compatible hp hr hpo hro hG hK B D hAltB hAltD
      u v w x y T negT hA hB hAeq hBeq hLeft hSep hV hW hX hY hTail core
  · by_cases hRight : B y.1 x.1 = 0 ∨ D y.2 x.2 ≠ 0
    · have hNotNeg : B u.1 v.1 ≠ -(B u.1 x.1) :=
        fun he => hSep.2 (by simpa only [neg_neg] using (congrArg Neg.neg he).symm)
      have hCover := cover_two_repeated_values_compatible hp hr hpo hro hG hK B D hAltB hAltD
        u x y v w T negT hB hA hBeq hAeq hRight ⟨hSep.1.symm,hNotNeg⟩ hX hY hV hW hTail core
      have hs : {z : G × K | z ∈ [u,x,y,v,w]} = {z | z ∈ [u,v,w,x,y]} := by
        ext z
        simp only [Set.mem_ofPred_eq,List.mem_cons,List.not_mem_nil,or_false]
        tauto
      rwa [hs] at hCover
    · exact cover_product_two_skew_neighbor_pairs hp hr hpo hro
        ((hAllowed.resolve_left hLeft).resolve_left hRight) hG hK B D hAltB hAltD u v w x y T negT
        hA hB hAeq hBeq (fun he => hLeft (Or.inl he)) (fun he => hRight (Or.inl he)) hSep
        hV hW hX hY hTail core

open OMA.S_mo_482432

set_option maxHeartbeats 1700000 in
/-- The original inequality with up to nine directions when the distinguished
direction has four neighbors in two pairs with distinct repeated magnitudes.
The two pairs are allowed above five, or under the stated row compatibility. -/
theorem mo_482432_two_prime_two_repeated_neighbor_pairs {p r l n : ℕ}
    (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r) (hpo : p % 2 = 1) (hro : r % 2 = 1)
    (P Q : Finset (Vec (p*r) n)) (u v w x y : Vec (p*r) n) (q : Fin l → Vec (p*r) n)
    (hl : l ≤ 4) (hQ : Q = [u,v,w,x,y].toFinset ∪ Finset.univ.image q)
    (hA : (ZMod.chineseRemainder cop (pairing u v)).1 ≠ 0)
    (hB : (ZMod.chineseRemainder cop (pairing u x)).1 ≠ 0)
    (hAeq : (ZMod.chineseRemainder cop (pairing u w)).1 = (ZMod.chineseRemainder cop (pairing u v)).1)
    (hBeq : (ZMod.chineseRemainder cop (pairing u y)).1 = (ZMod.chineseRemainder cop (pairing u x)).1)
    (hAllowed : ((ZMod.chineseRemainder cop (pairing w v)).1 = 0 ∨
        (ZMod.chineseRemainder cop (pairing w v)).2 ≠ 0) ∨
      ((ZMod.chineseRemainder cop (pairing y x)).1 = 0 ∨
        (ZMod.chineseRemainder cop (pairing y x)).2 ≠ 0) ∨ 5 < p)
    (hSep : (ZMod.chineseRemainder cop (pairing u x)).1 ≠ (ZMod.chineseRemainder cop (pairing u v)).1 ∧
      (ZMod.chineseRemainder cop (pairing u x)).1 ≠ -((ZMod.chineseRemainder cop (pairing u v)).1))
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
  have signedFam : signedDirectionsOfFinset L.toFinset = W ∪ Neg.neg '' W := by
    ext z
    constructor
    · rintro ⟨a,ha,h | h⟩
      · exact Or.inl (h.symm ▸ List.mem_toFinset.mp ha)
      · exact Or.inr ⟨a,List.mem_toFinset.mp ha,h.symm⟩
    · rintro (hz | ⟨a,ha,he⟩)
      · exact ⟨z,List.mem_toFinset.mpr hz,Or.inl rfl⟩
      · exact ⟨a,List.mem_toFinset.mpr ha,Or.inr he.symm⟩
  have hSigned : signedDirectionsOfFinset Q = adjoinSignedFamily W T := by
    rw [hQ,signedDirectionsOfFinset_union,signedFam,signed_image_indexed]
    exact Set.union_comm _ _
  have hImageW : F '' W = {z | z ∈ [F u,F v,F w,F x,F y]} := by
    ext z
    change (∃ a ∈ L, F a = z) ↔ _
    exact List.mem_map.symm
  have hImageT : F '' T = indexedSignedDirections (F ∘ q) :=
    image_indexed_signed_of_neg q F (fun i => map_neg F (q i))
  have inQ (z : Vec (p*r) n) (hz : z ∈ L) : z ∈ Q := by
    rw [hQ]
    exact Finset.mem_union_left _ (List.mem_toFinset.mpr hz)
  have qQ (i : Fin l) : q i ∈ Q := by
    rw [hQ]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have first (a b : Vec (p*r) n) :
      B (F a).1 (F b).1 = (ZMod.chineseRemainder cop (pairing a b)).1 :=
    (congrArg Prod.fst (vectorsCRT_pairing cop a b)).symm
  have second (a b : Vec (p*r) n) :
      D (F a).2 (F b).2 = (ZMod.chineseRemainder cop (pairing a b)).2 :=
    (congrArg Prod.snd (vectorsCRT_pairing cop a b)).symm
  apply matrix_values_bound_of_crt_image_cover hp hr cop P Q ?_ detect
  change HasCover (directionStep (productPairing B D) (F '' signedDirectionsOfFinset Q))
    (active (productPairing B D) (F '' signedDirectionsOfFinset Q))
  rw [hSigned,image_signed_family_of_neg F W T (fun z _ => map_neg F z),hImageW,hImageT]
  apply cover_product_two_repeated_neighbor_pairs hp hr hpo hro
    (fun a => funext (fun i => ZModModule.char_nsmul_eq_zero p (a i)))
    (fun a => funext (fun i => ZModModule.char_nsmul_eq_zero r (a i)))
    B D matrixPairing_alt matrixPairing_alt (F u) (F v) (F w) (F x) (F y)
    (indexedSignedDirections (F ∘ q)) ?_
    (by rwa [first]) (by rwa [first]) (by simpa only [first] using hAeq) (by simpa only [first] using hBeq)
    (by simpa only [first,second] using hAllowed) (by simpa only [first] using hSep)
    ((second u v).trans (hOrth v (inQ v (by simp [L]))))
    ((second u w).trans (hOrth w (inQ w (by simp [L]))))
    ((second u x).trans (hOrth x (inQ x (by simp [L]))))
    ((second u y).trans (hOrth y (inQ y (by simp [L]))))
    ?_ (ProjectedTailCover.small_indexed hp hr cop hpo hro B D (F ∘ q) hl)
  · rintro _ ⟨i,rfl | rfl⟩
    · exact ⟨i,Or.inr rfl⟩
    · exact ⟨i,Or.inl (neg_neg _)⟩
  · rintro _ ⟨i,rfl | rfl⟩
    · exact ⟨(first (q i) u).trans (hTail i),(second u (q i)).trans (hOrth _ (qQ i))⟩
    · have hFirst := (first (q i) u).trans (hTail i)
      have hSecond := (second u (q i)).trans (hOrth _ (qQ i))
      refine ⟨?_,?_⟩
      · simpa only [Function.comp_apply,Prod.fst_neg,map_neg,AddMonoidHom.neg_apply,neg_eq_zero] using hFirst
      · simpa only [Function.comp_apply,Prod.snd_neg,map_neg,neg_eq_zero] using hSecond

theorem mo_482432_two_prime_two_skew_neighbor_pairs {p r l n : ℕ}
    (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r) (hpo : p % 2 = 1) (hro : r % 2 = 1) (pLarge : 5 < p)
    (P Q : Finset (Vec (p*r) n)) (u v w x y : Vec (p*r) n) (q : Fin l → Vec (p*r) n)
    (hl : l ≤ 4) (hQ : Q = [u,v,w,x,y].toFinset ∪ Finset.univ.image q)
    (hA : (ZMod.chineseRemainder cop (pairing u v)).1 ≠ 0)
    (hB : (ZMod.chineseRemainder cop (pairing u x)).1 ≠ 0)
    (hAeq : (ZMod.chineseRemainder cop (pairing u w)).1 = (ZMod.chineseRemainder cop (pairing u v)).1)
    (hBeq : (ZMod.chineseRemainder cop (pairing u y)).1 = (ZMod.chineseRemainder cop (pairing u x)).1)
    (_hSkew₁ : (ZMod.chineseRemainder cop (pairing w v)).1 ≠ 0)
    (_hSkew₂ : (ZMod.chineseRemainder cop (pairing y x)).1 ≠ 0)
    (hSep : (ZMod.chineseRemainder cop (pairing u x)).1 ≠ (ZMod.chineseRemainder cop (pairing u v)).1 ∧
      (ZMod.chineseRemainder cop (pairing u x)).1 ≠ -((ZMod.chineseRemainder cop (pairing u v)).1))
    (hOrth : ∀ z ∈ Q, (ZMod.chineseRemainder cop (pairing u z)).2 = 0)
    (hTail : ∀ i, (ZMod.chineseRemainder cop (pairing (q i) u)).1 = 0)
    (detect : ∀ z ∈ P, ∃ t ∈ Q, pairing z t ≠ 0) :
    P.card ≤ (values P Q).ncard :=
  mo_482432_two_prime_two_repeated_neighbor_pairs hp hr cop hpo hro P Q u v w x y q
    hl hQ hA hB hAeq hBeq (Or.inr (Or.inr pLarge)) hSep hOrth hTail detect

end NonorthogonalSums

#print axioms NonorthogonalSums.cover_product_two_skew_neighbor_pairs
#print axioms NonorthogonalSums.mo_482432_two_prime_two_skew_neighbor_pairs
#print axioms NonorthogonalSums.cover_product_two_repeated_neighbor_pairs
#print axioms NonorthogonalSums.mo_482432_two_prime_two_repeated_neighbor_pairs
