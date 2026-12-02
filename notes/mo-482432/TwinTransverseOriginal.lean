import TwinTransverseReduction
import TransverseFamilyOriginal

namespace NonorthogonalSums

variable {G K : Type*} [AddCommGroup G] [AddCommGroup K]

private theorem swap_adjoined_directions {X : Type*} [AddCommGroup X]
    (u w : X) (T : Set X) :
    adjoinSigned u (adjoinSigned w T) = adjoinSigned w (adjoinSigned u T) := by
  ext x
  change ((x ∈ T ∨ x = w ∨ x = -w) ∨ x = u ∨ x = -u) ↔
    ((x ∈ T ∨ x = u ∨ x = -u) ∨ x = w ∨ x = -w)
  tauto

set_option maxHeartbeats 1400000 in
theorem cover_product_with_shifted_neighbor_odd [Finite G] [Finite K] {p r l : ℕ}
    (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r) (hpo : p % 2 = 1) (hro : r % 2 = 1)
    (hG : ∀ x : G, p • x = 0) (hK : ∀ y : K, r • y = 0)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ x, B x x = 0) (hAltD : ∀ x, D x x = 0)
    (u v w : G × K) (q : Fin l → G × K) (hl : l ≤ 4)
    (hPair : B u.1 v.1 ≠ 0) (hLeaf : ∀ i, B (q i).1 u.1 = 0)
    (hSame : B u.1 w.1 = B u.1 v.1) (hShift : B w.1 v.1 ≠ 0)
    (hV : D u.2 v.2 = 0) (hW : D u.2 w.2 = 0) (hOrth : ∀ i, D u.2 (q i).2 = 0) :
    HasCover (directionStep (productPairing B D)
      (adjoinSigned w (adjoinSigned u (adjoinSigned v (indexedSignedDirections q)))))
      (active (productPairing B D) (adjoinSigned w (adjoinSigned u (adjoinSigned v (indexedSignedDirections q))))) := by
  let T := indexedSignedDirections q
  let Q₀ := adjoinSigned v T
  let Q := adjoinSigned w Q₀
  have vQ : v ∈ Q := Or.inl (Or.inr (Or.inl rfl))
  have wQ : w ∈ Q := Or.inr (Or.inl rfl)
  have qQ (i : Fin l) : q i ∈ Q := Or.inl (Or.inl ⟨i,Or.inl rfl⟩)
  have hSign : ∀ a ∈ T, -a ∈ T := by
    rintro a ⟨i,rfl | rfl⟩
    · exact ⟨i,Or.inr rfl⟩
    · exact ⟨i,Or.inl (neg_neg _)⟩
  have hU : ∀ a ∈ Q, D u.2 a.2 = 0 := by
    rintro a ((⟨i,rfl | rfl⟩ | rfl | rfl) | rfl | rfl)
    · exact hOrth i
    · simpa only [Prod.snd_neg,map_neg,neg_eq_zero] using hOrth i
    · exact hV
    · simpa only [Prod.snd_neg,map_neg,neg_eq_zero] using hV
    · exact hW
    · simpa only [Prod.snd_neg,map_neg,neg_eq_zero] using hW
  rw [← swap_adjoined_directions u w]
  change HasCover (directionStep (productPairing B D) (adjoinSigned u Q))
    (active (productPairing B D) (adjoinSigned u Q))
  apply cover_product_from_pure_models hK B D hAltD u Q hU
  intro K' _ _ _ D' hAltD' f hFst hNeg
  have hImage : f '' Q = adjoinSigned (f w) (adjoinSigned (f v) (f '' T)) := by
    change f '' adjoinSigned w (adjoinSigned v T) = _
    rw [image_adjoinSigned_of_map_neg f w Q₀ (hNeg w wQ),
      image_adjoinSigned_of_map_neg f v T (hNeg v vQ)]
  rw [hImage,swap_adjoined_directions]
  have hfSign : ∀ a ∈ f '' T, -a ∈ f '' T := by
    rintro a ⟨z,hz,rfl⟩
    exact ⟨-z,hSign z hz,hNeg z (Or.inl (Or.inl hz))⟩
  have hLane : ∀ a ∈ f '' T, B a.1 u.1 = 0 := by
    rintro _ ⟨a,ha,rfl⟩
    rw [hFst a (Or.inl (Or.inl ha))]
    obtain ⟨i,rfl | rfl⟩ := ha
    · exact hLeaf i
    · simpa only [Prod.fst_neg,map_neg,AddMonoidHom.neg_apply,neg_eq_zero] using hLeaf i
  apply cover_product_pure_leaf_shifted_neighbor_odd hp hpo hG B D' hAltB hAltD'
    u.1 (f v) (f w) (f '' T) hfSign
    (by rwa [hFst v vQ]) hLane (by rwa [hFst w wQ,hFst v vQ]) (by rwa [hFst w wQ,hFst v vQ])
  intro L g _
  have hRemain : g '' (f '' T) = indexedSignedDirections (g ∘ f ∘ q) := by
    rw [Set.image_image]
    exact image_indexed_signed_of_neg q (g ∘ f) (fun i => by
      change g (f (-q i)) = -g (f (q i))
      rw [hNeg (q i) (qQ i),map_neg])
  rw [hRemain]
  exact cover_product_at_most_four hp hr cop hpo hro (pullPairing B L.subtype) D'
    (fun z => hAltB z.1) hAltD' (g ∘ f ∘ q) hl

set_option maxHeartbeats 1400000 in
/-- A pure direction at the first prime with exactly two possible neighbors
can be removed with both neighbors over two distinct odd primes. -/
theorem cover_product_with_two_neighbors_odd [Finite G] [Finite K] {p r l : ℕ}
    (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r) (hpo : p % 2 = 1) (hro : r % 2 = 1)
    (hG : ∀ x : G, p • x = 0) (hK : ∀ y : K, r • y = 0)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ x, B x x = 0) (hAltD : ∀ x, D x x = 0)
    (u v w : G × K) (q : Fin l → G × K) (hl : l ≤ 4)
    (hPair : B u.1 v.1 ≠ 0) (hLeaf : ∀ i, B (q i).1 u.1 = 0)
    (hOther : B u.1 w.1 ≠ 0)
    (hV : D u.2 v.2 = 0) (hW : D u.2 w.2 = 0) (hOrth : ∀ i, D u.2 (q i).2 = 0) :
    HasCover (directionStep (productPairing B D)
      (adjoinSigned w (adjoinSigned u (adjoinSigned v (indexedSignedDirections q)))))
      (active (productPairing B D) (adjoinSigned w (adjoinSigned u (adjoinSigned v (indexedSignedDirections q))))) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have pAboveTwo : 2 < p := by have h := hp.two_le; omega
  have hAxisOpposite : B u.1 v.1 ≠ -(B u.1 v.1) := by
    intro he
    have hTwo : (2 : ZMod p) ≠ 0 := by
      intro hz
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
        ((ZMod.natCast_eq_zero_iff 2 p).mp hz)
    let : Fact p.Prime := ⟨hp⟩
    apply (mul_ne_zero hTwo hPair).elim
    linear_combination he
  have hEquallyPaired (a : G × K) (hSame : B u.1 a.1 = B u.1 v.1) (hOrthA : D u.2 a.2 = 0) :
      HasCover (directionStep (productPairing B D)
        (adjoinSigned a (adjoinSigned u (adjoinSigned v (indexedSignedDirections q)))))
        (active (productPairing B D)
          (adjoinSigned a (adjoinSigned u (adjoinSigned v (indexedSignedDirections q))))) := by
    by_cases hs : B a.1 v.1 = 0
    · rw [← adjoinSignedFamily_singleton]
      apply cover_product_with_aligned_neighbors hp hr cop hpo hro hG hK B D hAltB hAltD
        u v q hl hPair hLeaf hV hOrth
      · rintro z (rfl : z = a)
        exact ⟨fun he => hPair (hSame.symm.trans he),fun he => hAxisOpposite (hSame.symm.trans he)⟩
      · rintro z (rfl : z = a) _
        exact hs
      · exact Set.injOn_singleton _ a
      · rintro z (rfl : z = a)
        exact hOrthA
    · exact cover_product_with_shifted_neighbor_odd hp hr cop hpo hro hG hK B D hAltB hAltD
        u v a q hl hPair hLeaf hSame hs hV hOrthA hOrth
  by_cases he : B u.1 w.1 = B u.1 v.1
  · exact hEquallyPaired w he hW
  · by_cases hn : B u.1 w.1 = -(B u.1 v.1)
    · have hNeg : B u.1 (-w).1 = B u.1 v.1 := by
        rw [Prod.fst_neg,map_neg,hn,neg_neg]
      have hOrthNeg : D u.2 (-w).2 = 0 := by rw [Prod.snd_neg,map_neg,hW,neg_zero]
      have hSet : adjoinSigned (-w) (adjoinSigned u (adjoinSigned v (indexedSignedDirections q))) =
          adjoinSigned w (adjoinSigned u (adjoinSigned v (indexedSignedDirections q))) := by
        ext x
        change (_ ∨ x = -w ∨ x = - -w) ↔ (_ ∨ x = w ∨ x = -w)
        rw [neg_neg]
        tauto
      simpa only [hSet] using hEquallyPaired (-w) hNeg hOrthNeg
    · exact cover_product_with_optional_second_neighbor hp hr cop hpo hro hG hK B D hAltB hAltD
        u v q hl hPair hLeaf hV hOrth (some w)
        (fun a ha => (Option.some.inj ha) ▸ ⟨hOther,he,hn⟩)
        (fun a ha => (Option.some.inj ha) ▸ hW)

open OMA.S_mo_482432

set_option maxHeartbeats 1800000 in
/-- The original modular inequality for up to seven directions when one
direction is isolated at the second prime and has two first-prime neighbors.
This applies to every pair of distinct odd primes. -/
theorem mo_482432_two_prime_with_two_neighbors_odd {p r l n : ℕ}
    (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r) (hpo : p % 2 = 1) (hro : r % 2 = 1)
    (P Q : Finset (Vec (p*r) n)) (u v w : Vec (p*r) n) (q : Fin l → Vec (p*r) n) (hl : l ≤ 4)
    (hQ : Q = insert w (insert u (insert v (Finset.univ.image q))))
    (hPair : (ZMod.chineseRemainder cop (pairing u v)).1 ≠ 0)
    (hOther : (ZMod.chineseRemainder cop (pairing u w)).1 ≠ 0)
    (hLeaf : ∀ i, (ZMod.chineseRemainder cop (pairing (q i) u)).1 = 0)
    (hSecond : ∀ z ∈ Q, (ZMod.chineseRemainder cop (pairing u z)).2 = 0)
    (detect : ∀ x ∈ P, ∃ z ∈ Q, pairing x z ≠ 0) :
    P.card ≤ (values P Q).ncard := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero r := ⟨hr.ne_zero⟩
  let : NeZero (p*r) := ⟨mul_ne_zero hp.ne_zero hr.ne_zero⟩
  let F := vectorsCRT cop n
  let e := F.symm
  let B : Pairing (Vec p n) (ZMod p) := matrixPairing
  let D : Pairing (Vec r n) (ZMod r) := matrixPairing
  let S := adjoinSigned w (adjoinSigned u (adjoinSigned v (indexedSignedDirections q)))
  have hSigned : signedDirectionsOfFinset Q = S := by
    rw [hQ,signedDirectionsOfFinset_insert,signedDirectionsOfFinset_insert,
      signedDirectionsOfFinset_insert,signed_image_indexed]
  have first (x y : Vec (p*r) n) :
      B (F x).1 (F y).1 = (ZMod.chineseRemainder cop (pairing x y)).1 :=
    (congrArg Prod.fst (vectorsCRT_pairing cop x y)).symm
  have second (x y : Vec (p*r) n) :
      D (F x).2 (F y).2 = (ZMod.chineseRemainder cop (pairing x y)).2 :=
    (congrArg Prod.snd (vectorsCRT_pairing cop x y)).symm
  have vQ : v ∈ Q := by
    rw [hQ]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have wQ : w ∈ Q := by rw [hQ]; exact Finset.mem_insert_self _ _
  have qQ (i : Fin l) : q i ∈ Q := by
    rw [hQ]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
  apply matrix_values_bound_of_cover P Q S (fun x => by rw [← hSigned]; exact Iff.rfl) ?_ detect
  apply cover_via_zero_equiv e (productPairing B D) matrixPairing S
  · intro x y
    have h : ZMod.chineseRemainder cop (matrixPairing (e x) (e y)) = productPairing B D x y := by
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
    have hOuter : e ⁻¹' S =
        adjoinSigned (F w) (adjoinSigned (F u) (adjoinSigned (F v) (indexedSignedDirections (F ∘ q)))) := by
      change e ⁻¹' adjoinSigned w (adjoinSigned u (adjoinSigned v (indexedSignedDirections q))) = _
      rw [preimage_adjoinSigned_equiv,preimage_adjoinSigned_equiv,preimage_adjoinSigned_equiv,hPre]
      rfl
    rw [hOuter]
    exact cover_product_with_two_neighbors_odd hp hr cop hpo hro
      (fun x => funext (fun j => ZModModule.char_nsmul_eq_zero p (x j)))
      (fun x => funext (fun j => ZModModule.char_nsmul_eq_zero r (x j)))
      B D matrixPairing_alt matrixPairing_alt (F u) (F v) (F w) (F ∘ q) hl
      (by rwa [first]) (fun i => (first (q i) u).trans (hLeaf i)) (by rwa [first])
      ((second u v).trans (hSecond v vQ)) ((second u w).trans (hSecond w wQ))
      (fun i => (second u (q i)).trans (hSecond _ (qQ i)))

theorem cover_product_with_shifted_neighbor [Finite G] [Finite K] {p r l : ℕ}
    (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r) (hpo : p % 2 = 1) (hro : r % 2 = 1)
    (_pLarge : 3 < p) (hG : ∀ x : G, p • x = 0) (hK : ∀ y : K, r • y = 0)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ x, B x x = 0) (hAltD : ∀ x, D x x = 0)
    (u v w : G × K) (q : Fin l → G × K) (hl : l ≤ 4)
    (hPair : B u.1 v.1 ≠ 0) (hLeaf : ∀ i, B (q i).1 u.1 = 0)
    (hSame : B u.1 w.1 = B u.1 v.1) (hShift : B w.1 v.1 ≠ 0)
    (hV : D u.2 v.2 = 0) (hW : D u.2 w.2 = 0) (hOrth : ∀ i, D u.2 (q i).2 = 0) :
    HasCover (directionStep (productPairing B D)
      (adjoinSigned w (adjoinSigned u (adjoinSigned v (indexedSignedDirections q)))))
      (active (productPairing B D) (adjoinSigned w (adjoinSigned u (adjoinSigned v (indexedSignedDirections q))))) :=
  cover_product_with_shifted_neighbor_odd hp hr cop hpo hro hG hK B D hAltB hAltD
    u v w q hl hPair hLeaf hSame hShift hV hW hOrth

theorem cover_product_with_two_neighbors [Finite G] [Finite K] {p r l : ℕ}
    (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r) (hpo : p % 2 = 1) (hro : r % 2 = 1)
    (_pLarge : 3 < p) (hG : ∀ x : G, p • x = 0) (hK : ∀ y : K, r • y = 0)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ x, B x x = 0) (hAltD : ∀ x, D x x = 0)
    (u v w : G × K) (q : Fin l → G × K) (hl : l ≤ 4)
    (hPair : B u.1 v.1 ≠ 0) (hLeaf : ∀ i, B (q i).1 u.1 = 0)
    (hOther : B u.1 w.1 ≠ 0)
    (hV : D u.2 v.2 = 0) (hW : D u.2 w.2 = 0) (hOrth : ∀ i, D u.2 (q i).2 = 0) :
    HasCover (directionStep (productPairing B D)
      (adjoinSigned w (adjoinSigned u (adjoinSigned v (indexedSignedDirections q)))))
      (active (productPairing B D) (adjoinSigned w (adjoinSigned u (adjoinSigned v (indexedSignedDirections q))))) :=
  cover_product_with_two_neighbors_odd hp hr cop hpo hro hG hK B D hAltB hAltD
    u v w q hl hPair hLeaf hOther hV hW hOrth

theorem mo_482432_two_prime_with_two_neighbors {p r l n : ℕ}
    (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r) (hpo : p % 2 = 1) (hro : r % 2 = 1)
    (_pLarge : 3 < p)
    (P Q : Finset (Vec (p*r) n)) (u v w : Vec (p*r) n) (q : Fin l → Vec (p*r) n) (hl : l ≤ 4)
    (hQ : Q = insert w (insert u (insert v (Finset.univ.image q))))
    (hPair : (ZMod.chineseRemainder cop (pairing u v)).1 ≠ 0)
    (hOther : (ZMod.chineseRemainder cop (pairing u w)).1 ≠ 0)
    (hLeaf : ∀ i, (ZMod.chineseRemainder cop (pairing (q i) u)).1 = 0)
    (hSecond : ∀ z ∈ Q, (ZMod.chineseRemainder cop (pairing u z)).2 = 0)
    (detect : ∀ x ∈ P, ∃ z ∈ Q, pairing x z ≠ 0) :
    P.card ≤ (values P Q).ncard :=
  mo_482432_two_prime_with_two_neighbors_odd hp hr cop hpo hro P Q u v w q hl hQ hPair hOther hLeaf hSecond detect

end NonorthogonalSums

#print axioms NonorthogonalSums.cover_product_with_shifted_neighbor_odd
#print axioms NonorthogonalSums.cover_product_with_two_neighbors_odd
#print axioms NonorthogonalSums.mo_482432_two_prime_with_two_neighbors_odd
#print axioms NonorthogonalSums.cover_product_with_shifted_neighbor
#print axioms NonorthogonalSums.cover_product_with_two_neighbors
#print axioms NonorthogonalSums.mo_482432_two_prime_with_two_neighbors
