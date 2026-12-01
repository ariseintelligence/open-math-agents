import PureLeafGrid
import SingleEdgeIsotropicFamily
import FiveDirectionLeaf

namespace NonorthogonalSums

universe u v

variable {G : Type u} {K : Type v} [AddCommGroup G] [AddCommGroup K]

set_option maxHeartbeats 2000000 in
/-- Split off the plane determined by a pure leaf and its neighbor.
The remaining directions have zero transverse coordinate, and their
pairings are unchanged on the orthogonal complement. -/
theorem cover_product_pure_leaf_projection [Finite G] [Finite K] {p r : ℕ}
    (hp : p.Prime) (hpOdd : p % 2 = 1) (hG : ∀ x : G,p • x = 0)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ x,B x x = 0) (hAltD : ∀ x,D x x = 0)
    (u : G) (v : G × K) (T : Set (G × K)) (negT : ∀ q ∈ T,-q ∈ T)
    (hPair : B u v.1 ≠ 0) (hLeaf : ∀ q ∈ T,B q.1 u = 0)
    (rest : ∀ (L : AddSubgroup G) (f : (G × K) →+ (L × K)),
      (∀ q ∈ T,∀ z ∈ T, B (f q).1.1 (f z).1.1 = B q.1 z.1) →
      HasCover (directionStep (productPairing (pullPairing B L.subtype) D) (f '' T))
        (active (productPairing (pullPairing B L.subtype) D) (f '' T))) :
    HasCover (directionStep (productPairing B D) (adjoinSigned (u,0) (adjoinSigned v T)))
      (active (productPairing B D) (adjoinSigned (u,0) (adjoinSigned v T))) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have pLarge : 2 < p := by have h := hp.two_le; omega
  have hOrd : addOrderOf (B u v.1) = p := by
    have hd := addOrderOf_dvd_of_nsmul_eq_zero (ZModModule.char_nsmul_eq_zero p (B u v.1))
    exact ((Nat.dvd_prime hp).mp hd).resolve_left
      (fun h => hPair (AddMonoid.addOrderOf_eq_one_iff.mp h))
  obtain ⟨φ,hφ,L,e,e₁,e₂,hCoords⟩ := plane_split_full_order B hAltB u v.1 (hG u) (hG v.1) hOrd
  let E : (Grid p × (L × K)) ≃+ (G × K) :=
    (AddEquiv.prodAssoc : (Grid p × L) × K ≃+ Grid p × (L × K)).symm.trans (e.prodCongr (AddEquiv.refl K))
  let P := productPairing B D
  let P' := pullPairing P E.toAddMonoidHom
  let HB := pullPairing B L.subtype
  let R := productPairing HB D
  let U : Grid p × (L × K) := ((1,0),0)
  let k : L × K := (0,v.2)
  let V : Grid p × (L × K) := ((0,1),k)
  let T' := E ⁻¹' T
  have hE₁ : E U = (u,0) := Prod.ext e₁ rfl
  have hE₂ : E V = v := Prod.ext e₂ rfl
  have hP (x q : Grid p × (L × K)) :
      P' x q = (φ (detPairing p x.1 q.1) + HB x.2.1 q.2.1, D x.2.2 q.2.2) :=
    Prod.ext (hCoords (x.1,x.2.1) (q.1,q.2.1)).symm rfl
  have hQ : E ⁻¹' adjoinSigned (u,0) (adjoinSigned v T) = adjoinSigned U (adjoinSigned V T') := by
    rw [preimage_adjoinSigned_equiv,preimage_adjoinSigned_equiv,← hE₁,← hE₂,
      E.symm_apply_apply,E.symm_apply_apply]
  have hNeg : ∀ q ∈ T',-q ∈ T' := by
    intro q hq
    change E (-q) ∈ T
    rw [map_neg]
    exact negT (E q) hq
  have hLane (q : Grid p × (L × K)) (hq : q ∈ T') : q.1.2 = 0 := by
    have h := congrArg Prod.fst (hP q U)
    change B (E q).1 (E U).1 = φ (detPairing p q.1 U.1) + HB q.2.1 U.2.1 at h
    rw [hE₁,hLeaf (E q) hq] at h
    have hz : φ (-q.1.2) = 0 := by simpa [U] using h.symm
    exact neg_eq_zero.mp (hφ (by simpa only [map_zero] using hz))
  let F : (G × K) →+ (L × K) := (AddMonoidHom.snd (Grid p) (L × K)).comp E.symm.toAddMonoidHom
  have hRest : HasCover (directionStep R (Prod.snd '' T')) (active R (Prod.snd '' T')) := by
    have hImage : Prod.snd '' T' = F '' T := by
      ext x
      constructor
      · rintro ⟨q,hq,rfl⟩
        exact ⟨E q,hq,by change (E.symm (E q)).2 = q.2; rw [E.symm_apply_apply]⟩
      · rintro ⟨q,hq,rfl⟩
        exact ⟨E.symm q,by change E (E.symm q) ∈ T; rwa [E.apply_symm_apply],rfl⟩
    rw [hImage]
    apply rest L F
    intro q hq w hw
    have hq0 : (E.symm q).1.2 = 0 := hLane _ (by change E (E.symm q) ∈ T; rwa [E.apply_symm_apply])
    have hw0 : (E.symm w).1.2 = 0 := hLane _ (by change E (E.symm w) ∈ T; rwa [E.apply_symm_apply])
    have h := congrArg Prod.fst (hP (E.symm q) (E.symm w))
    change B (E (E.symm q)).1 (E (E.symm w)).1 =
      φ (detPairing p (E.symm q).1 (E.symm w).1) + HB (F q).1 (F w).1 at h
    simp only [E.apply_symm_apply,detPairing_apply,hq0,hw0,zero_mul,mul_zero,sub_self,map_zero,zero_add] at h
    exact h.symm
  have hProbe (x : ZMod p) (h : L × K) : P' ((x,0),h) V = (φ x,D h.2 v.2) := by
    rw [hP]
    simp [V,k]
  apply cover_via_addEquiv E P P' (adjoinSigned (u,0) (adjoinSigned v T)) (fun _ _ => rfl)
  rw [hQ]
  apply cover_pure_leaf_grid hpOdd pLarge P' (fun x => Prod.ext (hAltB (E x).1) (hAltD (E x).2))
    R k T' hNeg hLane ?_ ?_ ?_ ?_ hRest
  · intro x h q hq
    rw [hP]
    simp [hLane q hq,R,productPairing_apply]
  · intro x h
    rw [hP]
    simp
  · intro x y h hn hz
    rw [hP] at hz
    have hzero : φ (-y) = 0 := by simpa using congrArg Prod.fst hz
    exact hn (neg_eq_zero.mp (hφ (by simpa only [map_zero] using hzero)))
  · intro h
    by_cases hz : D h.2 v.2 = 0
    · right
      refine ⟨0,fun x => ?_⟩
      change P' ((x,0),h) V = 0 ↔ x = 0
      rw [hProbe]
      constructor
      · intro he
        exact hφ ((congrArg Prod.fst he).trans (map_zero φ).symm)
      · rintro rfl
        rw [map_zero,hz]
        rfl
    · left
      intro x hq
      change P' ((x,0),h) V = 0 at hq
      rw [hProbe] at hq
      exact hz (congrArg Prod.snd hq)

set_option maxHeartbeats 1300000 in
theorem cover_product_with_isolated_leaf [Finite G] [Finite K] {p r l : ℕ}
    (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r) (hpo : p % 2 = 1) (hro : r % 2 = 1)
    (hG : ∀ x : G,p • x = 0) (hK : ∀ y : K,r • y = 0)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ x,B x x = 0) (hAltD : ∀ x,D x x = 0)
    (u v : G × K) (q : Fin l → G × K) (hl : l ≤ 4)
    (hPair : B u.1 v.1 ≠ 0) (hLeaf : ∀ i,B (q i).1 u.1 = 0)
    (hV : D u.2 v.2 = 0) (hOrth : ∀ i,D u.2 (q i).2 = 0) :
    HasCover (directionStep (productPairing B D)
      (adjoinSigned u (adjoinSigned v (indexedSignedDirections q))))
      (active (productPairing B D) (adjoinSigned u (adjoinSigned v (indexedSignedDirections q)))) := by
  let T := indexedSignedDirections q
  let Q := adjoinSigned v T
  have vQ : v ∈ Q := Or.inr (Or.inl rfl)
  have qQ (i : Fin l) : q i ∈ Q := Or.inl ⟨i,Or.inl rfl⟩
  have hSign : ∀ a ∈ T,-a ∈ T := by
    rintro a ⟨i,rfl | rfl⟩
    · exact ⟨i,Or.inr rfl⟩
    · exact ⟨i,Or.inl (neg_neg _)⟩
  have hU : ∀ a ∈ Q,D u.2 a.2 = 0 := by
    rintro a (⟨i,rfl | rfl⟩ | rfl | rfl)
    · exact hOrth i
    · simpa only [Prod.snd_neg,map_neg,neg_eq_zero] using hOrth i
    · exact hV
    · simpa only [Prod.snd_neg,map_neg,neg_eq_zero] using hV
  apply cover_product_from_pure_models hK B D hAltD u Q hU
  intro K' _ _ hK' D' hAltD' f hFst hNeg
  have hImage : f '' Q = adjoinSigned (f v) (f '' T) :=
    image_adjoinSigned_of_map_neg f v T (hNeg v vQ)
  rw [hImage]
  have hNonzero : B u.1 (f v).1 ≠ 0 := by simpa only [hFst v vQ] using hPair
  have hfSign : ∀ a ∈ f '' T,-a ∈ f '' T := by
    rintro a ⟨z,hz,rfl⟩
    exact ⟨-z,hSign z hz,hNeg z (Or.inl hz)⟩
  apply cover_product_pure_leaf_projection hp hpo hG B D' hAltB hAltD' u.1 (f v) (f '' T)
    hfSign hNonzero
  · rintro _ ⟨a,ha,rfl⟩
    rw [hFst a (Or.inl ha)]
    obtain ⟨i,rfl | rfl⟩ := ha
    · exact hLeaf i
    · simpa only [Prod.fst_neg,map_neg,AddMonoidHom.neg_apply,neg_eq_zero] using hLeaf i
  · intro L g _
    have hRemain : g '' (f '' T) = indexedSignedDirections (g ∘ f ∘ q) := by
      rw [Set.image_image]
      exact image_indexed_signed_of_neg q (g ∘ f) (fun i => by
        change g (f (-q i)) = -g (f (q i))
        rw [hNeg (q i) (qQ i),map_neg])
    rw [hRemain]
    exact cover_product_at_most_four hp hr cop hpo hro (pullPairing B L.subtype) D'
      (fun z => hAltB z.1) hAltD' (g ∘ f ∘ q) hl

open OMA.S_mo_482432

private theorem signed_image_indexed {J W : Type*} [Fintype J] [AddCommGroup W]
    [DecidableEq W] (q : J → W) :
    signedDirectionsOfFinset (Finset.univ.image q) = indexedSignedDirections q := by
  ext x
  constructor
  · rintro ⟨a,ha,he⟩
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact ⟨i,he⟩
  · rintro ⟨i,he⟩
    exact ⟨q i,Finset.mem_image_of_mem _ (Finset.mem_univ _),he⟩

set_option maxHeartbeats 1600000 in
/-- A direction isolated in the second prime and with exactly one
first-prime neighbor can be removed with its neighbor. The checked
four-direction result then covers up to six directions in total. -/
theorem mo_482432_two_prime_with_isolated_leaf {p r l n : ℕ}
    (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r) (hpo : p % 2 = 1) (hro : r % 2 = 1)
    (P Q : Finset (Vec (p*r) n)) (u v : Vec (p*r) n) (q : Fin l → Vec (p*r) n) (hl : l ≤ 4)
    (hQ : Q = insert u (insert v (Finset.univ.image q)))
    (hPair : (ZMod.chineseRemainder cop (pairing u v)).1 ≠ 0)
    (hLeaf : ∀ i,(ZMod.chineseRemainder cop (pairing (q i) u)).1 = 0)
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
  let S := adjoinSigned u (adjoinSigned v (indexedSignedDirections q))
  have hSigned : signedDirectionsOfFinset Q = S := by
    rw [hQ,signedDirectionsOfFinset_insert,signedDirectionsOfFinset_insert,signed_image_indexed]
  have first (x y : Vec (p*r) n) :
      B (F x).1 (F y).1 = (ZMod.chineseRemainder cop (pairing x y)).1 :=
    (congrArg Prod.fst (vectorsCRT_pairing cop x y)).symm
  have second (x y : Vec (p*r) n) :
      D (F x).2 (F y).2 = (ZMod.chineseRemainder cop (pairing x y)).2 :=
    (congrArg Prod.snd (vectorsCRT_pairing cop x y)).symm
  have vQ : v ∈ Q := by
    rw [hQ]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have qQ (i : Fin l) : q i ∈ Q := by
    rw [hQ]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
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
    change HasCover (directionStep (productPairing B D)
      (e ⁻¹' adjoinSigned u (adjoinSigned v (indexedSignedDirections q)))) _
    rw [preimage_adjoinSigned_equiv,preimage_adjoinSigned_equiv,hPre]
    apply cover_product_with_isolated_leaf hp hr cop hpo hro
      (fun x => funext (fun j => ZModModule.char_nsmul_eq_zero p (x j)))
      (fun x => funext (fun j => ZModModule.char_nsmul_eq_zero r (x j)))
      B D matrixPairing_alt matrixPairing_alt (F u) (F v) (F ∘ q) hl
    · rw [first]
      exact hPair
    · intro i
      exact (first (q i) u).trans (hLeaf i)
    · exact (second u v).trans (hSecond v vQ)
    · intro i
      exact (second u (q i)).trans (hSecond _ (qQ i))
end NonorthogonalSums

#print axioms NonorthogonalSums.cover_product_pure_leaf_projection
#print axioms NonorthogonalSums.cover_product_with_isolated_leaf
#print axioms NonorthogonalSums.mo_482432_two_prime_with_isolated_leaf
