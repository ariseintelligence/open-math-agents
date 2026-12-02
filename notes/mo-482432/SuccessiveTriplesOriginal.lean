import PairingPreservingNeighbors

namespace NonorthogonalSums

open OMA.S_mo_482432

set_option maxHeartbeats 2200000 in
/-- The original cardinality inequality with up to ten directions when a
shifted triple can be removed and the remainder has a two-neighbor triple. -/
theorem mo_482432_two_prime_with_two_successive_triples {p r l n : ℕ}
    (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r) (hpo : p % 2 = 1) (hro : r % 2 = 1)
    (P Q : Finset (Vec (p*r) n)) (a b c u v w : Vec (p*r) n) (q : Fin l → Vec (p*r) n)
    (hl : l ≤ 4)
    (hQ : Q = insert c (insert a (insert b (insert w (insert u (insert v (Finset.univ.image q)))))))
    (hPair₁ : (ZMod.chineseRemainder cop (pairing a b)).1 ≠ 0)
    (hSame₁ : (ZMod.chineseRemainder cop (pairing a c)).1 = (ZMod.chineseRemainder cop (pairing a b)).1)
    (hShift₁ : (ZMod.chineseRemainder cop (pairing c b)).1 ≠ 0)
    (hLeaf₁ : ∀ z ∈ insert w (insert u (insert v (Finset.univ.image q))),
      (ZMod.chineseRemainder cop (pairing z a)).1 = 0)
    (hOrth₁ : ∀ z ∈ Q, (ZMod.chineseRemainder cop (pairing a z)).2 = 0)
    (hPair₂ : (ZMod.chineseRemainder cop (pairing u v)).1 ≠ 0)
    (hOther₂ : (ZMod.chineseRemainder cop (pairing u w)).1 ≠ 0)
    (hLeaf₂ : ∀ i, (ZMod.chineseRemainder cop (pairing (q i) u)).1 = 0)
    (hOrth₂ : ∀ z ∈ insert w (insert u (insert v (Finset.univ.image q))),
      (ZMod.chineseRemainder cop (pairing u z)).2 = 0)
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
  let Q₂ := insert w (insert u (insert v (Finset.univ.image q)))
  let S₂ := adjoinSigned w (adjoinSigned u (adjoinSigned v (indexedSignedDirections q)))
  let S := adjoinSigned c (adjoinSigned a (adjoinSigned b S₂))
  let T := adjoinSigned (F w) (adjoinSigned (F u) (adjoinSigned (F v) (indexedSignedDirections (F ∘ q))))
  have hBase : Q₂ ⊆ Q := by
    intro z hz
    rw [hQ]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz))
  have bQ : b ∈ Q := by
    rw [hQ]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have cQ : c ∈ Q := by rw [hQ]; exact Finset.mem_insert_self _ _
  have vQ : v ∈ Q₂ := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have wQ : w ∈ Q₂ := Finset.mem_insert_self _ _
  have qQ (i : Fin l) : q i ∈ Q₂ := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
  have hSigned₂ : signedDirectionsOfFinset Q₂ = S₂ := by
    change signedDirectionsOfFinset (insert w (insert u (insert v (Finset.univ.image q)))) = _
    rw [signedDirectionsOfFinset_insert,signedDirectionsOfFinset_insert,
      signedDirectionsOfFinset_insert,signed_image_indexed]
  have hSigned : signedDirectionsOfFinset Q = S := by
    rw [hQ]
    change signedDirectionsOfFinset (insert c (insert a (insert b Q₂))) = _
    rw [signedDirectionsOfFinset_insert,signedDirectionsOfFinset_insert,signedDirectionsOfFinset_insert,hSigned₂]
  have first (x y : Vec (p*r) n) :
      B (F x).1 (F y).1 = (ZMod.chineseRemainder cop (pairing x y)).1 :=
    (congrArg Prod.fst (vectorsCRT_pairing cop x y)).symm
  have second (x y : Vec (p*r) n) :
      D (F x).2 (F y).2 = (ZMod.chineseRemainder cop (pairing x y)).2 :=
    (congrArg Prod.snd (vectorsCRT_pairing cop x y)).symm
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
    have hInner : e ⁻¹' S₂ = T := by
      change e ⁻¹' adjoinSigned w (adjoinSigned u (adjoinSigned v (indexedSignedDirections q))) = _
      rw [preimage_adjoinSigned_equiv,preimage_adjoinSigned_equiv,preimage_adjoinSigned_equiv,hPre]
      rfl
    have hOuter : e ⁻¹' S = adjoinSigned (F c) (adjoinSigned (F a) (adjoinSigned (F b) T)) := by
      change e ⁻¹' adjoinSigned c (adjoinSigned a (adjoinSigned b S₂)) = _
      rw [preimage_adjoinSigned_equiv,preimage_adjoinSigned_equiv,preimage_adjoinSigned_equiv,hInner]
      rfl
    have tailData (z : Vec p n × Vec r n) (hz : z ∈ T) :
        ∃ x ∈ Q₂, z = F x ∨ z = -(F x) := by
      rw [← hInner,← hSigned₂] at hz
      obtain ⟨x,hx,he | he⟩ := hz
      · exact ⟨x,hx,Or.inl (e.injective (he.trans (F.symm_apply_apply _).symm))⟩
      · have hh : e (-(F x)) = -x :=
          (map_neg e _).trans (congrArg Neg.neg (F.symm_apply_apply _))
        exact ⟨x,hx,Or.inr (e.injective (he.trans hh.symm))⟩
    have leaf₁ (z : Vec p n × Vec r n) (hz : z ∈ T) : B z.1 (F a).1 = 0 := by
      obtain ⟨x,hx,rfl | rfl⟩ := tailData z hz
      · exact (first x a).trans (hLeaf₁ x hx)
      · simpa only [Prod.fst_neg,map_neg,AddMonoidHom.neg_apply,neg_eq_zero] using
          (first x a).trans (hLeaf₁ x hx)
    have orth₁ (z : Vec p n × Vec r n) (hz : z ∈ T) : D (F a).2 z.2 = 0 := by
      obtain ⟨x,hx,rfl | rfl⟩ := tailData z hz
      · exact (second a x).trans (hOrth₁ x (hBase hx))
      · simpa only [Prod.snd_neg,map_neg,neg_eq_zero] using (second a x).trans (hOrth₁ x (hBase hx))
    rw [hOuter]
    exact cover_product_with_two_successive_triples hp hr cop hpo hro
      (fun x => funext (fun j => ZModModule.char_nsmul_eq_zero p (x j)))
      (fun x => funext (fun j => ZModModule.char_nsmul_eq_zero r (x j)))
      B D matrixPairing_alt matrixPairing_alt (F a) (F b) (F c) (F u) (F v) (F w) (F ∘ q) hl
      (by rwa [first]) (by simpa only [first] using hSame₁) (by rwa [first])
      ((second a b).trans (hOrth₁ b bQ)) ((second a c).trans (hOrth₁ c cQ)) leaf₁ orth₁
      (by rwa [first]) (by rwa [first]) ((second u v).trans (hOrth₂ v vQ))
      ((second u w).trans (hOrth₂ w wQ)) (fun i => (first (q i) u).trans (hLeaf₂ i))
      (fun i => (second u (q i)).trans (hOrth₂ _ (qQ i)))

end NonorthogonalSums

#print axioms NonorthogonalSums.mo_482432_two_prime_with_two_successive_triples
