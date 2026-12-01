import DependentDirections

namespace NonorthogonalSums

variable {G K : Type*} [AddCommGroup G] [AddCommGroup K]

/-- The cross between the two isotropic pairs may have either rank. -/
theorem cover_product_signedQuad_isotropic_cross [Finite G] [Finite K] {p r : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hpo : p % 2 = 1) (hro : r % 2 = 1) (cop : p.Coprime r)
    (hG : ∀ x : G,p • x = 0) (hK : ∀ y : K,r • y = 0)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ x,B x x = 0) (hAltD : ∀ x,D x x = 0)
    (u v w z : G × K)
    (huv : B u.1 v.1 = 0) (hwz : B w.1 z.1 = 0) (huw : B u.1 w.1 ≠ 0)
    (hDuv : D u.2 v.2 = 0) (hDuw : D u.2 w.2 = 0) (hDuz : D u.2 z.2 = 0)
    (hDvw : D v.2 w.2 = 0) (hDvz : D v.2 z.2 = 0) :
    HasCover (directionStep (productPairing B D) (signedQuad u v w z))
      (active (productPairing B D) (signedQuad u v w z)) := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero r := ⟨hr.ne_zero⟩
  by_cases hDet : crossPairingDet B u.1 v.1 w.1 z.1 = 0
  · exact cover_signedQuad_dependent_cross hp hr hpo hro cop hG hK B D hAltB hAltD
      u v w z huv huw hDet hDuv hDuw hDuz hDvw hDvz
  · have hpr : p ≠ r := by
      intro h
      subst r
      have he := cop.gcd_eq_one
      rw [Nat.gcd_self] at he
      exact hp.ne_one he
    have hp₂ : 2 < p := by
      have := hp.two_le
      omega
    exact cover_signedQuad_invertible_cross hp₂ hpo hr hro hpr hK B D hAltB hAltD
      u v w z huv hwz hDet hDuv hDuw hDuz hDvw hDvz

open OMA.S_mo_482432

set_option maxHeartbeats 800000 in
/-- The MO-482432 inequality for four directions forming two isotropic pairs
in the first factor, one orthogonal to every direction in the second. -/
theorem mo_482432_four_isotropic_cross {p r n : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hpo : p % 2 = 1) (hro : r % 2 = 1) (cop : p.Coprime r)
    (P Q : Finset (Vec (p*r) n)) (u v w z : Vec (p*r) n) (hQ : Q = {u,v,w,z})
    (huv : (ZMod.chineseRemainder cop (pairing u v)).1 = 0)
    (hwz : (ZMod.chineseRemainder cop (pairing w z)).1 = 0)
    (huw : (ZMod.chineseRemainder cop (pairing u w)).1 ≠ 0)
    (hDuv : (ZMod.chineseRemainder cop (pairing u v)).2 = 0)
    (hDuw : (ZMod.chineseRemainder cop (pairing u w)).2 = 0)
    (hDuz : (ZMod.chineseRemainder cop (pairing u z)).2 = 0)
    (hDvw : (ZMod.chineseRemainder cop (pairing v w)).2 = 0)
    (hDvz : (ZMod.chineseRemainder cop (pairing v z)).2 = 0)
    (detects : ∀ x ∈ P, ∃ q ∈ Q, pairing x q ≠ 0) :
    P.card ≤ (values P Q).ncard := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero r := ⟨hr.ne_zero⟩
  let : NeZero (p*r) := ⟨mul_ne_zero hp.ne_zero hr.ne_zero⟩
  let f := vectorsCRT cop n
  let e := f.symm
  let A := signedQuad u v w z
  let B : Pairing (Vec p n) (ZMod p) := matrixPairing
  let D : Pairing (Vec r n) (ZMod r) := matrixPairing
  have hPair (x y : Vec (p*r) n) :
      ZMod.chineseRemainder cop (pairing x y) = (B (f x).1 (f y).1,D (f x).2 (f y).2) :=
    vectorsCRT_pairing cop x y
  have hFirst (x y : Vec (p*r) n) :
      (ZMod.chineseRemainder cop (pairing x y)).1 = B (f x).1 (f y).1 :=
    congrArg (fun t : ZMod p × ZMod r => t.1) (hPair x y)
  have hSecond (x y : Vec (p*r) n) :
      (ZMod.chineseRemainder cop (pairing x y)).2 = D (f x).2 (f y).2 :=
    congrArg (fun t : ZMod p × ZMod r => t.2) (hPair x y)
  apply matrix_values_bound_of_cover P Q A (fun q => by rw [hQ]; exact mem_signedQuad_iff) ?_ detects
  refine cover_via_zero_equiv e (productPairing B D) matrixPairing A ?_ ?_
  · intro x y
    have he : ZMod.chineseRemainder cop (matrixPairing (e x) (e y)) =
        productPairing B D x y := by
      have h := hPair (e x) (e y)
      change ZMod.chineseRemainder cop (pairing (e x) (e y)) = (B x.1 y.1,D x.2 y.2)
      simpa only [f,e,AddEquiv.apply_symm_apply] using h
    rw [← he]
    constructor
    · intro he'
      exact (ZMod.chineseRemainder cop).injective (he'.trans (map_zero _).symm)
    · intro he'
      rw [he',map_zero]
  · have hA : e ⁻¹' A = signedQuad (f u) (f v) (f w) (f z) := by
      change e ⁻¹' adjoinSigned u (signedTriple v w z) = _
      rw [preimage_adjoinSigned_equiv,preimage_signedTriple]
      rfl
    rw [hA]
    exact cover_product_signedQuad_isotropic_cross hp hr hpo hro cop
      (fun x => funext fun i => ZModModule.char_nsmul_eq_zero p (x i))
      (fun x => funext fun i => ZModModule.char_nsmul_eq_zero r (x i))
      B D matrixPairing_alt matrixPairing_alt (f u) (f v) (f w) (f z)
      (by simpa only [hFirst] using huv) (by simpa only [hFirst] using hwz)
      (by simpa only [hFirst] using huw) (by simpa only [hSecond] using hDuv)
      (by simpa only [hSecond] using hDuw) (by simpa only [hSecond] using hDuz)
      (by simpa only [hSecond] using hDvw) (by simpa only [hSecond] using hDvz)

end NonorthogonalSums

#print axioms NonorthogonalSums.cover_product_signedQuad_isotropic_cross
#print axioms NonorthogonalSums.mo_482432_four_isotropic_cross
