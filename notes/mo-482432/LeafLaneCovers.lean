import FourDirectionCovers

namespace NonorthogonalSums

variable {G K : Type*} [AddCommGroup G] [AddCommGroup K]

private theorem image_adjoinSigned_of_map_neg (f : G → K) (u : G) (T : Set G)
    (hu : f (-u) = -f u) :
    f '' adjoinSigned u T = adjoinSigned (f u) (f '' T) := by
  ext q
  constructor
  · rintro ⟨x,(hx | rfl | rfl),rfl⟩
    · exact Or.inl ⟨x,hx,rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr hu)
  · rintro (⟨x,hx,rfl⟩ | rfl | rfl)
    · exact ⟨x,Or.inl hx,rfl⟩
    · exact ⟨u,Or.inr (Or.inl rfl),rfl⟩
    · exact ⟨-u,Or.inr (Or.inr rfl),hu⟩

/-- A first-factor leaf has only one first-factor pairing. If its
neighbor is orthogonal to the family in the second factor, the plane
construction removes that neighbor and leaves three signed directions. -/
theorem cover_product_signedQuad_leaf [Finite G] [Finite K] {p r : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hpOdd : p % 2 = 1) (hrOdd : r % 2 = 1) (cop : p.Coprime r)
    (hG : ∀ x : G, p • x = 0) (hK : ∀ x : K, r • x = 0)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ x, B x x = 0) (hAltD : ∀ x, D x x = 0)
    (u v w z : G × K)
    (huv : B u.1 v.1 ≠ 0) (hw : B w.1 v.1 = 0) (hz : B z.1 v.1 = 0)
    (hDv : D u.2 v.2 = 0) (hDw : D u.2 w.2 = 0) (hDz : D u.2 z.2 = 0) :
    HasCover (directionStep (productPairing B D) (signedQuad u v w z))
      (active (productPairing B D) (signedQuad u v w z)) := by
  let T := signedTriple v w z
  have hvT : v ∈ T := Or.inr (Or.inl rfl)
  have hwT : w ∈ T := Or.inl (Or.inr (Or.inl rfl))
  have hzT : z ∈ T := Or.inl (Or.inl (Or.inr (Or.inl rfl)))
  have hOrthV (q : G × K) (hq : q ∈ T) : B q.1 v.1 = 0 := by
    rcases hq with (((h | rfl | rfl) | rfl | rfl) | rfl | rfl)
    · exact h.elim
    · exact hz
    · simp [hz]
    · exact hw
    · simp [hw]
    · exact hAltB _
    · simp [hAltB]
  have hOrth : ∀ q ∈ T, D u.2 q.2 = 0 := by
    rintro q (((h | rfl | rfl) | rfl | rfl) | rfl | rfl)
    · exact h.elim
    · exact hDz
    · simp [hDz]
    · exact hDw
    · simp [hDw]
    · exact hDv
    · simp [hDv]
  apply cover_product_from_pure_models hK B D hAltD u T hOrth
  intro K' _ _ hK' D' hAltD' f hFst hFNeg
  have hImage : f '' T = signedTriple (f v) (f w) (f z) := by
    change f '' adjoinSigned v (adjoinSigned w (adjoinSigned z ∅)) = _
    rw [image_adjoinSigned_of_map_neg f v _ (hFNeg v hvT),
      image_adjoinSigned_of_map_neg f w _ (hFNeg w hwT),
      image_adjoinSigned_of_map_neg f z _ (hFNeg z hzT),Set.image_empty]
    rfl
  refine cover_product_pure_axis_from_lane hp hr hpOdd hrOdd cop hG hK' B D' hAltB hAltD'
    u.1 (f '' T) ?_ (f v) ⟨v,hvT,rfl⟩ ?_ ?_ ?_
  · rw [hImage]
    exact signedTriple_neg _ _ _
  · simpa only [hFst v hvT] using huv
  · rintro _ ⟨q,hq,rfl⟩
    simpa only [hFst q hq,hFst v hvT] using hOrthV q hq
  · intro H g _
    rw [hImage,image_signedTriple]
    exact cover_product_signedTriple hp hr hpOdd hrOdd cop
      (fun x : H => Subtype.ext (hG x.1)) hK' (pullPairing B H.subtype) D'
      (fun x => hAltB x.1) hAltD' (g (f v)) (g (f w)) (g (f z))

open OMA.S_mo_482432

set_option maxHeartbeats 800000 in
/-- The exact four-direction inequality over two odd primes, for a leaf
whose neighbor is orthogonal in the second factor. -/
theorem mo_482432_four_with_leaf {p r n : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hpOdd : p % 2 = 1) (hrOdd : r % 2 = 1) (cop : p.Coprime r)
    (P Q : Finset (Vec (p*r) n)) (u v w z : Vec (p*r) n) (hQ : Q = {u,v,w,z})
    (huv : (ZMod.chineseRemainder cop (pairing u v)).1 ≠ 0)
    (hw : (ZMod.chineseRemainder cop (pairing w v)).1 = 0)
    (hz : (ZMod.chineseRemainder cop (pairing z v)).1 = 0)
    (hDv : (ZMod.chineseRemainder cop (pairing u v)).2 = 0)
    (hDw : (ZMod.chineseRemainder cop (pairing u w)).2 = 0)
    (hDz : (ZMod.chineseRemainder cop (pairing u z)).2 = 0)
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
    exact cover_product_signedQuad_leaf hp hr hpOdd hrOdd cop
      (fun x => funext fun i => ZModModule.char_nsmul_eq_zero p (x i))
      (fun x => funext fun i => ZModModule.char_nsmul_eq_zero r (x i))
      B D matrixPairing_alt matrixPairing_alt (f u) (f v) (f w) (f z)
      (by simpa only [hFirst] using huv) (by simpa only [hFirst] using hw)
      (by simpa only [hFirst] using hz) (by simpa only [hSecond] using hDv)
      (by simpa only [hSecond] using hDw) (by simpa only [hSecond] using hDz)

end NonorthogonalSums

#print axioms NonorthogonalSums.cover_product_signedQuad_leaf
#print axioms NonorthogonalSums.mo_482432_four_with_leaf