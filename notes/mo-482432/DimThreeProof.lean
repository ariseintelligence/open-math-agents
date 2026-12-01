import CRTTwoPrimeProof

namespace NonorthogonalSums

open OMA.S_mo_482432

/-- The signed alternating matrix on three coordinates factors through
the two independent coordinates obtained by killing its radical. -/
def dimThreeProject (m : ℕ) : Vec m 3 →+ Grid m where
  toFun x := (x 0 - x 2, x 1 + x 2)
  map_zero' := by simp
  map_add' x y := by
    change ((x 0 + y 0) - (x 2 + y 2), (x 1 + y 1) + (x 2 + y 2)) =
      ((x 0 - x 2) + (y 0 - y 2), (x 1 + x 2) + (y 1 + y 2))
    apply Prod.ext <;> abel_nf

theorem dimThreeProject_pairing (m : ℕ) (x y : Vec m 3) :
    matrixPairing x y = detPairing m (dimThreeProject m x) (dimThreeProject m y) := by
  change pairing x y = (x 0 - x 2) * (y 1 + y 2) - (x 1 + x 2) * (y 0 - y 2)
  have h02 : (0 : Fin 3) < 2 := by decide
  have h12 : (1 : Fin 3) < 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  norm_num [pairing,Fin.sum_univ_three,h02,h12,h20]
  ring

theorem two_prime_determinant_cover {p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (cop : p.Coprime r) (hpOdd : p % 2 = 1) (hrOdd : r % 2 = 1)
    (Q : Set (Grid (p*r))) (hNeg : ∀ q ∈ Q, -q ∈ Q) :
    HasCover (directionStep (detPairing (p*r)) Q) (active (detPairing (p*r)) Q) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact r.Prime := ⟨hr⟩
  let : NeZero (p*r) := ⟨mul_ne_zero hp.ne_zero hr.ne_zero⟩
  have hp3 : 2 < p := by have h := hp.two_le; omega
  have hr3 : 2 < r := by have h := hr.two_le; omega
  let E := (gridCRT cop).symm
  have hSigns : ∀ x ∈ E ⁻¹' Q, -x ∈ E ⁻¹' Q := by
    intro x hx
    change E (-x) ∈ Q
    rw [map_neg]
    exact hNeg (E x) hx
  apply cover_via_zero_equiv E (linePairing p r) (detPairing (p*r)) Q ?_
    (crt_two_prime_planes_cover cop hp3 hr3 hpOdd hrOdd (E ⁻¹' Q) hSigns)
  intro x y
  have he := gridCRT_det cop (E x) (E y)
  change linePairing p r ((gridCRT cop) (E x)) ((gridCRT cop) (E y)) =
    ZMod.chineseRemainder cop (detPairing (p*r) (E x) (E y)) at he
  have he' : linePairing p r x y =
      ZMod.chineseRemainder cop (detPairing (p*r) (E x) (E y)) := by
    simpa only [E,AddEquiv.apply_symm_apply] using he
  rw [he']
  constructor
  · intro h
    apply (ZMod.chineseRemainder cop).injective
    simpa only [map_zero] using h
  · intro h
    rw [h,map_zero]

/-- The squarefree two-prime cover lifts to any pairing that factors
through a determinant on two coordinates. -/
theorem cover_two_prime_plane_pullback {p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (cop : p.Coprime r) (hpOdd : p % 2 = 1) (hrOdd : r % 2 = 1)
    {G : Type*} [AddCommGroup G] (T : G →+ Grid (p*r)) (B : Pairing G (ZMod (p*r)))
    (hPair : ∀ x y, B x y = detPairing (p*r) (T x) (T y))
    (Q : Set G) (hNeg : ∀ q ∈ Q, -q ∈ Q) :
    HasCover (directionStep B Q) (active B Q) := by
  have hSign : ∀ w ∈ T '' Q, -w ∈ T '' Q := by
    rintro _ ⟨w,hw,rfl⟩
    exact ⟨-w,hNeg w hw,map_neg T w⟩
  exact cover_lift_pairing T B (detPairing (p*r)) Q hPair
    (two_prime_determinant_cover hp hr cop hpOdd hrOdd (T '' Q) hSign)

/-- The exact MO-482432 bound holds in dimension three over the product
of any two distinct odd primes, for arbitrary direction sets. -/
theorem mo_482432_two_prime_dim_three {p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (cop : p.Coprime r) (hpOdd : p % 2 = 1) (hrOdd : r % 2 = 1)
    (P Q : Finset (Vec (p*r) 3)) (detects : ∀ x ∈ P, ∃ q ∈ Q, pairing x q ≠ 0) :
    P.card ≤ (values P Q).ncard := by
  classical
  let : NeZero (p*r) := ⟨mul_ne_zero hp.ne_zero hr.ne_zero⟩
  let A : Set (Vec (p*r) 3) := {v | ∃ q ∈ Q, v = q ∨ v = -q}
  let T := dimThreeProject (p*r)
  let B : Pairing (Vec (p*r) 3) (ZMod (p*r)) := matrixPairing
  have hSign : ∀ v ∈ A, -v ∈ A := by
    rintro v ⟨q,hq,h | h⟩
    · exact ⟨q,hq,Or.inr (congrArg Neg.neg h)⟩
    · exact ⟨q,hq,Or.inl ((congrArg Neg.neg h).trans (neg_neg q))⟩
  obtain ⟨f,_,hInj,hStep⟩ := cover_two_prime_plane_pullback hp hr cop hpOdd hrOdd
    T B (dimThreeProject_pairing _) A hSign
  have hActive (x : Vec (p*r) 3) (hx : x ∈ P) : x ∈ active B A := by
    obtain ⟨q,hq,hB⟩ := detects x hx
    exact ⟨q,⟨q,hq,Or.inl rfl⟩,hB⟩
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn f ?_ ?_
  · intro x hx
    obtain ⟨w,⟨q,hq,hw | hw⟩,hTest,hMove⟩ := hStep x (hActive x hx)
    · subst w
      exact ⟨x,hx,q,hq,hTest,Or.inl hMove⟩
    · subst w
      refine ⟨x,hx,q,hq,?_,Or.inr ?_⟩
      · simpa only [map_neg,neg_ne_zero,B,matrixPairing_apply] using hTest
      · simpa only [sub_eq_add_neg] using hMove
  · intro x hx y hy he
    exact hInj (hActive x hx) (hActive y hy) he

end NonorthogonalSums

#print axioms NonorthogonalSums.cover_two_prime_plane_pullback
#print axioms NonorthogonalSums.mo_482432_two_prime_dim_three