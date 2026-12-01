import TwoAxisRestriction
import PlaneProductCovers

namespace NonorthogonalSums

variable {G K : Type*} [AddCommGroup G] [AddCommGroup K]

def crossPairingDet {p : ℕ} (B : Pairing G (ZMod p)) (u v w z : G) : ZMod p :=
  B u w * B v z - B u z * B v w

private def axisCoordinates {p : ℕ} [Fact p.Prime]
    (B : Pairing G (ZMod p)) (u v w z : G) : G →+ Grid p × Grid p where
  toFun x :=
    (((B x w * B v z - B x z * B v w) / crossPairingDet B u v w z,
      (B u w * B x z - B u z * B x w) / crossPairingDet B u v w z),
     (B u x,B v x))
  map_zero' := by simp
  map_add' x y := by
    apply Prod.ext
    · apply Prod.ext <;> simp [div_eq_mul_inv,AddMonoidHom.add_apply] <;> ring
    · exact Prod.ext (map_add (B u) x y) (map_add (B v) x y)

private theorem axes_coords_left {p : ℕ} [Fact p.Prime]
    (B : Pairing G (ZMod p)) (hAlt : ∀ x,B x x = 0)
    (u v w z : G) (huv : B u v = 0) (hDet : crossPairingDet B u v w z ≠ 0) :
    axisCoordinates B u v w z u = ((1,0),0) := by
  have hvu : B v u = 0 := by rw [pairing_skew B hAlt v u,huv,neg_zero]
  apply Prod.ext
  · apply Prod.ext
    · exact div_self hDet
    · change (B u w * B u z - B u z * B u w) / _ = 0
      rw [mul_comm (B u w) (B u z),sub_self,zero_div]
  · exact Prod.ext (hAlt u) hvu

private theorem axes_coords_right {p : ℕ} [Fact p.Prime]
    (B : Pairing G (ZMod p)) (hAlt : ∀ x,B x x = 0)
    (u v w z : G) (huv : B u v = 0) (hDet : crossPairingDet B u v w z ≠ 0) :
    axisCoordinates B u v w z v = ((0,1),0) := by
  apply Prod.ext
  · apply Prod.ext
    · change (B v w * B v z - B v z * B v w) / _ = 0
      rw [mul_comm (B v w) (B v z),sub_self,zero_div]
    · exact div_self hDet
  · exact Prod.ext huv (hAlt v)

private theorem axes_coords_transverse {p : ℕ} [Fact p.Prime]
    (B : Pairing G (ZMod p)) (u v w z x : G) (hxw : B x w = 0) (hxz : B x z = 0) :
    axisCoordinates B u v w z x = (0,(B u x,B v x)) := by
  apply Prod.ext
  · apply Prod.ext
    · change (B x w * B v z - B x z * B v w) / _ = 0
      simp [hxw,hxz]
    · change (B u w * B x z - B u z * B x w) / _ = 0
      simp [hxw,hxz]
  · rfl

private theorem axis_coordinates_test_transverse {p : ℕ} [Fact p.Prime]
    (B : Pairing G (ZMod p)) (u v w z x : G) (hDet : crossPairingDet B u v w z ≠ 0) :
    gridDot (axisCoordinates B u v w z x).1 (B u w,B v w) = B x w ∧
      gridDot (axisCoordinates B u v w z x).1 (B u z,B v z) = B x z := by
  constructor
  · change ((B x w * B v z - B x z * B v w) / _)*B u w +
      ((B u w * B x z - B u z * B x w) / _)*B v w = B x w
    field_simp [hDet]
    unfold crossPairingDet
    ring
  · change ((B x w * B v z - B x z * B v w) / _)*B u z +
      ((B u w * B x z - B u z * B x w) / _)*B v z = B x z
    field_simp [hDet]
    unfold crossPairingDet
    ring

private theorem crossPairing_detects {p : ℕ} [Fact p.Prime]
    (B : Pairing G (ZMod p)) (u v w z : G) (hDet : crossPairingDet B u v w z ≠ 0)
    (t : Grid p) (ht : t ≠ 0) :
    gridDot t (B u w,B v w) ≠ 0 ∨ gridDot t (B u z,B v z) ≠ 0 := by
  by_contra! h
  apply ht
  have H₁ : crossPairingDet B u v w z * t.1 =
      B v z * gridDot t (B u w,B v w) - B v w * gridDot t (B u z,B v z) := by
    unfold crossPairingDet gridDot
    ring
  have H₂ : crossPairingDet B u v w z * t.2 =
      B u w * gridDot t (B u z,B v z) - B u z * gridDot t (B u w,B v w) := by
    unfold crossPairingDet gridDot
    ring
  simp only [h.1,h.2,mul_zero,sub_zero] at H₁ H₂
  exact Prod.ext ((mul_eq_zero.mp H₁).resolve_left hDet) ((mul_eq_zero.mp H₂).resolve_left hDet)

/-- A nonsingular first-prime cross pairing between two isotropic pairs,
with one pair orthogonal to every direction in the second prime factor. -/
theorem cover_signedQuad_invertible_cross {p r : ℕ} [Fact p.Prime] [NeZero r] [Finite K]
    (hp : 2 < p) (hpo : p % 2 = 1) (hr : r.Prime) (hro : r % 2 = 1)
    (hpr : p ≠ r) (hKill : ∀ y : K,r • y = 0)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ x,B x x = 0) (hAltD : ∀ y,D y y = 0)
    (u v w z : G × K)
    (huv : B u.1 v.1 = 0) (hwz : B w.1 z.1 = 0)
    (hDet : crossPairingDet B u.1 v.1 w.1 z.1 ≠ 0)
    (hDuv : D u.2 v.2 = 0) (hDuw : D u.2 w.2 = 0) (hDuz : D u.2 z.2 = 0)
    (hDvw : D v.2 w.2 = 0) (hDvz : D v.2 z.2 = 0) :
    HasCover (directionStep (productPairing B D) (signedQuad u v w z))
      (active (productPairing B D) (signedQuad u v w z)) := by
  let A := axisCoordinates B u.1 v.1 w.1 z.1
  let f : G × K →+ TwoAxisGrid p K := A.prodMap (AddMonoidHom.id K)
  have hU : (f u).1 = ((1,0),0) := axes_coords_left B hAltB _ _ _ _ huv hDet
  have hV : (f v).1 = ((0,1),0) := axes_coords_right B hAltB _ _ _ _ huv hDet
  have hW : (f w).1 = (0,(B u.1 w.1,B v.1 w.1)) :=
    axes_coords_transverse B _ _ _ _ _ (hAltB _) hwz
  have hwz' : B z.1 w.1 = 0 := by rw [pairing_skew B hAltB z.1 w.1,hwz,neg_zero]
  have hZ : (f z).1 = (0,(B u.1 z.1,B v.1 z.1)) :=
    axes_coords_transverse B _ _ _ _ _ hwz' (hAltB _)
  let E := productPairing (axisPairing p) D
  have hFirst (x q : G × K) : q ∈ signedQuad u v w z →
      axisPairing p (f x).1 (f q).1 = B x.1 q.1 := by
    have utest : axisPairing p (f x).1 (f u).1 = B x.1 u.1 := by
      rw [hU,axisPairing_apply,pairing_skew B hAltB x.1 u.1]
      change gridDot (A x.1).1 0 - gridDot (B u.1 x.1,B v.1 x.1) (1,0) = _
      simp [gridDot]
    have vtest : axisPairing p (f x).1 (f v).1 = B x.1 v.1 := by
      rw [hV,axisPairing_apply,pairing_skew B hAltB x.1 v.1]
      change gridDot (A x.1).1 0 - gridDot (B u.1 x.1,B v.1 x.1) (0,1) = _
      simp [gridDot]
    have wtest : axisPairing p (f x).1 (f w).1 = B x.1 w.1 := by
      rw [hW,axisPairing_apply,show gridDot (f x).1.2 0 = 0 by simp [gridDot],sub_zero]
      exact (axis_coordinates_test_transverse B _ _ _ _ x.1 hDet).1
    have ztest : axisPairing p (f x).1 (f z).1 = B x.1 z.1 := by
      rw [hZ,axisPairing_apply,show gridDot (f x).1.2 0 = 0 by simp [gridDot],sub_zero]
      exact (axis_coordinates_test_transverse B _ _ _ _ x.1 hDet).2
    rintro ((((h | rfl | rfl) | rfl | rfl) | rfl | rfl) | rfl | rfl)
    · exact h.elim
    · exact ztest
    · simpa only [map_neg,Prod.fst_neg] using congrArg Neg.neg ztest
    · exact wtest
    · simpa only [map_neg,Prod.fst_neg] using congrArg Neg.neg wtest
    · exact vtest
    · simpa only [map_neg,Prod.fst_neg] using congrArg Neg.neg vtest
    · exact utest
    · simpa only [map_neg,Prod.fst_neg] using congrArg Neg.neg utest
  apply cover_lift_on_directions f (productPairing B D) E
  · intro x q hq
    have h : E (f x) (f q) = productPairing B D x q := Prod.ext (hFirst x q hq) rfl
    rw [h]
  · let T := adjoinSigned (f w) (adjoinSigned (f z) ∅)
    change HasCover (directionStep E (f '' adjoinSigned u (adjoinSigned v (adjoinSigned w
      (adjoinSigned z ∅))))) (active E (f '' adjoinSigned u (adjoinSigned v (adjoinSigned w
      (adjoinSigned z ∅)))))
    rw [image_adjoinSigned,image_adjoinSigned,image_adjoinSigned,image_adjoinSigned,Set.image_empty]
    refine cover_two_orthogonal_axes hp hpo hr hro hpr hKill D hAltD (f u) (f v) T hU hV
      (adjoinSigned_neg _ _ (adjoinSigned_neg _ _ (by simp))) ?_ ?_ ?_ ?_
    · rintro _ ((h | rfl | rfl) | rfl | rfl)
      · exact h.elim
      · exact congrArg Prod.fst hZ
      · simp [hZ]
      · exact congrArg Prod.fst hW
      · simp [hW]
    · intro t ht
      rcases crossPairing_detects B u.1 v.1 w.1 z.1 hDet t ht with h | h
      · exact ⟨f w,Or.inr (Or.inl rfl),by simpa only [hW] using h⟩
      · exact ⟨f z,Or.inl (Or.inr (Or.inl rfl)),by simpa only [hZ] using h⟩
    · rintro _ (((h | rfl | rfl) | rfl | rfl) | rfl | rfl)
      · exact h.elim
      · exact hDuz
      · change D u.2 (-z.2) = 0
        simp [hDuz]
      · exact hDuw
      · change D u.2 (-w.2) = 0
        simp [hDuw]
      · exact hDuv
      · change D u.2 (-v.2) = 0
        simp [hDuv]
    · rintro _ ((h | rfl | rfl) | rfl | rfl)
      · exact h.elim
      · exact hDvz
      · change D v.2 (-z.2) = 0
        simp [hDvz]
      · exact hDvw
      · change D v.2 (-w.2) = 0
        simp [hDvw]

end NonorthogonalSums

#print axioms NonorthogonalSums.cover_signedQuad_invertible_cross
