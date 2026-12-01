import CoupledPlanes
import TwoAxisFourDirections

namespace NonorthogonalSums

def internalPairing (r : ℕ) : Pairing (Grid r × Grid r) (ZMod r) :=
  splitPairing (AddMonoidHom.id (ZMod r)) (detPairing r)

theorem internalPairing_apply {r : ℕ} (x y : Grid r × Grid r) :
    internalPairing r x y = detPairing r x.1 y.1 + detPairing r x.2 y.2 := rfl

theorem internalPairing_alt {r : ℕ} (x : Grid r × Grid r) :
    internalPairing r x x = 0 := by
  simp only [internalPairing_apply,detPairing_alt,add_zero]

variable {T S G K : Type*} [AddCommGroup T] [AddCommGroup S] [AddCommGroup G] [AddCommGroup K]

private theorem signedQuad_flip_second (u v w z : G) :
    signedQuad u (-v) w z = signedQuad u v w z := by
  ext q
  simp only [signedQuad,signedTriple,adjoinSigned,Set.mem_ofPred_eq,neg_neg]
  tauto

private theorem mod_prime_odd_nz_neg {p : ℕ} [Fact p.Prime] [Module (ZMod p) T]
    (hp : 2 < p) {u : T} (hu : u ≠ 0) : -u ≠ u := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have he := congrArg ZMod.val h
    change ((2 : ℕ) : ZMod p).val = (0 : ZMod p).val at he
    rw [ZMod.val_cast_of_lt hp,ZMod.val_zero] at he
    omega
  intro h
  have hx : (2 : ZMod p) • u = 0 := by
    have he : -u+u = 0 := neg_add_cancel u
    rw [h] at he
    simpa only [two_smul] using he
  exact hu ((smul_eq_zero.mp hx).resolve_left h2)

private theorem cover_normalized_coupled_planes {p r : ℕ} [Fact p.Prime] [Fact r.Prime]
    [Module (ZMod p) T] [Module (ZMod p) S]
    (hp : 2 < p) (hr : 2 < r) (hpo : p % 2 = 1) (hro : r % 2 = 1) (cop : p.Coprime r)
    (A : Pairing (T × S) (ZMod p)) (hAlt : ∀ x,A x x = 0)
    (u v : T) (hu : u ≠ 0) (hv : v ≠ 0) (w z : S)
    (a b : S →ₗ[ZMod p] ZMod p) (ha : a w ≠ 0)
    (hU : ∀ s : S,A (0,s) (u,0) = -a s)
    (hV : ∀ s : S,A (0,s) (v,0) = -b s)
    (hLaneW : ∀ t s,A (t,s) (0,w) = A (t,0) (0,w))
    (hLaneZ : ∀ t s,A (t,s) (0,z) = A (t,0) (0,z))
    (hW₁ : A (u,0) (0,w) ≠ 0) (hW₂ : A (v,0) (0,w) ≠ 0)
    (hSpan : ∀ t : T,t ≠ 0 → A (t,0) (0,w) ≠ 0 ∨ A (t,0) (0,z) ≠ 0) :
    let P := productPairing A (internalPairing r)
    let Q := @signedQuad (CoupledGrid T S r) _
      (coupledLeft u (horizontalUnit r)) (coupledLeft v (verticalUnit r))
      (coupledRight w (horizontalUnit r)) (coupledRight z (verticalUnit r))
    HasCover (directionStep P Q) (active P Q) := by
  classical
  let P := productPairing A (internalPairing r)
  let U : CoupledGrid T S r := coupledLeft u (horizontalUnit r)
  let V : CoupledGrid T S r := coupledLeft v (verticalUnit r)
  let W : CoupledGrid T S r := coupledRight w (horizontalUnit r)
  let Z : CoupledGrid T S r := coupledRight z (verticalUnit r)
  let v' := if v = u then -v else v
  let ε : ZMod r := if v = u then -1 else 1
  let V' : CoupledGrid T S r := coupledLeft v' (0,ε)
  have hOrientation : signedQuad U V' W Z = signedQuad U V W Z := by
    by_cases he : v = u
    · have hV' : V' = -V := by simp [V',V,v',ε,he,coupledLeft,coupledPoint,verticalUnit]
      rw [hV',signedQuad_flip_second]
    · have hV' : V' = V := by simp [V',V,v',ε,he,coupledLeft,coupledPoint,verticalUnit]
      rw [hV']
  change HasCover (directionStep P (signedQuad U V W Z)) (active P (signedQuad U V W Z))
  rw [← hOrientation]
  have hv' : v' ≠ 0 := by by_cases he : v = u <;> simp [v',he,hv,hu]
  have hvu : v' ≠ u := by
    by_cases he : v = u
    · simpa [v',he] using mod_prime_odd_nz_neg hp hu
    · simp [v',he]
  have hε : ε ≠ 0 := by by_cases he : v = u <;> simp [ε,he]
  have hLeft₁ (x : S × Grid r) : P (coupledCenter x) U = 0 ↔ a x.1 = 0 ∧ x.2.2 = 0 := by
    change (A (0,x.1) (u,0),internalPairing r (x.2,0) (horizontalUnit r,0)) = 0 ↔ _
    simp [hU,internalPairing_apply,detPairing_apply,horizontalUnit,Prod.ext_iff]
  have hLeft₂ (x : S × Grid r) : P (coupledCenter x) V' = 0 ↔ b x.1 = 0 ∧ x.2.1 = 0 := by
    have hVbase : P (coupledCenter x) V = 0 ↔ b x.1 = 0 ∧ x.2.1 = 0 := by
      change (A (0,x.1) (v,0),internalPairing r (x.2,0) (verticalUnit r,0)) = 0 ↔ _
      simp [hV,internalPairing_apply,detPairing_apply,verticalUnit,Prod.ext_iff]
    by_cases he : v = u
    · have hV' : V' = -V := by simp [V',V,v',ε,he,coupledLeft,coupledPoint,verticalUnit]
      simpa only [hV',map_neg,neg_eq_zero] using hVbase
    · have hV' : V' = V := by simp [V',V,v',ε,he,coupledLeft,coupledPoint,verticalUnit]
      rwa [hV']
  have hCentreZero (x : S × Grid r) : P (coupledCenter x) W = 0 ∧ P (coupledCenter x) Z = 0 := by
    change (A (0,x.1) (0,w),internalPairing r (x.2,0) (0,horizontalUnit r)) = 0 ∧
      (A (0,x.1) (0,z),internalPairing r (x.2,0) (0,verticalUnit r)) = 0
    have h0 : A (0,0) = 0 := A.map_zero
    simp [hLaneW,hLaneZ,internalPairing_apply,h0]
  have hRight₁ (s : S) (l y : Grid r) (hd : y.2 ≠ 0) : P (coupledPoint 0 s l y) W ≠ 0 := by
    intro he
    have hr₁ : internalPairing r (l,y) (0,horizontalUnit r) = 0 := congrArg Prod.snd he
    exact hd (by simpa [internalPairing_apply,detPairing_apply,horizontalUnit] using hr₁)
  have hRight₂ (s : S) (l y : Grid r) (hd : y.1 ≠ 0) : P (coupledPoint 0 s l y) Z ≠ 0 := by
    intro he
    have hr₂ : internalPairing r (l,y) (0,verticalUnit r) = 0 := congrArg Prod.snd he
    exact hd (by simpa [internalPairing_apply,detPairing_apply,verticalUnit] using hr₂)
  have hNegEval (t : T) : A (-t,0) (0,w) = -A (t,0) (0,w) := by
    have he : -(t,(0 : S)) = (-t,0) := by simp
    rw [← he,map_neg,AddMonoidHom.neg_apply]
  have hRightW (t : T) (hd : A (t,0) (0,w) ≠ 0) (s : S) (l y : Grid r) :
      P (coupledPoint t s l y) W ≠ 0 := fun he =>
    hd ((hLaneW t s).symm.trans (congrArg Prod.fst he))
  have hRightZ (t : T) (hd : A (t,0) (0,z) ≠ 0) (s : S) (l y : Grid r) :
      P (coupledPoint t s l y) Z ≠ 0 := fun he =>
    hd ((hLaneZ t s).symm.trans (congrArg Prod.fst he))
  have hSpecial : ∀ t, (t = u ∨ t = -u ∨ t = v') → ∀ s l y,
      P (coupledPoint t s l y) W ≠ 0 := by
    rintro t (he | he | he)
    · exact he.symm ▸ hRightW u hW₁
    · exact he.symm ▸ hRightW (-u) (by rw [hNegEval]; exact neg_ne_zero.mpr hW₁)
    · rw [he]
      apply hRightW
      by_cases he : v = u
      · simpa [v',he,hNegEval] using hW₂
      · simpa [v',he] using hW₂
  exact cover_coupled_planes hp (Fact.out : r.Prime) hr hpo hro cop P
    (fun x => Prod.ext (hAlt x.1) (internalPairing_alt x.2)) u v' hu hv'
    (mod_prime_odd_nz_neg hp hu) (mod_prime_odd_nz_neg hp hv') hvu ε hε w z a b ha
    hLeft₁ hLeft₂ hCentreZero hRight₁ hRight₂ hSpecial
    (fun t ht => (hSpan t ht).imp (hRightW t) (hRightZ t))

private def scaledReading {p : ℕ} [Fact p.Prime] (L : G →+ ZMod p) (scale : ZMod p) :
    G →+ ZMod p where
  toFun x := L x / scale
  map_zero' := by simp
  map_add' x y := by simp [add_div]

private def internalCoordinates {r : ℕ} [Fact r.Prime]
    (D : Pairing K (ZMod r)) (u v w z : K) : K →+ Grid r × Grid r :=
  ((scaledReading (D.flip v) (D u v)).prod (scaledReading (D u) (D u v))).prod
    ((scaledReading (D.flip z) (D w z)).prod (scaledReading (D w) (D w z)))

/-- The two internal second-prime edges provide independent coordinate
planes. Compression in the first prime can be chosen separately. -/
private theorem cover_lift_coupled_planes {p r : ℕ} [Fact r.Prime]
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r)) (hAltD : ∀ x,D x x = 0)
    (u v w z : G × K)
    (hα : D u.2 v.2 ≠ 0) (hβ : D w.2 z.2 ≠ 0)
    (hU₁ : D u.2 w.2 = 0) (hU₂ : D u.2 z.2 = 0)
    (hV₁ : D v.2 w.2 = 0) (hV₂ : D v.2 z.2 = 0)
    (f : G →+ T × S) (A : Pairing (T × S) (ZMod p)) (tu tv : T) (sw sz : S)
    (hu : f u.1 = (tu,0)) (hv : f v.1 = (tv,0)) (hw : f w.1 = (0,sw)) (hz : f z.1 = (0,sz))
    (hF : ∀ x,
      A (f x) (f u.1) = B x u.1 ∧ A (f x) (f v.1) = B x v.1 ∧
      A (f x) (f w.1) = B x w.1 ∧ A (f x) (f z.1) = B x z.1)
    (hCov :
      let P := productPairing A (internalPairing r)
      let Q := @signedQuad (CoupledGrid T S r) _
        (coupledLeft tu (horizontalUnit r)) (coupledLeft tv (verticalUnit r))
        (coupledRight sw (horizontalUnit r)) (coupledRight sz (verticalUnit r))
      HasCover (directionStep P Q) (active P Q)) :
    HasCover (directionStep (productPairing B D) (signedQuad u v w z))
      (active (productPairing B D) (signedQuad u v w z)) := by
  let g := internalCoordinates D u.2 v.2 w.2 z.2
  let e := f.prodMap g
  let E := internalPairing r
  have hWU : D w.2 u.2 = 0 := by rw [pairing_skew D hAltD w.2 u.2,hU₁,neg_zero]
  have hWV : D w.2 v.2 = 0 := by rw [pairing_skew D hAltD w.2 v.2,hV₁,neg_zero]
  have hZU : D z.2 u.2 = 0 := by rw [pairing_skew D hAltD z.2 u.2,hU₂,neg_zero]
  have hZV : D z.2 v.2 = 0 := by rw [pairing_skew D hAltD z.2 v.2,hV₂,neg_zero]
  have gu : g u.2 = (horizontalUnit r,0) := by
    simp [g,internalCoordinates,scaledReading,hα,hAltD,hU₂,hWU,horizontalUnit]
  have gv : g v.2 = (verticalUnit r,0) := by
    simp [g,internalCoordinates,scaledReading,hα,hAltD,hV₂,hWV,verticalUnit]
  have gw : g w.2 = (0,horizontalUnit r) := by
    simp [g,internalCoordinates,scaledReading,hβ,hAltD,hWV,hU₁,horizontalUnit]
  have gz : g z.2 = (0,verticalUnit r) := by
    simp [g,internalCoordinates,scaledReading,hβ,hAltD,hZV,hU₂,verticalUnit]
  have hgu (x : K) : D x u.2 = 0 ↔ E (g x) (g u.2) = 0 := by
    rw [gu,pairing_skew D hAltD x u.2]
    simp [g,E,internalPairing_apply,detPairing_apply,horizontalUnit,internalCoordinates,scaledReading,
      div_eq_zero_iff,hα]
  have hgv (x : K) : D x v.2 = 0 ↔ E (g x) (g v.2) = 0 := by
    rw [gv]
    simp [g,E,internalPairing_apply,detPairing_apply,verticalUnit,internalCoordinates,scaledReading,
      div_eq_zero_iff,hα]
  have hgw (x : K) : D x w.2 = 0 ↔ E (g x) (g w.2) = 0 := by
    rw [gw,pairing_skew D hAltD x w.2]
    simp [g,E,internalPairing_apply,detPairing_apply,horizontalUnit,internalCoordinates,scaledReading,
      div_eq_zero_iff,hβ]
  have hgz (x : K) : D x z.2 = 0 ↔ E (g x) (g z.2) = 0 := by
    rw [gz]
    simp [g,E,internalPairing_apply,detPairing_apply,verticalUnit,internalCoordinates,scaledReading,
      div_eq_zero_iff,hβ]
  let P := productPairing B D
  let P' := productPairing A E
  have hTest (x q : G × K) (hp : A (f x.1) (f q.1) = B x.1 q.1)
      (hr : D x.2 q.2 = 0 ↔ E (g x.2) (g q.2) = 0) : P x q = 0 ↔ P' (e x) (e q) = 0 := by
    change (B x.1 q.1,D x.2 q.2) = 0 ↔ (A (f x.1) (f q.1),E (g x.2) (g q.2)) = 0
    simp [Prod.ext_iff,hp,hr]
  apply cover_lift_on_directions e P P'
  · rintro x q ((((h | he | he) | he | he) | he | he) | he | he)
    · exact h.elim
    · exact he.symm ▸ hTest x z (hF x.1).2.2.2 (hgz x.2)
    · rw [he]
      simpa only [map_neg,neg_eq_zero] using hTest x z (hF x.1).2.2.2 (hgz x.2)
    · exact he.symm ▸ hTest x w (hF x.1).2.2.1 (hgw x.2)
    · rw [he]
      simpa only [map_neg,neg_eq_zero] using hTest x w (hF x.1).2.2.1 (hgw x.2)
    · exact he.symm ▸ hTest x v (hF x.1).2.1 (hgv x.2)
    · rw [he]
      simpa only [map_neg,neg_eq_zero] using hTest x v (hF x.1).2.1 (hgv x.2)
    · exact he.symm ▸ hTest x u (hF x.1).1 (hgu x.2)
    · rw [he]
      simpa only [map_neg,neg_eq_zero] using hTest x u (hF x.1).1 (hgu x.2)
  · have eu : e u = coupledLeft tu (horizontalUnit r) := Prod.ext hu gu
    have ev : e v = coupledLeft tv (verticalUnit r) := Prod.ext hv gv
    have ew : e w = coupledRight sw (horizontalUnit r) := Prod.ext hw gw
    have ez : e z = coupledRight sz (verticalUnit r) := Prod.ext hz gz
    change HasCover (directionStep P' (e '' adjoinSigned u (adjoinSigned v (adjoinSigned w
      (adjoinSigned z ∅))))) (active P' (e '' adjoinSigned u (adjoinSigned v (adjoinSigned w
      (adjoinSigned z ∅)))))
    rw [image_adjoinSigned,image_adjoinSigned,image_adjoinSigned,image_adjoinSigned,
      Set.image_empty,eu,ev,ew,ez]
    exact hCov

private theorem axisPairing_alt {p : ℕ} (x : Grid p × Grid p) :
    axisPairing p x x = 0 := by
  rw [axisPairing_apply]
  unfold gridDot
  ring

/-- Full rank in the first prime, with the two internal edges in the
second prime. Both left directions pair nontrivially with the first
right direction. -/
theorem cover_signedQuad_coupled_full_rank {p r : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hpo : p % 2 = 1) (hro : r % 2 = 1) (cop : p.Coprime r)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ x,B x x = 0) (hAltD : ∀ x,D x x = 0) (u v w z : G × K)
    (hUV : B u.1 v.1 = 0) (hWZ : B w.1 z.1 = 0)
    (hUW : B u.1 w.1 ≠ 0) (hVW : B v.1 w.1 ≠ 0)
    (hDet : crossPairingDet B u.1 v.1 w.1 z.1 ≠ 0)
    (hα : D u.2 v.2 ≠ 0) (hβ : D w.2 z.2 ≠ 0)
    (hU₁ : D u.2 w.2 = 0) (hU₂ : D u.2 z.2 = 0)
    (hV₁ : D v.2 w.2 = 0) (hV₂ : D v.2 z.2 = 0) :
    HasCover (directionStep (productPairing B D) (signedQuad u v w z))
      (active (productPairing B D) (signedQuad u v w z)) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact r.Prime := ⟨hr⟩
  have hp₂ : 2 < p := by have := hp.two_le; omega
  have hr₂ : 2 < r := by have := hr.two_le; omega
  let f := axisCoordinates B u.1 v.1 w.1 z.1
  let tw : Grid p := (B u.1 w.1,B v.1 w.1)
  let tz : Grid p := (B u.1 z.1,B v.1 z.1)
  have hu : f u.1 = ((1,0),0) := axes_coords_left B hAltB _ _ _ _ hUV hDet
  have hv : f v.1 = ((0,1),0) := axes_coords_right B hAltB _ _ _ _ hUV hDet
  have hw : f w.1 = (0,tw) := axes_coords_transverse B _ _ _ _ _ (hAltB _) hWZ
  have hZW : B z.1 w.1 = 0 := by rw [pairing_skew B hAltB z.1 w.1,hWZ,neg_zero]
  have hz : f z.1 = (0,tz) := axes_coords_transverse B _ _ _ _ _ hZW (hAltB _)
  have hDotZero (s : Grid p) : gridDot s 0 = 0 := by simp [gridDot]
  have hF (x : G) :
      axisPairing p (f x) (f u.1) = B x u.1 ∧ axisPairing p (f x) (f v.1) = B x v.1 ∧
      axisPairing p (f x) (f w.1) = B x w.1 ∧ axisPairing p (f x) (f z.1) = B x z.1 := by
    have ht := axis_coordinates_test_transverse B _ _ _ _ x hDet
    refine ⟨?_,?_,?_,?_⟩
    · rw [hu,axisPairing_apply,hDotZero,zero_sub,pairing_skew B hAltB x u.1]
      change -gridDot (B u.1 x,B v.1 x) (1,0) = _
      simp [gridDot]
    · rw [hv,axisPairing_apply,hDotZero,zero_sub,pairing_skew B hAltB x v.1]
      change -gridDot (B u.1 x,B v.1 x) (0,1) = _
      simp [gridDot]
    · rw [hw,axisPairing_apply,hDotZero,sub_zero]
      exact ht.1
    · rw [hz,axisPairing_apply,hDotZero,sub_zero]
      exact ht.2
  apply cover_lift_coupled_planes B D hAltD u v w z hα hβ hU₁ hU₂ hV₁ hV₂
    f (axisPairing p) (1,0) (0,1) tw tz hu hv hw hz hF
  let a := LinearMap.fst (ZMod p) (ZMod p) (ZMod p)
  let b := LinearMap.snd (ZMod p) (ZMod p) (ZMod p)
  apply cover_normalized_coupled_planes hp₂ hr₂ hpo hro cop (axisPairing p) axisPairing_alt
    (1,0) (0,1) (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff]) tw tz a b hUW
  · intro s
    simp [axisPairing_apply,gridDot,a]
  · intro s
    simp [axisPairing_apply,gridDot,b]
  · intro t s
    simp [axisPairing_apply,gridDot]
  · intro t s
    simp [axisPairing_apply,gridDot]
  · simpa [axisPairing_apply,gridDot,tw] using hUW
  · simpa [axisPairing_apply,gridDot,tw] using hVW
  · intro t ht
    simpa [axisPairing_apply,gridDot,tw,tz] using crossPairing_detects B _ _ _ _ hDet t ht

theorem cover_signedQuad_coupled_rank_one_core {p r : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hpo : p % 2 = 1) (hro : r % 2 = 1) (cop : p.Coprime r)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ x,B x x = 0) (hAltD : ∀ x,D x x = 0) (u v w z : G × K)
    (hUV : B u.1 v.1 = 0) (hWZ : B w.1 z.1 = 0)
    (hUW : B u.1 w.1 ≠ 0) (hVW : B v.1 w.1 ≠ 0)
    (hLeft : ∀ x, B v.1 x * B u.1 w.1 = B v.1 w.1 * B u.1 x)
    (hRight : ∀ x, B x z.1 * B u.1 w.1 = B u.1 z.1 * B x w.1)
    (hα : D u.2 v.2 ≠ 0) (hβ : D w.2 z.2 ≠ 0)
    (hU₁ : D u.2 w.2 = 0) (hU₂ : D u.2 z.2 = 0)
    (hV₁ : D v.2 w.2 = 0) (hV₂ : D v.2 z.2 = 0) :
    HasCover (directionStep (productPairing B D) (signedQuad u v w z))
      (active (productPairing B D) (signedQuad u v w z)) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact r.Prime := ⟨hr⟩
  have hp₂ : 2 < p := by have := hp.two_le; omega
  have hr₂ : 2 < r := by have := hr.two_le; omega
  let sw := B u.1 w.1
  let sz := B u.1 z.1
  let tv := B v.1 w.1 / sw
  let f := (scaledReading (B.flip w.1) sw).prod (B u.1)
  have hv0 : tv ≠ 0 := div_ne_zero hVW hUW
  have hZW : B z.1 w.1 = 0 := by rw [pairing_skew B hAltB z.1 w.1,hWZ,neg_zero]
  have hu : f u.1 = (1,0) := by simp [f,scaledReading,sw,hUW,hAltB]
  have hv : f v.1 = (tv,0) := by simp [f,scaledReading,tv,hUV]
  have hw : f w.1 = (0,sw) := by simp [f,scaledReading,sw,hAltB]
  have hz : f z.1 = (0,sz) := by simp [f,scaledReading,sz,hZW]
  have hLeftEval (x : G) : B v.1 x = B u.1 x * tv := by
    change B v.1 x = B u.1 x * (B v.1 w.1 / B u.1 w.1)
    exact ((eq_div_iff hUW).mpr (hLeft x)).trans (by rw [mul_comm (B v.1 w.1),mul_div_assoc])
  have hRightEval (x : G) : B x z.1 = B x w.1 / sw * sz := by
    change B x z.1 = B x w.1 / B u.1 w.1 * B u.1 z.1
    exact ((eq_div_iff hUW).mpr (hRight x)).trans (by rw [div_mul_eq_mul_div,mul_comm (B u.1 z.1)])
  have hF (x : G) :
      detPairing p (f x) (f u.1) = B x u.1 ∧ detPairing p (f x) (f v.1) = B x v.1 ∧
      detPairing p (f x) (f w.1) = B x w.1 ∧ detPairing p (f x) (f z.1) = B x z.1 := by
    refine ⟨?_,?_,?_,?_⟩
    · rw [hu,detPairing_apply,pairing_skew B hAltB x u.1]
      simp [f]
    · rw [hv,detPairing_apply,pairing_skew B hAltB x v.1,hLeftEval x]
      simp [f]
    · rw [hw,detPairing_apply]
      change (B x w.1 / sw) * sw - B u.1 x * 0 = B x w.1
      rw [mul_zero,sub_zero]
      exact div_mul_cancel₀ _ hUW
    · rw [hz,detPairing_apply,hRightEval x]
      simp [f,scaledReading]
  apply cover_lift_coupled_planes B D hAltD u v w z hα hβ hU₁ hU₂ hV₁ hV₂
    f (detPairing p) 1 tv sw sz hu hv hw hz hF
  let a : ZMod p →ₗ[ZMod p] ZMod p := LinearMap.id
  let b : ZMod p →ₗ[ZMod p] ZMod p := tv • LinearMap.id
  apply cover_normalized_coupled_planes hp₂ hr₂ hpo hro cop (detPairing p) detPairing_alt
    1 tv one_ne_zero hv0 sw sz a b hUW
  · intro s
    simp [detPairing_apply,a]
  · intro s
    simp [detPairing_apply,b,mul_comm]
  · intro t s
    simp [detPairing_apply]
  · intro t s
    simp [detPairing_apply]
  · simpa [detPairing_apply,sw] using hUW
  · simpa [detPairing_apply] using mul_ne_zero hv0 hUW
  · intro t ht
    exact Or.inl (by simpa [detPairing_apply] using mul_ne_zero ht hUW)

end NonorthogonalSums

#print axioms NonorthogonalSums.cover_signedQuad_coupled_full_rank
#print axioms NonorthogonalSums.cover_signedQuad_coupled_rank_one_core
