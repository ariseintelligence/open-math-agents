import TwoAxisFourDirections

namespace NonorthogonalSums

variable {G K C I : Type*} [AddCommGroup G] [AddCommGroup K] [AddCommGroup C] [AddCommGroup I]

/-- On the zero fiber the extra direction detects only when the retained
direction already detects. On the other fibers, at least one detects
and translating by it preserves the choice. -/
private theorem cover_adjoin_of_invariant (P : Pairing G C) (φ : G →+ I)
    (u v : G) (T : Set G) (hu : u ∈ T) (hUU : P u u = 0) (hVU : P v u = 0)
    (hInvariant : ∀ q ∈ adjoinSigned v T,φ q = 0)
    (hBoth : ∀ x,P x u = 0 → (P x v = 0 ↔ φ x = 0))
    (hCover : HasCover (directionStep P T) (active P T)) :
    HasCover (directionStep P (adjoinSigned v T)) (active P (adjoinSigned v T)) := by
  let Q := adjoinSigned v T
  let A : Set G := {x | φ x ≠ 0 ∧ P x u ≠ 0}
  let B : Set G := {x | φ x ≠ 0 ∧ P x u = 0}
  let R : Set G := {x | φ x = 0 ∧ x ∈ active P T}
  have hφU := hInvariant u (Or.inl hu)
  have hφV := hInvariant v (Or.inr (Or.inl rfl))
  have hA : HasCover (directionStep P Q) A := by
    refine ⟨fun x => x + u, ?_,fun _ _ _ _ h => add_right_cancel h, ?_⟩
    · rintro x ⟨hφx,hUx⟩
      exact ⟨by simpa [hφU],by simpa only [map_add,AddMonoidHom.add_apply,hUU,add_zero]⟩
    · rintro x ⟨_,hx⟩
      exact ⟨u,Or.inl hu,hx,rfl⟩
  have hB : HasCover (directionStep P Q) B := by
    refine ⟨fun x => x + v, ?_,fun _ _ _ _ h => add_right_cancel h, ?_⟩
    · rintro x ⟨hφx,hUx⟩
      exact ⟨by simpa [hφV],by simpa only [map_add,AddMonoidHom.add_apply,hVU,add_zero]⟩
    · rintro x ⟨hφx,hUx⟩
      exact ⟨v,Or.inr (Or.inl rfl),fun h => hφx ((hBoth x hUx).mp h),rfl⟩
  have hR : HasCover (directionStep P Q) R := by
    obtain ⟨f,hMap,hInj,hStep⟩ := hCover
    refine ⟨f,?_,fun _ hx _ hy hf => hInj hx.2 hy.2 hf,?_⟩
    · rintro x ⟨hx,hAct⟩
      refine ⟨?_,hMap hAct⟩
      obtain ⟨q,hq,_,he⟩ := hStep x hAct
      rw [he,map_add,hx,hInvariant q (Or.inl hq),add_zero]
    · rintro x ⟨_,hx⟩
      obtain ⟨q,hq,hB,he⟩ := hStep x hx
      exact ⟨q,Or.inl hq,hB,he⟩
  have hAB : Disjoint A B := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨_,hn⟩ ⟨_,hz⟩
    exact hn hz
  have hABR : Disjoint (A ∪ B) R := by
    apply Set.disjoint_left.mpr
    rintro _ (⟨hn,_⟩ | ⟨hn,_⟩) ⟨hz,_⟩ <;> exact hn hz
  have hUnion := (hA.union hB hAB).union hR hABR
  have hSet : (A ∪ B) ∪ R = active P Q := by
    ext x
    constructor
    · intro hx
      obtain ⟨f,_,_,step⟩ := hUnion
      obtain ⟨q,hq,he,_⟩ := step x hx
      exact ⟨q,hq,he⟩
    · intro hx
      by_cases hi : φ x = 0
      · right
        refine ⟨hi,?_⟩
        obtain ⟨q,hq,hTest⟩ := hx
        rcases hq with hq | rfl | rfl
        · exact ⟨q,hq,hTest⟩
        · exact ⟨u,hu,fun h => hTest ((hBoth x h).mpr hi)⟩
        · exact ⟨u,hu,fun h => hTest (by rw [map_neg,(hBoth x h).mpr hi,neg_zero])⟩
      · by_cases hu' : P x u = 0
        · exact Or.inl (Or.inr ⟨hi,hu'⟩)
        · exact Or.inl (Or.inl ⟨hi,hu'⟩)
  rw [← hSet]
  exact hUnion

private def dependentProfile {p r : ℕ} (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (u v : G × K) (c : ZMod p) : G × K →+ (ZMod r × ZMod r) × ZMod p where
  toFun x := ((D x.2 u.2,D x.2 v.2),B x.1 v.1 - c * B x.1 u.1)
  map_zero' := by simp
  map_add' x y := by
    apply Prod.ext
    · exact Prod.ext (map_add (D.flip u.2) x.2 y.2) (map_add (D.flip v.2) x.2 y.2)
    · change B (x.1 + y.1) v.1 - c * B (x.1 + y.1) u.1 =
        (B x.1 v.1 - c * B x.1 u.1) + (B y.1 v.1 - c * B y.1 u.1)
      simp only [map_add,AddMonoidHom.add_apply]
      ring

/-- A dependent cross pairing lets one remove one direction on the zero
fiber and cover every other fiber by translations along the isotropic pair. -/
theorem cover_signedQuad_dependent_cross {p r : ℕ} [Fact p.Prime] [Finite G] [Finite K]
    (hp : p.Prime) (hr : r.Prime) (hpo : p % 2 = 1) (hro : r % 2 = 1) (cop : p.Coprime r)
    (hG : ∀ x : G,p • x = 0) (hK : ∀ y : K,r • y = 0)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ x,B x x = 0) (hAltD : ∀ x,D x x = 0)
    (u v w z : G × K)
    (huv : B u.1 v.1 = 0) (huw : B u.1 w.1 ≠ 0)
    (hDet : crossPairingDet B u.1 v.1 w.1 z.1 = 0)
    (hDuv : D u.2 v.2 = 0) (hDuw : D u.2 w.2 = 0) (hDuz : D u.2 z.2 = 0)
    (hDvw : D v.2 w.2 = 0) (hDvz : D v.2 z.2 = 0) :
    HasCover (directionStep (productPairing B D) (signedQuad u v w z))
      (active (productPairing B D) (signedQuad u v w z)) := by
  let P := productPairing B D
  let T := signedTriple u w z
  have hSet : signedQuad u v w z = adjoinSigned v T := by
    ext q
    change ((((q ∈ (∅ : Set (G × K)) ∨ q = z ∨ q = -z) ∨ q = w ∨ q = -w) ∨
      q = v ∨ q = -v) ∨ q = u ∨ q = -u) ↔
      ((((q ∈ (∅ : Set (G × K)) ∨ q = z ∨ q = -z) ∨ q = w ∨ q = -w) ∨
        q = u ∨ q = -u) ∨ q = v ∨ q = -v)
    tauto
  rw [hSet]
  let factor := B v.1 w.1 / B u.1 w.1
  let φ := dependentProfile B D u v factor
  have hRelW : B v.1 w.1 = factor * B u.1 w.1 := (div_mul_cancel₀ _ huw).symm
  have hCross : B u.1 w.1 * B v.1 z.1 = B u.1 z.1 * B v.1 w.1 := sub_eq_zero.mp hDet
  have hRelZ : B v.1 z.1 = factor * B u.1 z.1 := calc
    _ = (B v.1 z.1 * B u.1 w.1) / B u.1 w.1 := (mul_div_cancel_right₀ _ huw).symm
    _ = (B u.1 z.1 * B v.1 w.1) / B u.1 w.1 := by rw [mul_comm (B v.1 z.1),hCross]
    _ = factor * B u.1 z.1 := by simp only [factor,div_eq_mul_inv]; ring
  have hvu : B v.1 u.1 = 0 := by rw [pairing_skew B hAltB v.1 u.1,huv,neg_zero]
  have hDvu : D v.2 u.2 = 0 := by rw [pairing_skew D hAltD v.2 u.2,hDuv,neg_zero]
  have hφU : φ u = 0 := by simp [φ,dependentProfile,hAltB,hAltD,huv,hDuv]
  have hφV : φ v = 0 := by simp [φ,dependentProfile,hAltB,hAltD,hvu,hDvu]
  have hφW : φ w = 0 := by
    change ((D w.2 u.2,D w.2 v.2),B w.1 v.1 - factor * B w.1 u.1) = _
    rw [pairing_skew D hAltD w.2 u.2,pairing_skew D hAltD w.2 v.2,
      pairing_skew B hAltB w.1 u.1,pairing_skew B hAltB w.1 v.1,hDuw,hDvw,hRelW]
    simp
  have hφZ : φ z = 0 := by
    change ((D z.2 u.2,D z.2 v.2),B z.1 v.1 - factor * B z.1 u.1) = _
    rw [pairing_skew D hAltD z.2 u.2,pairing_skew D hAltD z.2 v.2,
      pairing_skew B hAltB z.1 u.1,pairing_skew B hAltB z.1 v.1,hDuz,hDvz,hRelZ]
    simp
  refine cover_adjoin_of_invariant P φ u v T (Or.inr (Or.inl rfl))
    (Prod.ext (hAltB _) (hAltD _)) (Prod.ext hvu hDvu) ?_ ?_
    (cover_product_signedTriple hp hr hpo hro cop hG hK B D hAltB hAltD u w z)
  · rintro _ ((((h | rfl | rfl) | rfl | rfl) | rfl | rfl) | rfl | rfl)
    · exact h.elim
    · exact hφZ
    · rw [map_neg,hφZ,neg_zero]
    · exact hφW
    · rw [map_neg,hφW,neg_zero]
    · exact hφU
    · rw [map_neg,hφU,neg_zero]
    · exact hφV
    · rw [map_neg,hφV,neg_zero]
  · intro x h
    have hp₀ : B x.1 u.1 = 0 := congrArg Prod.fst h
    have hr₀ : D x.2 u.2 = 0 := congrArg Prod.snd h
    change (B x.1 v.1,D x.2 v.2) = 0 ↔
      ((D x.2 u.2,D x.2 v.2),B x.1 v.1 - factor * B x.1 u.1) = 0
    simp [Prod.ext_iff,hp₀,hr₀,and_comm]

end NonorthogonalSums

#print axioms NonorthogonalSums.cover_signedQuad_dependent_cross
