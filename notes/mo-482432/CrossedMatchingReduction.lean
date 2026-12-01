import CrossedMatchings
import IsotropicCrossCovers

namespace NonorthogonalSums

variable {p r : ℕ} {G K : Type*} [AddCommGroup G] [AddCommGroup K]

private def firstCoordinates (a b δ : ZMod p) : CrossedGrid p r →+ Grid p × Grid p where
  toFun x := ((x.1.1.1,x.1.2.1),(a * x.2.1.1 + δ * x.1.2.1,b * x.2.2.1))
  map_zero' := by simp
  map_add' x y := by
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · change a * (x.2.1.1 + y.2.1.1) + δ * (x.1.2.1 + y.1.2.1) =
          a * x.2.1.1 + δ * x.1.2.1 + (a * y.2.1.1 + δ * y.1.2.1)
        ring
      · exact mul_add _ _ _

private def crossedCoordinates (p r : ℕ) : CrossedGrid p r →+ Grid r × Grid r where
  toFun x := ((x.1.1.2,x.1.2.2),(x.2.2.2,x.2.1.2))
  map_zero' := rfl
  map_add' _ _ := rfl

private def crossedModelPairing (a b δ : ZMod p) : Pairing (CrossedGrid p r) (ZMod p × ZMod r) :=
  pullPairing (productPairing (axisPairing p) (axisPairing r))
    ((firstCoordinates a b δ).prod (crossedCoordinates p r))

private abbrev crossU : CrossedGrid p r := (crossAxis₁,0)
private abbrev crossV : CrossedGrid p r := (crossAxis₂,0)
private abbrev crossW : CrossedGrid p r := (0,crossAxis₁)
private abbrev crossZ : CrossedGrid p r := (0,crossAxis₂)

private theorem crossedModel_u (a b δ : ZMod p) (x : CrossedGrid p r) :
    crossedModelPairing a b δ x crossU = (-(a*x.2.1.1+δ*x.1.2.1),-x.2.2.2) := by
  change (axisPairing p (firstCoordinates a b δ x) (firstCoordinates a b δ crossU),
    axisPairing r (crossedCoordinates p r x) (crossedCoordinates p r crossU)) = _
  simp [axisPairing_apply,firstCoordinates,crossedCoordinates,gridDot,crossAxis₁]

private theorem crossedModel_v (a b δ : ZMod p) (x : CrossedGrid p r) :
    crossedModelPairing a b δ x crossV = (δ*x.1.1.1-b*x.2.2.1,-x.2.1.2) := by
  change (axisPairing p (firstCoordinates a b δ x) (firstCoordinates a b δ crossV),
    axisPairing r (crossedCoordinates p r x) (crossedCoordinates p r crossV)) = _
  simp [axisPairing_apply,firstCoordinates,crossedCoordinates,gridDot,crossAxis₂,mul_comm]

private theorem crossedModel_w (a b δ : ZMod p) (x : CrossedGrid p r) :
    crossedModelPairing a b δ x crossW = (a*x.1.1.1,x.1.2.2) := by
  change (axisPairing p (firstCoordinates a b δ x) (firstCoordinates a b δ crossW),
    axisPairing r (crossedCoordinates p r x) (crossedCoordinates p r crossW)) = _
  simp [axisPairing_apply,firstCoordinates,crossedCoordinates,gridDot,crossAxis₁,mul_comm]

private theorem crossedModel_z (a b δ : ZMod p) (x : CrossedGrid p r) :
    crossedModelPairing a b δ x crossZ = (b*x.1.2.1,x.1.1.2) := by
  change (axisPairing p (firstCoordinates a b δ x) (firstCoordinates a b δ crossZ),
    axisPairing r (crossedCoordinates p r x) (crossedCoordinates p r crossZ)) = _
  simp [axisPairing_apply,firstCoordinates,crossedCoordinates,gridDot,crossAxis₂,mul_comm]

private theorem cross_active_subset (a b δ : ZMod p) :
    active (@crossedModelPairing p r a b δ) (signedQuad crossU crossV crossW crossZ) ⊆ {x | x ≠ 0} := by
  rintro x ⟨q,_,h⟩ hx
  exact h (by rw [hx,map_zero,AddMonoidHom.zero_apply])

private theorem cross_graph_to_model [Fact p.Prime] {a b δ : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0)
    {x y : CrossedGrid p r} (h : crossedMatchStep x y) :
    directionStep (crossedModelPairing a b δ) (signedQuad crossU crossV crossW crossZ) x y := by
  have step (u : CrossedGrid p r) (hu : u ∈ signedQuad crossU crossV crossW crossZ)
      (hd : crossedModelPairing a b δ x u ≠ 0) (hm : signedShift u x y) :
      directionStep (crossedModelPairing a b δ) (signedQuad crossU crossV crossW crossZ) x y := by
    rcases hm with h | h
    · exact ⟨u,hu,hd,h⟩
    · have hNeg := adjoinSigned_neg (crossU : CrossedGrid p r) (signedTriple crossV crossW crossZ)
        (signedTriple_neg crossV crossW crossZ)
      exact ⟨-u,hNeg u hu,
        by simpa only [map_neg,neg_ne_zero] using hd,h.trans (sub_eq_add_neg _ _)⟩
  have test {k e : ZMod p} {f : ZMod r} (hk : k ≠ 0) (h : e ≠ 0 ∨ f ≠ 0) : (k*e,f) ≠ 0 :=
    fun he => h.elim (fun h1 => mul_ne_zero hk h1 (congrArg Prod.fst he)) (fun h2 => h2 (congrArg Prod.snd he))
  rcases h with ⟨h0,h,hm⟩ | ⟨h0,h,hm⟩ | ⟨h,hm⟩ | ⟨h,hm⟩
  · exact step crossU (Or.inr (Or.inl rfl))
      (by rw [crossedModel_u,h0,mul_zero,add_zero]; simpa using test ha h) hm
  · exact step crossV (Or.inl (Or.inr (Or.inl rfl)))
      (by rw [crossedModel_v,h0,mul_zero,zero_sub]; simpa using test hb h) hm
  · exact step crossW (Or.inl (Or.inl (Or.inr (Or.inl rfl)))) (by rw [crossedModel_w]; exact test ha h) hm
  · exact step crossZ (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl rfl))))) (by rw [crossedModel_z]; exact test hb h) hm

private theorem crossed_model_cover [Fact p.Prime] [NeZero r] [NeZero (p*r)]
    (cop : p.Coprime r) (hp : 2 < p) (hr : 0 < r) (hpo : p % 2 = 1) (hro : r % 2 = 1)
    (σ : (r : ZMod p) ≠ 0) (a b δ : ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) :
    HasCover (directionStep (@crossedModelPairing p r a b δ) (signedQuad crossU crossV crossW crossZ))
      (active (@crossedModelPairing p r a b δ) (signedQuad crossU crossV crossW crossZ)) := by
  have h := (cover_crossed_matchings cop hp hr hpo hro σ).mono_rel (fun _ _ h => cross_graph_to_model (δ := δ) ha hb h)
  have hSet : active (@crossedModelPairing p r a b δ) (signedQuad crossU crossV crossW crossZ) = {x | x ≠ 0} := by
    refine le_antisymm (cross_active_subset a b δ) ?_
    intro x hx
    obtain ⟨f,_,_,hf⟩ := h
    obtain ⟨q,hq,hTest,_⟩ := hf x hx
    exact ⟨q,hq,hTest⟩
  rwa [hSet]

private def divideHom {A : Type*} [AddCommGroup A] {n : ℕ} [Fact n.Prime]
    (f : A →+ ZMod n) (a : ZMod n) : A →+ ZMod n where
  toFun x := f x / a
  map_zero' := by simp
  map_add' x y := by simp [add_div]

private def scaleHom {n : ℕ} (a : ZMod n) : ZMod n →+ ZMod n where
  toFun x := a*x
  map_zero' := mul_zero _
  map_add' _ _ := mul_add _ _ _

private def crossedProjection [Fact p.Prime] [Fact r.Prime]
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (u v w z : G × K) : G × K →+ CrossedGrid p r :=
  let readP (f : G →+ ZMod p) a := divideHom f a |>.comp (AddMonoidHom.fst G K)
  let readR (f : K →+ ZMod r) a := divideHom f a |>.comp (AddMonoidHom.snd G K)
  let a := B u.1 w.1
  let b := B v.1 z.1
  let c := D u.2 z.2
  let d := D v.2 w.2
  let δ := scaleHom (B u.1 v.1)
  let t₁ := readP (B.flip w.1) a
  let t₂ := readP (B.flip z.1) b
  let s₁ := divideHom ((B u.1).comp (AddMonoidHom.fst G K) - δ.comp t₂) a
  let s₂ := divideHom ((B v.1).comp (AddMonoidHom.fst G K) + δ.comp t₁) b
  ((t₁.prod (readR (D.flip z.2) c)).prod (t₂.prod (readR (D.flip w.2) d))).prod
    ((s₁.prod (readR (D v.2) d)).prod (s₂.prod (readR (D u.2) c)))

/-- The crossed perfect matchings admit a cover with any additional
first-prime pairing between the two axis directions. -/
theorem cover_signedQuad_crossed_matchings
    (hp : p.Prime) (hr : r.Prime) (hpo : p % 2 = 1) (hro : r % 2 = 1) (cop : p.Coprime r)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ x,B x x = 0) (hAltD : ∀ y,D y y = 0)
    (u v w z : G × K)
    (ha : B u.1 w.1 ≠ 0) (hb : B v.1 z.1 ≠ 0)
    (hc : D u.2 z.2 ≠ 0) (hd : D v.2 w.2 ≠ 0)
    (hBuz : B u.1 z.1 = 0)
    (hBvw : B v.1 w.1 = 0) (hBwz : B w.1 z.1 = 0)
    (hDuv : D u.2 v.2 = 0) (hDuw : D u.2 w.2 = 0)
    (hDvz : D v.2 z.2 = 0) (hDwz : D w.2 z.2 = 0) :
    HasCover (directionStep (productPairing B D) (signedQuad u v w z))
      (active (productPairing B D) (signedQuad u v w z)) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact r.Prime := ⟨hr⟩
  let : NeZero (p*r) := ⟨mul_ne_zero hp.ne_zero hr.ne_zero⟩
  let f := crossedProjection B D u v w z
  let P := productPairing B D
  let E := @crossedModelPairing p r (B u.1 w.1) (B v.1 z.1) (B u.1 v.1)
  have hBvu : B v.1 u.1 = -B u.1 v.1 := pairing_skew B hAltB _ _
  have hBzw : B z.1 w.1 = 0 := by rw [pairing_skew B hAltB z.1 w.1,hBwz,neg_zero]
  have hDvu : D v.2 u.2 = 0 := by rw [pairing_skew D hAltD v.2 u.2,hDuv,neg_zero]
  have hDzw : D z.2 w.2 = 0 := by rw [pairing_skew D hAltD z.2 w.2,hDwz,neg_zero]
  have hu : f u = crossU := by
    simp [f,crossedProjection,divideHom,scaleHom,ha,hc,hBuz,hDuw,hAltB,hAltD,hBvu,hDvu,crossAxis₁]
  have hv : f v = crossV := by
    simp [f,crossedProjection,divideHom,scaleHom,hb,hd,hBvw,hDvz,hAltB,hAltD,hDuv,crossAxis₂]
  have hw : f w = crossW := by
    simp [f,crossedProjection,divideHom,scaleHom,ha,hd,hBwz,hDwz,hAltB,hAltD,hBvw,hDuw,crossAxis₁]
  have hz : f z = crossZ := by
    simp [f,crossedProjection,divideHom,scaleHom,hb,hc,hBzw,hDzw,hAltB,hAltD,hBuz,hDvz,crossAxis₂]
  have tu (x : G × K) : P x u = 0 ↔ E (f x) (f u) = 0 := by
    rw [hu]
    change (B x.1 u.1,D x.2 u.2) = 0 ↔ E (f x) crossU = 0
    dsimp only [E]
    rw [crossedModel_u,pairing_skew B hAltB x.1 u.1,pairing_skew D hAltD x.2 u.2]
    let off := B u.1 v.1 * (B x.1 z.1 / B v.1 z.1)
    change (-B u.1 x.1,-D u.2 x.2) = 0 ↔
      (-(B u.1 w.1 * ((B u.1 x.1-off) / B u.1 w.1) + off),-(D u.2 x.2 / D u.2 z.2)) = 0
    rw [mul_comm (B u.1 w.1),div_mul_cancel₀ _ ha,sub_add_cancel]
    simp [Prod.ext_iff,div_eq_zero_iff,hc]
  have tv (x : G × K) : P x v = 0 ↔ E (f x) (f v) = 0 := by
    rw [hv]
    change (B x.1 v.1,D x.2 v.2) = 0 ↔ E (f x) crossV = 0
    dsimp only [E]
    rw [crossedModel_v,pairing_skew B hAltB x.1 v.1,pairing_skew D hAltD x.2 v.2]
    let off := B u.1 v.1 * (B x.1 w.1 / B u.1 w.1)
    change (-B v.1 x.1,-D v.2 x.2) = 0 ↔
      (off - B v.1 z.1 * ((B v.1 x.1+off) / B v.1 z.1),-(D v.2 x.2 / D v.2 w.2)) = 0
    rw [mul_comm (B v.1 z.1),div_mul_cancel₀ _ hb,
      show off - (B v.1 x.1 + off) = -B v.1 x.1 by ring]
    simp [Prod.ext_iff,div_eq_zero_iff,hd]
  have tw (x : G × K) : P x w = 0 ↔ E (f x) (f w) = 0 := by
    rw [hw]
    change (B x.1 w.1,D x.2 w.2) = 0 ↔ E (f x) crossW = 0
    dsimp only [E]
    rw [crossedModel_w]
    change (B x.1 w.1,D x.2 w.2) = 0 ↔
      (B u.1 w.1 * (B x.1 w.1 / B u.1 w.1),D x.2 w.2 / D v.2 w.2) = 0
    rw [mul_comm (B u.1 w.1),div_mul_cancel₀ _ ha]
    simp [Prod.ext_iff,div_eq_zero_iff,hd]
  have tz (x : G × K) : P x z = 0 ↔ E (f x) (f z) = 0 := by
    rw [hz]
    change (B x.1 z.1,D x.2 z.2) = 0 ↔ E (f x) crossZ = 0
    dsimp only [E]
    rw [crossedModel_z]
    change (B x.1 z.1,D x.2 z.2) = 0 ↔
      (B v.1 z.1 * (B x.1 z.1 / B v.1 z.1),D x.2 z.2 / D u.2 z.2) = 0
    rw [mul_comm (B v.1 z.1),div_mul_cancel₀ _ hb]
    simp [Prod.ext_iff,div_eq_zero_iff,hc]
  apply cover_lift_on_directions f P E
  · rintro x _ ((((h | rfl | rfl) | rfl | rfl) | rfl | rfl) | rfl | rfl)
    · exact h.elim
    · exact tz x
    · simpa only [map_neg,neg_eq_zero] using tz x
    · exact tw x
    · simpa only [map_neg,neg_eq_zero] using tw x
    · exact tv x
    · simpa only [map_neg,neg_eq_zero] using tv x
    · exact tu x
    · simpa only [map_neg,neg_eq_zero] using tu x
  · have hp₂ : 2 < p := by have := hp.two_le; omega
    have hσ : (r : ZMod p) ≠ 0 :=
      ((ZMod.isUnit_iff_coprime r p).mpr cop.symm).ne_zero
    change HasCover (directionStep E (f '' adjoinSigned u (adjoinSigned v (adjoinSigned w
      (adjoinSigned z ∅))))) (active E (f '' adjoinSigned u (adjoinSigned v (adjoinSigned w
      (adjoinSigned z ∅)))))
    rw [image_adjoinSigned,image_adjoinSigned,image_adjoinSigned,image_adjoinSigned,
      Set.image_empty,hu,hv,hw,hz]
    exact crossed_model_cover cop hp₂ hr.pos hpo hro hσ _ _ _ ha hb

open OMA.S_mo_482432

set_option maxHeartbeats 800000 in
/-- The exact four-direction bound for the crossed perfect matchings,
including an arbitrary first-prime pairing between the axis directions. -/
theorem mo_482432_four_crossed_matchings {p r n : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hpo : p % 2 = 1) (hro : r % 2 = 1) (cop : p.Coprime r)
    (P Q : Finset (Vec (p*r) n)) (u v w z : Vec (p*r) n) (hQ : Q = {u,v,w,z})
    (ha : (ZMod.chineseRemainder cop (pairing u w)).1 ≠ 0)
    (hb : (ZMod.chineseRemainder cop (pairing v z)).1 ≠ 0)
    (hc : (ZMod.chineseRemainder cop (pairing u z)).2 ≠ 0)
    (hd : (ZMod.chineseRemainder cop (pairing v w)).2 ≠ 0)
    (hBuz : (ZMod.chineseRemainder cop (pairing u z)).1 = 0)
    (hBvw : (ZMod.chineseRemainder cop (pairing v w)).1 = 0)
    (hBwz : (ZMod.chineseRemainder cop (pairing w z)).1 = 0)
    (hDuv : (ZMod.chineseRemainder cop (pairing u v)).2 = 0)
    (hDuw : (ZMod.chineseRemainder cop (pairing u w)).2 = 0)
    (hDvz : (ZMod.chineseRemainder cop (pairing v z)).2 = 0)
    (hDwz : (ZMod.chineseRemainder cop (pairing w z)).2 = 0)
    (detects : ∀ x ∈ P, ∃ q ∈ Q,pairing x q ≠ 0) :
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
    congrArg (fun z : ZMod p × ZMod r => z.1) (hPair x y)
  have hSecond (x y : Vec (p*r) n) :
      (ZMod.chineseRemainder cop (pairing x y)).2 = D (f x).2 (f y).2 :=
    congrArg (fun z : ZMod p × ZMod r => z.2) (hPair x y)
  apply matrix_values_bound_of_cover P Q A (fun q => by rw [hQ]; exact mem_signedQuad_iff) ?_ detects
  refine cover_via_zero_equiv e (productPairing B D) matrixPairing A ?_ ?_
  · intro x y
    have he : ZMod.chineseRemainder cop (matrixPairing (e x) (e y)) = productPairing B D x y := by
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
    simp only [hFirst,hSecond] at ha hb hc hd hBuz hBvw hBwz hDuv hDuw hDvz hDwz
    exact cover_signedQuad_crossed_matchings hp hr hpo hro cop B D matrixPairing_alt matrixPairing_alt
      (f u) (f v) (f w) (f z) ha hb hc hd hBuz hBvw hBwz hDuv hDuw hDvz hDwz

end NonorthogonalSums

#print axioms NonorthogonalSums.cover_signedQuad_crossed_matchings
#print axioms NonorthogonalSums.mo_482432_four_crossed_matchings
