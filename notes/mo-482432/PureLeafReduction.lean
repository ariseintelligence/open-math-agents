import ExtraTransverseGrid
import SingleEdgeIsotropicFamily
import FiveDirectionLeaf

namespace NonorthogonalSums

universe u v

variable {G : Type u} {K : Type v} [AddCommGroup G] [AddCommGroup K]

def adjoinOptionalSigned {W : Type*} [AddCommGroup W] (w : Option W) (T : Set W) : Set W :=
  w.elim T (fun q => adjoinSigned q T)
private theorem adjoinSigned_optional_comm {W : Type*} [AddCommGroup W]
    (u : W) (w : Option W) (T : Set W) :
    adjoinSigned u (adjoinOptionalSigned w T) = adjoinOptionalSigned w (adjoinSigned u T) := by
  cases w with
  | none => rfl
  | some q =>
    ext x
    change (x ∈ T ∨ x = q ∨ x = -q) ∨ x = u ∨ x = -u ↔
      (x ∈ T ∨ x = u ∨ x = -u) ∨ x = q ∨ x = -q
    tauto
theorem preimage_signed_family_equiv {J W : Type*} [AddCommGroup J] [AddCommGroup W]
    (e : J ≃+ W) (X Y : Set W) :
    e ⁻¹' adjoinSignedFamily X Y = adjoinSignedFamily (e ⁻¹' X) (e ⁻¹' Y) := by
  ext x
  constructor
  · rintro (h | h | ⟨q,hq,he⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr ⟨e.symm q,?_ ,?_⟩)
      · change e (e.symm q) ∈ X
        rw [e.apply_symm_apply]
        exact hq
      · apply e.injective
        rw [map_neg,e.apply_symm_apply]
        exact he
  · rintro (h | h | ⟨q,hq,rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨e q,hq,(map_neg e q).symm⟩)
set_option maxHeartbeats 2000000 in
/-- The additional directions may use either sign of the principal transverse
level. Equal second pairings on opposite sides are allowed when they vanish. -/
theorem cover_product_pure_leaf_two_sided_family_preserving [Finite G] [Finite K] {p r : ℕ}
    (hp : p.Prime) (hpOdd : p % 2 = 1) (hG : ∀ x : G,p • x = 0)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ x,B x x = 0) (hAltD : ∀ x,D x x = 0)
    (u : G) (v : G × K) (T : Set (G × K)) (negT : ∀ q ∈ T,-q ∈ T)
    (hPair : B u v.1 ≠ 0) (hLeaf : ∀ q ∈ T,B q.1 u = 0)
    (W : Set (G × K))
    (hExtra : ∀ q ∈ W,B u q.1 ≠ 0)
    (compatible : ∀ q ∈ W, (B u q.1 = B u v.1 ∨ B u q.1 = -(B u v.1)) → B q.1 v.1 = 0 ∨ D q.2 v.2 ≠ 0)
    (compatibleReads : ∀ a ∈ W, ∀ b ∈ W, B u a.1 = B u v.1 → B u b.1 = -(B u v.1) →
      D a.2 v.2 = D b.2 v.2 → D a.2 v.2 = 0)
    (hDistinct : Set.InjOn (fun q : G × K => B u q.1) W)
    (rest : ∀ (L : AddSubgroup G) (f : (G × K) →+ (L × K)),
      (∀ q, (f q).2 = q.2) →
      (∀ q ∈ T,∀ z ∈ T, B (f q).1.1 (f z).1.1 = B q.1 z.1) →
      HasCover (directionStep (productPairing (pullPairing B L.subtype) D) (f '' T))
        (active (productPairing (pullPairing B L.subtype) D) (f '' T))) :
    HasCover (directionStep (productPairing B D) (adjoinSignedFamily W (adjoinSigned (u,0) (adjoinSigned v T))))
      (active (productPairing B D) (adjoinSignedFamily W (adjoinSigned (u,0) (adjoinSigned v T)))) := by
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
    apply rest L F (fun q => rfl)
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
  have middle (x : ZMod p) (h : L × K) (q : Grid p × (L × K)) (hq : q ∈ T') :
      P' ((x,0),h) q = R h q.2 := by
    rw [hP]
    simp [hLane q hq,R,productPairing_apply]
  have zeroU (x : ZMod p) (h : L × K) : P' ((x,0),h) U = 0 := by rw [hP]; simp [U]
  have testU (x y : ZMod p) (h : L × K) (hn : y ≠ 0) : P' ((x,y),h) U ≠ 0 := by
    intro hz
    rw [hP] at hz
    have hzero : φ (-y) = 0 := by simpa [U] using congrArg Prod.fst hz
    exact hn (neg_eq_zero.mp (hφ (by simpa only [map_zero] using hzero)))
  have testV (h : L × K) : (∀ x,P' ((x,0),h) V ≠ 0) ∨
      ∃ a,∀ x,P' ((x,0),h) V = 0 ↔ x = a := by
    by_cases hz : D h.2 v.2 = 0
    · right
      refine ⟨0,fun x => ?_⟩
      rw [hProbe]
      constructor
      · intro he
        exact hφ ((congrArg Prod.fst he).trans (map_zero φ).symm)
      · rintro rfl
        rw [map_zero,hz]
        rfl
    · left
      intro x hq
      rw [hProbe] at hq
      exact hz (congrArg Prod.snd hq)
  have hColumn (x : Grid p × (L × K)) : (P' U x).1 = φ x.1.2 := by
    rw [hP]
    simp [U]
  have hValue (x : Grid p × (L × K)) : B u (E x).1 = φ x.1.2 := by
    calc
      _ = (P' U x).1 := by
        change B u (E x).1 = B (E U).1 (E x).1
        rw [hE₁]
      _ = _ := hColumn x
  have hAxisValue : B u v.1 = φ (1 : ZMod p) := by
    simpa only [hE₂] using hValue V
  have hOuter (x : Grid p × (L × K)) (hx : x ∈ E ⁻¹' W) : x.1.2 ≠ 0 := by
    intro he
    exact hExtra (E x) hx ((hValue x).trans ((congrArg φ he).trans (map_zero φ)))
  have posValue (a : Grid p × (L × K)) (ha : a.1.2 = 1) : B u (E a).1 = B u v.1 :=
    (hValue a).trans ((congrArg φ ha).trans hAxisValue.symm)
  have negValue (a : Grid p × (L × K)) (ha : a.1.2 = -1) : B u (E a).1 = -(B u v.1) :=
    (hValue a).trans ((congrArg φ ha).trans ((map_neg φ 1).trans (congrArg Neg.neg hAxisValue.symm)))
  have vRoot (x : ZMod p) (h : L × K) (hz : P' ((x,0),h) V = 0) : x = 0 := by
    rw [hProbe] at hz
    exact hφ ((congrArg Prod.fst hz).trans (map_zero φ).symm)
  have alignedColumn (a : Grid p × (L × K)) (ha : B (E a).1 v.1 = 0) : a.1.1 = 0 := by
    have hColumnX : (P' a V).1 = φ a.1.1 := by rw [hP]; simp [V,k]
    have hMatch : (P' a V).1 = 0 := by
      change B (E a).1 (E V).1 = 0
      rwa [hE₂]
    exact hφ (hColumnX.symm.trans (hMatch.trans (map_zero φ).symm))
  have sideFits (a : Grid p × (L × K)) (ha : a ∈ E ⁻¹' W)
      (same : B u (E a).1 = B u v.1 ∨ B u (E a).1 = -(B u v.1))
      (x : ZMod p) (h offset : L × K) (hz : P' ((x,0),h) V = 0) (hOff : D offset.2 v.2 = 0) :
      (∀ z, P' ((z,0),h+a.2+offset) V ≠ 0) ∨
      (∀ z, P' ((z,0),h+a.2+offset) V = 0 ↔ z = x+a.1.1) := by
    rcases compatible (E a) ha same with hv | hv
    · have ha0 := alignedColumn a hv
      have hx0 := vRoot x h hz
      rcases testV (h+a.2+offset) with full | ⟨c,hc⟩
      · exact Or.inl full
      · have hc0 : c = 0 := vRoot _ _ ((hc c).mpr rfl)
        exact Or.inr (fun z => by rw [hc z,hc0,hx0,ha0,zero_add])
    · change D a.2.2 v.2 ≠ 0 at hv
      left
      intro z he
      rw [hProbe] at hz he
      have hv0 : D h.2 v.2 = 0 := congrArg Prod.snd hz
      have hEval : D (h.2+a.2.2+offset.2) v.2 = 0 := congrArg Prod.snd he
      exact hv (by simpa only [map_add, AddMonoidHom.add_apply, hOff, hv0, zero_add, add_zero] using hEval)
  have hUp (a : Grid p × (L × K)) (ha : a ∈ E ⁻¹' W) (level : a.1.2 = 1)
      (x : ZMod p) (h : L × K) (hz : P' ((x,0),h) V = 0) :
      (∀ z, P' ((z,0),h+a.2-k) V ≠ 0) ∨
      (∀ z, P' ((z,0),h+a.2-k) V = 0 ↔ z = x+a.1.1) := by
    simpa only [sub_eq_add_neg] using
      sideFits a ha (Or.inl (posValue a level)) x h (-k) hz (by simp [k,hAltD])
  have hLow (a : Grid p × (L × K)) (ha : a ∈ E ⁻¹' W) (level : a.1.2 = -1)
      (x : ZMod p) (h : L × K) (hz : P' ((x,0),h) V = 0) :
      (∀ z, P' ((z,0),h+a.2+k) V ≠ 0) ∨
      (∀ z, P' ((z,0),h+a.2+k) V = 0 ↔ z = x+a.1.1) :=
    sideFits a ha (Or.inr (negValue a level)) x h k hz (hAltD v.2)
  have hCoincident (a : Grid p × (L × K)) (ha : a ∈ E ⁻¹' W)
      (b : Grid p × (L × K)) (hb : b ∈ E ⁻¹' W)
      (aUp : a.1.2 = 1) (bLow : b.1.2 = -1)
      (x : ZMod p) (g : L × K) (y : ZMod p) (h : L × K)
      (hx : P' ((x,0),g) V = 0) (hy : P' ((y,0),h) V = 0)
      (he : g+a.2-k = h+b.2+k) :
      x+a.1.1 = y+b.1.1 ∧ (∀ z, P' ((z,0),g+a.2-k) V = 0 ↔ z = x+a.1.1) := by
    have hg : D g.2 v.2 = 0 := congrArg Prod.snd ((hProbe x g).symm.trans hx)
    have hh : D h.2 v.2 = 0 := congrArg Prod.snd ((hProbe y h).symm.trans hy)
    have hEq := congrArg (fun t : L × K => D t.2 v.2) he
    change D (g.2+a.2.2-v.2) v.2 = D (h.2+b.2.2+v.2) v.2 at hEq
    have sameRead : D a.2.2 v.2 = D b.2.2 v.2 := by
      simpa only [sub_eq_add_neg, map_add, map_neg, AddMonoidHom.add_apply,
        AddMonoidHom.neg_apply, hg, hh, hAltD, neg_zero, zero_add, add_zero] using hEq
    have leftZero : D a.2.2 v.2 = 0 :=
      compatibleReads (E a) ha (E b) hb (posValue a aUp) (negValue b bLow) sameRead
    have rightZero := sameRead.symm.trans leftZero
    have colA := alignedColumn a
      ((compatible (E a) ha (Or.inl (posValue a aUp))).resolve_right (fun h => h leftZero))
    have colB := alignedColumn b
      ((compatible (E b) hb (Or.inr (negValue b bLow))).resolve_right (fun h => h rightZero))
    have hx0 := vRoot x g hx
    have hy0 := vRoot y h hy
    refine ⟨by rw [hx0,hy0,colA,colB], ?_⟩
    have hAnchor : D (g+a.2-k).2 v.2 = 0 := by
      change D (g.2+a.2.2-v.2) v.2 = 0
      simp only [sub_eq_add_neg, map_add, map_neg, AddMonoidHom.add_apply,
        AddMonoidHom.neg_apply, hg, leftZero, hAltD, neg_zero, add_zero]
    intro z
    rw [hProbe, hAnchor, hx0, colA, zero_add]
    constructor
    · intro hz
      exact hφ ((congrArg Prod.fst hz).trans (map_zero φ).symm)
    · rintro rfl
      rw [map_zero]
      rfl
  have hInj : Set.InjOn (fun x : Grid p × (L × K) => x.1.2) (E ⁻¹' W) := by
    intro a ha b hb he
    apply E.injective
    exact hDistinct ha hb ((hValue a).trans ((congrArg φ he).trans (hValue b).symm))
  have hAltP : ∀ x,P' x x = 0 := fun x => Prod.ext (hAltB (E x).1) (hAltD (E x).2)
  apply cover_via_addEquiv E P P'
    (adjoinSignedFamily W (adjoinSigned (u,0) (adjoinSigned v T))) (fun _ _ => rfl)
  rw [preimage_signed_family_equiv,hQ]
  exact cover_grid_with_transverse_family_both_sides hpOdd pLarge P' hAltP R k T' hNeg hLane
    middle zeroU testU testV hRest (E ⁻¹' W) hOuter hUp hLow hCoincident hInj

set_option maxHeartbeats 2000000 in
/-- Split off the plane determined by a pure leaf and its neighbor.
The remaining directions have zero transverse coordinate, and their
pairings are unchanged on the orthogonal complement. -/
theorem cover_product_pure_leaf_compatible_family_preserving [Finite G] [Finite K] {p r : ℕ}
    (hp : p.Prime) (hpOdd : p % 2 = 1) (hG : ∀ x : G,p • x = 0)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ x,B x x = 0) (hAltD : ∀ x,D x x = 0)
    (u : G) (v : G × K) (T : Set (G × K)) (negT : ∀ q ∈ T,-q ∈ T)
    (hPair : B u v.1 ≠ 0) (hLeaf : ∀ q ∈ T,B q.1 u = 0)
    (W : Set (G × K))
    (hExtra : ∀ q ∈ W,B u q.1 ≠ 0 ∧ B u q.1 ≠ -(B u v.1))
    (compatible : ∀ q ∈ W, B u q.1 = B u v.1 → B q.1 v.1 = 0 ∨ D q.2 v.2 ≠ 0)
    (hDistinct : Set.InjOn (fun q : G × K => B u q.1) W)
    (rest : ∀ (L : AddSubgroup G) (f : (G × K) →+ (L × K)),
      (∀ q, (f q).2 = q.2) →
      (∀ q ∈ T,∀ z ∈ T, B (f q).1.1 (f z).1.1 = B q.1 z.1) →
      HasCover (directionStep (productPairing (pullPairing B L.subtype) D) (f '' T))
        (active (productPairing (pullPairing B L.subtype) D) (f '' T))) :
    HasCover (directionStep (productPairing B D) (adjoinSignedFamily W (adjoinSigned (u,0) (adjoinSigned v T))))
      (active (productPairing B D) (adjoinSignedFamily W (adjoinSigned (u,0) (adjoinSigned v T)))) :=
  cover_product_pure_leaf_two_sided_family_preserving hp hpOdd hG B D hAltB hAltD
    u v T negT hPair hLeaf W (fun a ha => (hExtra a ha).1)
    (fun a ha he => he.elim (compatible a ha) (fun hn => ((hExtra a ha).2 hn).elim))
    (fun _ _ b hb _ hn => ((hExtra b hb).2 hn).elim) hDistinct rest

theorem cover_product_pure_leaf_aligned_family_preserving [Finite G] [Finite K] {p r : ℕ}
    (hp : p.Prime) (hpOdd : p % 2 = 1) (hG : ∀ x : G,p • x = 0)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ x,B x x = 0) (hAltD : ∀ x,D x x = 0)
    (u : G) (v : G × K) (T : Set (G × K)) (negT : ∀ q ∈ T,-q ∈ T)
    (hPair : B u v.1 ≠ 0) (hLeaf : ∀ q ∈ T,B q.1 u = 0)
    (W : Set (G × K))
    (hExtra : ∀ q ∈ W,B u q.1 ≠ 0 ∧ B u q.1 ≠ -(B u v.1))
    (aligned : ∀ q ∈ W,B u q.1 = B u v.1 → B q.1 v.1 = 0)
    (hDistinct : Set.InjOn (fun q : G × K => B u q.1) W)
    (rest : ∀ (L : AddSubgroup G) (f : (G × K) →+ (L × K)),
      (∀ q, (f q).2 = q.2) →
      (∀ q ∈ T,∀ z ∈ T, B (f q).1.1 (f z).1.1 = B q.1 z.1) →
      HasCover (directionStep (productPairing (pullPairing B L.subtype) D) (f '' T))
        (active (productPairing (pullPairing B L.subtype) D) (f '' T))) :
    HasCover (directionStep (productPairing B D) (adjoinSignedFamily W (adjoinSigned (u,0) (adjoinSigned v T))))
      (active (productPairing B D) (adjoinSignedFamily W (adjoinSigned (u,0) (adjoinSigned v T)))) :=
  cover_product_pure_leaf_compatible_family_preserving hp hpOdd hG B D hAltB hAltD u v T negT
    hPair hLeaf W hExtra (fun z hz he => Or.inl (aligned z hz he)) hDistinct rest

theorem cover_product_pure_leaf_aligned_family [Finite G] [Finite K] {p r : ℕ}
    (hp : p.Prime) (hpOdd : p % 2 = 1) (hG : ∀ x : G,p • x = 0)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ x,B x x = 0) (hAltD : ∀ x,D x x = 0)
    (u : G) (v : G × K) (T : Set (G × K)) (negT : ∀ q ∈ T,-q ∈ T)
    (hPair : B u v.1 ≠ 0) (hLeaf : ∀ q ∈ T,B q.1 u = 0)
    (W : Set (G × K))
    (hExtra : ∀ q ∈ W,B u q.1 ≠ 0 ∧ B u q.1 ≠ -(B u v.1))
    (aligned : ∀ q ∈ W,B u q.1 = B u v.1 → B q.1 v.1 = 0)
    (hDistinct : Set.InjOn (fun q : G × K => B u q.1) W)
    (rest : ∀ (L : AddSubgroup G) (f : (G × K) →+ (L × K)),
      (∀ q ∈ T,∀ z ∈ T, B (f q).1.1 (f z).1.1 = B q.1 z.1) →
      HasCover (directionStep (productPairing (pullPairing B L.subtype) D) (f '' T))
        (active (productPairing (pullPairing B L.subtype) D) (f '' T))) :
    HasCover (directionStep (productPairing B D) (adjoinSignedFamily W (adjoinSigned (u,0) (adjoinSigned v T))))
      (active (productPairing B D) (adjoinSignedFamily W (adjoinSigned (u,0) (adjoinSigned v T)))) :=
  cover_product_pure_leaf_aligned_family_preserving hp hpOdd hG B D hAltB hAltD u v T negT
    hPair hLeaf W hExtra aligned hDistinct (fun L f _ => rest L f)

set_option maxHeartbeats 1000000 in
theorem cover_product_pure_leaf_transverse_family [Finite G] [Finite K] {p r : ℕ}
    (hp : p.Prime) (hpOdd : p % 2 = 1) (hG : ∀ x : G,p • x = 0)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ x,B x x = 0) (hAltD : ∀ x,D x x = 0)
    (u : G) (v : G × K) (T : Set (G × K)) (negT : ∀ q ∈ T,-q ∈ T)
    (hPair : B u v.1 ≠ 0) (hLeaf : ∀ q ∈ T,B q.1 u = 0)
    (W : Set (G × K))
    (hExtra : ∀ q ∈ W,B u q.1 ≠ 0 ∧ B u q.1 ≠ B u v.1 ∧ B u q.1 ≠ -(B u v.1))
    (hDistinct : Set.InjOn (fun q : G × K => B u q.1) W)
    (rest : ∀ (L : AddSubgroup G) (f : (G × K) →+ (L × K)),
      (∀ q ∈ T,∀ z ∈ T, B (f q).1.1 (f z).1.1 = B q.1 z.1) →
      HasCover (directionStep (productPairing (pullPairing B L.subtype) D) (f '' T))
        (active (productPairing (pullPairing B L.subtype) D) (f '' T))) :
    HasCover (directionStep (productPairing B D) (adjoinSignedFamily W (adjoinSigned (u,0) (adjoinSigned v T))))
      (active (productPairing B D) (adjoinSignedFamily W (adjoinSigned (u,0) (adjoinSigned v T)))) := by
  exact cover_product_pure_leaf_aligned_family hp hpOdd hG B D hAltB hAltD u v T negT hPair hLeaf W
    (fun q hq => ⟨(hExtra q hq).1,(hExtra q hq).2.2⟩)
    (fun q hq he => ((hExtra q hq).2.1 he).elim) hDistinct rest
set_option maxHeartbeats 1000000 in
theorem cover_product_pure_leaf_optional_direction [Finite G] [Finite K] {p r : ℕ}
    (hp : p.Prime) (hpOdd : p % 2 = 1) (hG : ∀ x : G,p • x = 0)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ x,B x x = 0) (hAltD : ∀ x,D x x = 0)
    (u : G) (v : G × K) (T : Set (G × K)) (negT : ∀ q ∈ T,-q ∈ T)
    (hPair : B u v.1 ≠ 0) (hLeaf : ∀ q ∈ T,B q.1 u = 0)
    (w : Option (G × K))
    (hExtra : ∀ q,w = some q → B u q.1 ≠ 0 ∧ B u q.1 ≠ B u v.1 ∧ B u q.1 ≠ -(B u v.1))
    (rest : ∀ (L : AddSubgroup G) (f : (G × K) →+ (L × K)),
      (∀ q ∈ T,∀ z ∈ T, B (f q).1.1 (f z).1.1 = B q.1 z.1) →
      HasCover (directionStep (productPairing (pullPairing B L.subtype) D) (f '' T))
        (active (productPairing (pullPairing B L.subtype) D) (f '' T))) :
    HasCover (directionStep (productPairing B D) (adjoinOptionalSigned w (adjoinSigned (u,0) (adjoinSigned v T))))
      (active (productPairing B D) (adjoinOptionalSigned w (adjoinSigned (u,0) (adjoinSigned v T)))) := by
  cases w with
  | none =>
    have h := cover_product_pure_leaf_transverse_family hp hpOdd hG B D hAltB hAltD u v T negT
      hPair hLeaf ∅ (by simp) (by simp [Set.InjOn]) rest
    simpa [adjoinOptionalSigned,adjoinSignedFamily] using h
  | some z =>
    have hOuter : ∀ q ∈ ({z} : Set (G × K)),
        B u q.1 ≠ 0 ∧ B u q.1 ≠ B u v.1 ∧ B u q.1 ≠ -(B u v.1) := by
      intro q hq
      rw [Set.mem_singleton_iff.mp hq]
      exact hExtra z rfl
    have hInj : Set.InjOn (fun q : G × K => B u q.1) ({z} : Set (G × K)) := by
      intro a ha b hb _
      exact (Set.mem_singleton_iff.mp ha).trans (Set.mem_singleton_iff.mp hb).symm
    have h := cover_product_pure_leaf_transverse_family hp hpOdd hG B D hAltB hAltD u v T negT
      hPair hLeaf {z} hOuter hInj rest
    simpa only [adjoinOptionalSigned,Option.elim_some,adjoinSignedFamily_singleton] using h
set_option maxHeartbeats 1000000 in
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
  exact cover_product_pure_leaf_optional_direction hp hpOdd hG B D hAltB hAltD u v T negT hPair
    hLeaf none (by simp) rest
set_option maxHeartbeats 1300000 in
theorem cover_product_with_optional_second_neighbor [Finite G] [Finite K] {p r l : ℕ}
    (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r) (hpo : p % 2 = 1) (hro : r % 2 = 1)
    (hG : ∀ x : G,p • x = 0) (hK : ∀ y : K,r • y = 0)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ x,B x x = 0) (hAltD : ∀ x,D x x = 0)
    (u v : G × K) (q : Fin l → G × K) (hl : l ≤ 4)
    (hPair : B u.1 v.1 ≠ 0) (hLeaf : ∀ i,B (q i).1 u.1 = 0)
    (hV : D u.2 v.2 = 0) (hOrth : ∀ i,D u.2 (q i).2 = 0)
    (w : Option (G × K))
    (hExtra : ∀ a,w = some a → B u.1 a.1 ≠ 0 ∧ B u.1 a.1 ≠ B u.1 v.1 ∧ B u.1 a.1 ≠ -(B u.1 v.1))
    (hExtraOrth : ∀ a,w = some a → D u.2 a.2 = 0) :
    HasCover (directionStep (productPairing B D)
      (adjoinOptionalSigned w (adjoinSigned u (adjoinSigned v (indexedSignedDirections q)))))
      (active (productPairing B D) (adjoinOptionalSigned w (adjoinSigned u (adjoinSigned v (indexedSignedDirections q))))) := by
  let T := indexedSignedDirections q
  let Q₀ := adjoinSigned v T
  let Q := adjoinOptionalSigned w Q₀
  have hSub : Q₀ ⊆ Q := by
    cases w with
    | none => exact fun _ h => h
    | some a => exact fun _ h => Or.inl h
  have vQ₀ : v ∈ Q₀ := Or.inr (Or.inl rfl)
  have vQ : v ∈ Q := hSub vQ₀
  have qQ (i : Fin l) : q i ∈ Q := hSub (Or.inl ⟨i,Or.inl rfl⟩)
  have hSign : ∀ a ∈ T,-a ∈ T := by
    rintro a ⟨i,rfl | rfl⟩
    · exact ⟨i,Or.inr rfl⟩
    · exact ⟨i,Or.inl (neg_neg _)⟩
  have hU₀ : ∀ a ∈ Q₀,D u.2 a.2 = 0 := by
    rintro a (⟨i,rfl | rfl⟩ | rfl | rfl)
    · exact hOrth i
    · simpa only [Prod.snd_neg,map_neg,neg_eq_zero] using hOrth i
    · exact hV
    · simpa only [Prod.snd_neg,map_neg,neg_eq_zero] using hV
  have hU : ∀ a ∈ Q,D u.2 a.2 = 0 := by
    cases w with
    | none => exact hU₀
    | some z =>
      rintro a (ha | he | he)
      · exact hU₀ _ ha
      · rw [he]
        exact hExtraOrth z rfl
      · rw [he,Prod.snd_neg,map_neg,neg_eq_zero]
        exact hExtraOrth z rfl
  rw [← adjoinSigned_optional_comm]
  change HasCover (directionStep (productPairing B D) (adjoinSigned u Q))
    (active (productPairing B D) (adjoinSigned u Q))
  apply cover_product_from_pure_models hK B D hAltD u Q hU
  intro K' _ _ hK' D' hAltD' f hFst hNeg
  have hImage₀ : f '' Q₀ = adjoinSigned (f v) (f '' T) :=
    image_adjoinSigned_of_map_neg f v T (hNeg v vQ)
  have hImage : f '' Q = adjoinOptionalSigned (w.map f) (adjoinSigned (f v) (f '' T)) := by
    cases w with
    | none => exact hImage₀
    | some a =>
      change f '' adjoinSigned a Q₀ = adjoinSigned (f a) (adjoinSigned (f v) (f '' T))
      rw [image_adjoinSigned_of_map_neg f a Q₀ (hNeg a (Or.inr (Or.inl rfl))),hImage₀]
  rw [hImage,adjoinSigned_optional_comm]
  have hNonzero : B u.1 (f v).1 ≠ 0 := by simpa only [hFst v vQ] using hPair
  have hfSign : ∀ a ∈ f '' T,-a ∈ f '' T := by
    rintro a ⟨z,hz,rfl⟩
    exact ⟨-z,hSign z hz,hNeg z (hSub (Or.inl hz))⟩
  have hExtra' : ∀ a,w.map f = some a → B u.1 a.1 ≠ 0 ∧ B u.1 a.1 ≠ B u.1 (f v).1 ∧
      B u.1 a.1 ≠ -(B u.1 (f v).1) := by
    cases w with
    | none => intro a ha; simp at ha
    | some z =>
      intro a ha
      have he : f z = a := Option.some.inj ha
      rw [← he,hFst z (Or.inr (Or.inl rfl)),hFst v vQ]
      exact hExtra z rfl
  have hLane : ∀ a ∈ f '' T,B a.1 u.1 = 0 := by
    rintro _ ⟨a,ha,rfl⟩
    rw [hFst a (hSub (Or.inl ha))]
    obtain ⟨i,rfl | rfl⟩ := ha
    · exact hLeaf i
    · simpa only [Prod.fst_neg,map_neg,AddMonoidHom.neg_apply,neg_eq_zero] using hLeaf i
  apply cover_product_pure_leaf_optional_direction hp hpo hG B D' hAltB hAltD'
    u.1 (f v) (f '' T) hfSign hNonzero hLane (w.map f) hExtra'
  intro L g _
  have hRemain : g '' (f '' T) = indexedSignedDirections (g ∘ f ∘ q) := by
    rw [Set.image_image]
    exact image_indexed_signed_of_neg q (g ∘ f) (fun i => by
      change g (f (-q i)) = -g (f (q i))
      rw [hNeg (q i) (qQ i),map_neg])
  rw [hRemain]
  exact cover_product_at_most_four hp hr cop hpo hro (pullPairing B L.subtype) D'
    (fun z => hAltB z.1) hAltD' (g ∘ f ∘ q) hl

set_option maxHeartbeats 900000 in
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
  exact cover_product_with_optional_second_neighbor hp hr cop hpo hro hG hK B D hAltB hAltD
    u v q hl hPair hLeaf hV hOrth none (by simp) (by simp)
open OMA.S_mo_482432

theorem signed_image_indexed {J W : Type*} [Fintype J] [AddCommGroup W]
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
theorem mo_482432_two_prime_with_optional_second_neighbor {p r l n : ℕ}
    (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r) (hpo : p % 2 = 1) (hro : r % 2 = 1)
    (P Q : Finset (Vec (p*r) n)) (u v : Vec (p*r) n) (q : Fin l → Vec (p*r) n) (hl : l ≤ 4)
    (w : Option (Vec (p*r) n))
    (hQ : Q = w.elim (insert u (insert v (Finset.univ.image q)))
      (fun a => insert a (insert u (insert v (Finset.univ.image q)))))
    (hPair : (ZMod.chineseRemainder cop (pairing u v)).1 ≠ 0)
    (hLeaf : ∀ i,(ZMod.chineseRemainder cop (pairing (q i) u)).1 = 0)
    (hExtra : ∀ a,w = some a →
      (ZMod.chineseRemainder cop (pairing u a)).1 ≠ 0 ∧
      (ZMod.chineseRemainder cop (pairing u a)).1 ≠ (ZMod.chineseRemainder cop (pairing u v)).1 ∧
      (ZMod.chineseRemainder cop (pairing u a)).1 ≠ -(ZMod.chineseRemainder cop (pairing u v)).1)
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
  let S := adjoinOptionalSigned w (adjoinSigned u (adjoinSigned v (indexedSignedDirections q)))
  let Q₀ := insert u (insert v (Finset.univ.image q))
  have hBase : Q₀ ⊆ Q := by
    intro x hx
    rw [hQ]
    cases w with
    | none => exact hx
    | some a => exact Finset.mem_insert_of_mem hx
  have hWQ (a : Vec (p*r) n) (he : w = some a) : a ∈ Q := by
    rw [hQ,he]
    exact Finset.mem_insert_self _ _
  have hSigned₀ : signedDirectionsOfFinset Q₀ = adjoinSigned u (adjoinSigned v (indexedSignedDirections q)) := by
    change signedDirectionsOfFinset (insert u (insert v (Finset.univ.image q))) = _
    rw [signedDirectionsOfFinset_insert,signedDirectionsOfFinset_insert,signed_image_indexed]
  have hSigned : signedDirectionsOfFinset Q = S := by
    rw [hQ]
    cases w with
    | none => exact hSigned₀
    | some a =>
      change signedDirectionsOfFinset (insert a Q₀) = adjoinSigned a _
      rw [signedDirectionsOfFinset_insert,hSigned₀]
  have first (x y : Vec (p*r) n) :
      B (F x).1 (F y).1 = (ZMod.chineseRemainder cop (pairing x y)).1 :=
    (congrArg Prod.fst (vectorsCRT_pairing cop x y)).symm
  have second (x y : Vec (p*r) n) :
      D (F x).2 (F y).2 = (ZMod.chineseRemainder cop (pairing x y)).2 :=
    (congrArg Prod.snd (vectorsCRT_pairing cop x y)).symm
  have vQ : v ∈ Q := hBase (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have qQ (i : Fin l) : q i ∈ Q := hBase (Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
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
    have hOuter : e ⁻¹' S = adjoinOptionalSigned (w.map F)
        (adjoinSigned (F u) (adjoinSigned (F v) (indexedSignedDirections (F ∘ q)))) := by
      cases w with
      | none =>
        change e ⁻¹' adjoinSigned u (adjoinSigned v (indexedSignedDirections q)) = _
        rw [preimage_adjoinSigned_equiv,preimage_adjoinSigned_equiv,hPre]
        rfl
      | some a =>
        change e ⁻¹' adjoinSigned a (adjoinSigned u (adjoinSigned v (indexedSignedDirections q))) = _
        rw [preimage_adjoinSigned_equiv,preimage_adjoinSigned_equiv,preimage_adjoinSigned_equiv,hPre]
        rfl
    rw [hOuter]
    have hExtra' (a : Vec p n × Vec r n) (ha : w.map F = some a) :
        B (F u).1 a.1 ≠ 0 ∧ B (F u).1 a.1 ≠ B (F u).1 (F v).1 ∧
        B (F u).1 a.1 ≠ -(B (F u).1 (F v).1) := by
      cases w with
      | none => simp at ha
      | some w =>
        have he : F w = a := Option.some.inj ha
        rw [← he]
        simpa only [first] using hExtra w rfl
    have hExtraOrth (a : Vec p n × Vec r n) (ha : w.map F = some a) : D (F u).2 a.2 = 0 := by
      cases w with
      | none => simp at ha
      | some w =>
        have he : F w = a := Option.some.inj ha
        rw [← he,second]
        exact hSecond w (hWQ w rfl)
    exact cover_product_with_optional_second_neighbor hp hr cop hpo hro
      (fun x => funext (fun j => ZModModule.char_nsmul_eq_zero p (x j)))
      (fun x => funext (fun j => ZModModule.char_nsmul_eq_zero r (x j)))
      B D matrixPairing_alt matrixPairing_alt (F u) (F v) (F ∘ q) hl
      (by rwa [first]) (fun i => (first (q i) u).trans (hLeaf i))
      ((second u v).trans (hSecond v vQ)) (fun i => (second u (q i)).trans (hSecond _ (qQ i)))
      (w.map F) hExtra' hExtraOrth

set_option maxHeartbeats 900000 in
/-- An isolated first-prime leaf can be removed together with its
neighbor, leaving at most four other directions to check. -/
theorem mo_482432_two_prime_with_isolated_leaf {p r l n : ℕ}
    (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r) (hpo : p % 2 = 1) (hro : r % 2 = 1)
    (P Q : Finset (Vec (p*r) n)) (u v : Vec (p*r) n) (q : Fin l → Vec (p*r) n) (hl : l ≤ 4)
    (hQ : Q = insert u (insert v (Finset.univ.image q)))
    (hPair : (ZMod.chineseRemainder cop (pairing u v)).1 ≠ 0)
    (hLeaf : ∀ i,(ZMod.chineseRemainder cop (pairing (q i) u)).1 = 0)
    (hSecond : ∀ w ∈ Q,(ZMod.chineseRemainder cop (pairing u w)).2 = 0)
    (detect : ∀ x ∈ P,∃ w ∈ Q,pairing x w ≠ 0) :
    P.card ≤ (values P Q).ncard := by
  exact mo_482432_two_prime_with_optional_second_neighbor hp hr cop hpo hro P Q u v q hl none hQ
    hPair hLeaf (by simp) hSecond detect

/-- A direction with two first-prime neighbors can be removed together
with both neighbors when its first-prime pairing values differ up to
sign and all its second-prime pairings vanish. -/
theorem mo_482432_two_prime_with_two_distinct_neighbors {p r l n : ℕ}
    (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r) (hpo : p % 2 = 1) (hro : r % 2 = 1)
    (P Q : Finset (Vec (p*r) n)) (u v w : Vec (p*r) n) (q : Fin l → Vec (p*r) n) (hl : l ≤ 4)
    (hQ : Q = insert w (insert u (insert v (Finset.univ.image q))))
    (hPair : (ZMod.chineseRemainder cop (pairing u v)).1 ≠ 0)
    (hExtra : (ZMod.chineseRemainder cop (pairing u w)).1 ≠ 0 ∧
      (ZMod.chineseRemainder cop (pairing u w)).1 ≠ (ZMod.chineseRemainder cop (pairing u v)).1 ∧
      (ZMod.chineseRemainder cop (pairing u w)).1 ≠ -(ZMod.chineseRemainder cop (pairing u v)).1)
    (hLeaf : ∀ i,(ZMod.chineseRemainder cop (pairing (q i) u)).1 = 0)
    (hSecond : ∀ w ∈ Q,(ZMod.chineseRemainder cop (pairing u w)).2 = 0)
    (detect : ∀ x ∈ P,∃ w ∈ Q,pairing x w ≠ 0) :
    P.card ≤ (values P Q).ncard := by
  exact mo_482432_two_prime_with_optional_second_neighbor hp hr cop hpo hro P Q u v q hl
    (some w) hQ hPair hLeaf (fun z hz => (Option.some.inj hz) ▸ hExtra) hSecond detect
end NonorthogonalSums

#print axioms NonorthogonalSums.cover_product_pure_leaf_aligned_family
#print axioms NonorthogonalSums.cover_product_pure_leaf_transverse_family
#print axioms NonorthogonalSums.cover_product_pure_leaf_optional_direction
#print axioms NonorthogonalSums.cover_product_pure_leaf_projection
#print axioms NonorthogonalSums.cover_product_with_optional_second_neighbor
#print axioms NonorthogonalSums.cover_product_with_isolated_leaf
#print axioms NonorthogonalSums.mo_482432_two_prime_with_optional_second_neighbor
#print axioms NonorthogonalSums.mo_482432_two_prime_with_isolated_leaf
#print axioms NonorthogonalSums.mo_482432_two_prime_with_two_distinct_neighbors
#print axioms NonorthogonalSums.cover_product_pure_leaf_aligned_family_preserving
#print axioms NonorthogonalSums.cover_product_pure_leaf_compatible_family_preserving

#print axioms NonorthogonalSums.cover_product_pure_leaf_two_sided_family_preserving
