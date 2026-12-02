import PureLeafReduction
import FarTransverseNeighbors
import TernaryShiftedGrid
import TernaryMovingNeighbor

namespace NonorthogonalSums

variable {G K : Type*} [AddCommGroup G] [AddCommGroup K]

set_option maxHeartbeats 2200000 in
/-- Directions with the same nonzero transverse coordinate and a nonzero mutual
first-prime pairing can be removed together using the shifted row cover. -/
theorem cover_product_pure_leaf_shifted_family_with_probes_preserving [Finite G] [Finite K] {p r : ℕ}
    (hp : p.Prime) (hpOdd : p % 2 = 1)
    (hG : ∀ x : G, p • x = 0)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ x, B x x = 0) (hAltD : ∀ x, D x x = 0)
    (u : G) (v w : G × K) (T : Set (G × K)) (negT : ∀ q ∈ T, -q ∈ T)
    (hPair : B u v.1 ≠ 0) (hLeaf : ∀ q ∈ T, B q.1 u = 0)
    (hSame : B u w.1 = B u v.1) (hShift : B w.1 v.1 ≠ 0)
    (More : Set (G × K))
    (hMore : ∀ z ∈ More, B u z.1 ≠ 0 ∧ B u z.1 ≠ -(B u v.1) ∧ B u z.1 ≠ B u v.1)
    (reservations : (∀ z ∈ More, B u z.1 ≠ -(B u v.1 + B u v.1) ∧ B u z.1 ≠ B u v.1 + B u v.1) ∨
      (D w.2 v.2 = 0 ∧ ∀ z ∈ More,
        (B u z.1 = -(B u v.1 + B u v.1) → D z.2 v.2 ≠ 0) ∧
        (B u z.1 = B u v.1 + B u v.1 → D z.2 v.2 ≠ 0 ∨ D z.2 w.2 ≠ 0)))
    (hDistinct : Set.InjOn (fun z : G × K => B u z.1) More)
    (rest : ∀ (L : AddSubgroup G) (f : (G × K) →+ (L × K)),
      (∀ q, (f q).2 = q.2) →
      (∀ q ∈ T, ∀ z ∈ T, B (f q).1.1 (f z).1.1 = B q.1 z.1) →
      HasCover (directionStep (productPairing (pullPairing B L.subtype) D) (f '' T))
        (active (productPairing (pullPairing B L.subtype) D) (f '' T))) :
    HasCover (directionStep (productPairing B D) (adjoinSignedFamily More (adjoinSigned w (adjoinSigned (u,0) (adjoinSigned v T)))))
      (active (productPairing B D) (adjoinSignedFamily More (adjoinSigned w (adjoinSigned (u,0) (adjoinSigned v T))))) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have pAboveTwo : 2 < p := by have h := hp.two_le; omega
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
  have testV (h : L × K) : (∀ x, P' ((x,0),h) V ≠ 0) ∨
      (∀ x, P' ((x,0),h) V = 0 ↔ x = 0) := by
    by_cases hz : D h.2 v.2 = 0
    · right
      intro x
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
  have hAxisMinus : φ (-1 : ZMod p) = -(B u v.1) :=
    (map_neg φ _).trans (congrArg Neg.neg hAxisValue.symm)
  have hAxisTwice : φ (2 : ZMod p) = B u v.1 + B u v.1 := by
    rw [hAxisValue,show (2 : ZMod p) = 1+1 by norm_num,map_add]
  have hAxisMinusTwice : φ (-2 : ZMod p) = -(B u v.1 + B u v.1) :=
    (map_neg φ _).trans (congrArg Neg.neg hAxisTwice)
  have hFar (z : Grid p × (L × K)) (hz : z ∈ E ⁻¹' More) :
      z.1.2 ≠ 0 ∧ z.1.2 ≠ -1 ∧ z.1.2 ≠ 1 := by
    obtain ⟨h0,hn,hp⟩ := hMore (E z) hz
    have value (a : ZMod p) (ha : z.1.2 = a) : B u (E z).1 = φ a :=
      (hValue z).trans (congrArg φ ha)
    exact ⟨fun he => h0 ((value _ he).trans (map_zero φ)),
      fun he => hn ((value _ he).trans hAxisMinus),
      fun he => hp ((value _ he).trans hAxisValue.symm)⟩
  have hFarDistinct : Set.InjOn (fun z : Grid p × (L × K) => z.1.2) (E ⁻¹' More) := by
    intro x hx y hy he
    apply E.injective
    exact hDistinct hx hy ((hValue x).trans ((congrArg φ he).trans (hValue y).symm))
  let W := E.symm w
  let b := W.1.1
  let l := W.2
  have hWTransverse : W.1.2 = 1 := by
    apply hφ
    calc
      φ W.1.2 = B u (E W).1 := (hValue W).symm
      _ = B u w.1 := by rw [show E W = w from E.apply_symm_apply w]
      _ = B u v.1 := hSame
      _ = φ 1 := hAxisValue
  have hW : W = ((b,1),l) := Prod.ext (Prod.ext rfl hWTransverse) rfl
  have hb : b ≠ 0 := by
    have hColumnX : (P' W V).1 = φ b := by rw [hP]; simp [V,k,b]
    intro hz
    apply hShift
    have he : (P' W V).1 = 0 := hColumnX.trans ((congrArg φ hz).trans (map_zero φ))
    change B (E W).1 (E V).1 = 0 at he
    rw [show E W = w from E.apply_symm_apply w,hE₂] at he
    exact he
  have testW (h : L × K) : P' ((0,-1),h-k) ((b,1),l) ≠ 0 ∨
      P' ((0,1),h+k) ((b,1),l) ≠ 0 := by
    by_cases hn : P' ((0,-1),h-k) ((b,1),l) = 0
    · right
      intro hp'
      have hLow : φ b + HB h.1 l.1 = 0 := by
        rw [hP] at hn
        simpa [k] using congrArg Prod.fst hn
      have hHigh : φ (-b) + HB h.1 l.1 = 0 := by
        rw [hP] at hp'
        simpa [k] using congrArg Prod.fst hp'
      have he : b = -b := hφ (add_right_cancel (hLow.trans hHigh.symm))
      have hTwo : (2 : ZMod p) ≠ 0 := by
        intro hz
        exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
          ((ZMod.natCast_eq_zero_iff 2 p).mp hz)
      let : Fact p.Prime := ⟨hp⟩
      apply (mul_ne_zero hTwo hb).elim
      linear_combination he
    · exact Or.inl hn
  have hAltP : ∀ x, P' x x = 0 := fun x => Prod.ext (hAltB (E x).1) (hAltD (E x).2)
  apply cover_via_addEquiv E P P'
    (adjoinSignedFamily More (adjoinSigned w (adjoinSigned (u,0) (adjoinSigned v T)))) (fun _ _ => rfl)
  rw [preimage_signed_family_equiv,preimage_adjoinSigned_equiv,hQ,show E.symm w = ((b,1),l) from hW]
  by_cases hp3 : p = 3
  · subst p
    have hNone : E ⁻¹' More = ∅ := by
      ext z
      constructor
      · intro hz
        have hf := hFar z hz
        rcases zmod_three_cases z.1.2 with he | he | he
        · exact (hf.1 he).elim
        · exact (hf.2.1 he).elim
        · exact (hf.2.2 he).elim
      · exact False.elim
    rw [hNone]
    simp only [adjoinSignedFamily,Set.image_empty,Set.union_empty]
    by_cases hCouple : D l.2 v.2 = 0
    · let vTest : L × K →+ ZMod r := (D.flip v.2).comp (AddMonoidHom.snd L K)
      let wTest : L × K →+ ZMod r := (D.flip l.2).comp (AddMonoidHom.snd L K)
      let offset : L × K →+ ZMod 3 := (HB.flip l.1).comp (AddMonoidHom.fst L K)
      have hCouple' : D v.2 l.2 = 0 := by
        simpa only [map_add,AddMonoidHom.add_apply,hAltD,hCouple,zero_add,add_zero]
          using hAltD (v.2+l.2)
      have hK : vTest k = 0 ∧ wTest k = 0 ∧ offset k = 0 :=
        ⟨hAltD _,hCouple',by change HB 0 l.1 = 0; simp⟩
      have hL : vTest l = 0 ∧ wTest l = 0 ∧ offset l = 0 :=
        ⟨hCouple,hAltD _,hAltB _⟩
      have hProbeW (x : ZMod 3) (h : L × K) :
          P' ((x,0),h) ((b,1),l) = (φ x + offset h,wTest h) := by
        rw [hP]
        simp [offset,wTest]
      exact cover_ternary_grid_with_stationary_neighbor P' hAltP R k l b hb φ hφ
        vTest wTest offset hK hL T' hNeg hLane middle zeroU testU hProbe hProbeW hRest
    · have shiftFull (h : L × K) (hz : P' ((0,0),h) V = 0) (x : ZMod 3) :
          P' ((x,0),h+l-k) V ≠ 0 := by
        rw [hProbe] at hz
        have hv0 : D h.2 v.2 = 0 := congrArg Prod.snd hz
        intro he
        rw [hProbe] at he
        have hEval : D (h.2+l.2-v.2) v.2 = 0 := congrArg Prod.snd he
        exact hCouple (by
          simpa only [sub_eq_add_neg,map_add,map_neg,AddMonoidHom.add_apply,
            AddMonoidHom.neg_apply,hv0,hAltD,neg_zero,zero_add,add_zero] using hEval)
      exact cover_ternary_grid_with_moving_neighbor P' hAltP R k l b T' hNeg hLane
        middle zeroU testU testV shiftFull hRest
  · rcases reservations with separated | ⟨orthVW,cross⟩
    · have hOut (z : Grid p × (L × K)) (hz : z ∈ E ⁻¹' More) :
          z.1.2 ≠ 0 ∧ z.1.2 ≠ -1 ∧ z.1.2 ≠ 1 ∧ z.1.2 ≠ -2 ∧ z.1.2 ≠ 2 := by
        obtain ⟨h0,hm,hp⟩ := hFar z hz
        obtain ⟨hm₂,hp₂⟩ := separated (E z) hz
        exact ⟨h0,hm,hp,
          fun he => hm₂ ((hValue z).trans ((congrArg φ he).trans hAxisMinusTwice)),
          fun he => hp₂ ((hValue z).trans ((congrArg φ he).trans hAxisTwice))⟩
      exact cover_grid_with_shifted_and_far_neighbors hpOdd (by omega) P' hAltP R k l b hb T' hNeg hLane
        middle zeroU testU testV testW hRest (E ⁻¹' More) hOut hFarDistinct
    · have secondCoord (z : Grid p × (L × K)) : (E z).2 = z.2.2 := rfl
      have hLValue : l.2 = w.2 :=
        (secondCoord W).symm.trans (congrArg Prod.snd (E.apply_symm_apply w))
      have orthVL : D l.2 v.2 = 0 := by simpa only [hLValue] using orthVW
      have orthLV : D v.2 l.2 = 0 := by
        simpa only [map_add,AddMonoidHom.add_apply,hAltD,orthVL,zero_add,add_zero]
          using hAltD (v.2+l.2)
      let vTest : L × K →+ ZMod r := (D.flip v.2).comp (AddMonoidHom.snd L K)
      let wTest : L × K →+ ZMod r := (D.flip l.2).comp (AddMonoidHom.snd L K)
      have vSecond (x : ZMod p) (h : L × K) : (P' ((x,0),h) V).2 = vTest h :=
        congrArg Prod.snd (hProbe x h)
      have wSecond (x y : ZMod p) (h : L × K) : (P' ((x,y),h) ((b,1),l)).2 = wTest h :=
        congrArg Prod.snd (hP ((x,y),h) ((b,1),l))
      have hOut (z : Grid p × (L × K)) (hz : z ∈ E ⁻¹' More) :
          z.1.2 ≠ 0 ∧ z.1.2 ≠ -1 ∧ z.1.2 ≠ 1 ∧
          (z.1.2 = -2 → vTest z.2 ≠ 0) ∧
          (z.1.2 = 2 → vTest z.2 ≠ 0 ∨ wTest z.2 ≠ 0) := by
        obtain ⟨h0,hm,hp⟩ := hFar z hz
        obtain ⟨hm₂,hp₂⟩ := cross (E z) hz
        refine ⟨h0,hm,hp,?_,?_⟩
        · intro he
          exact hm₂ ((hValue z).trans ((congrArg φ he).trans hAxisMinusTwice))
        · intro he
          have hv := hp₂ ((hValue z).trans ((congrArg φ he).trans hAxisTwice))
          change D z.2.2 v.2 ≠ 0 ∨ D z.2.2 l.2 ≠ 0
          simpa only [secondCoord,hLValue] using hv
      exact cover_grid_with_shifted_probe_separation hpOdd (by omega) P' hAltP R k l b hb T' hNeg hLane
        middle zeroU testU testV testW hRest vTest wTest vSecond wSecond
        (hAltD v.2) orthVL orthLV (hAltD l.2) (E ⁻¹' More) hOut hFarDistinct

theorem cover_product_pure_leaf_shifted_family_preserving [Finite G] [Finite K] {p r : ℕ}
    (hp : p.Prime) (hpOdd : p % 2 = 1)
    (hG : ∀ x : G, p • x = 0)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ x, B x x = 0) (hAltD : ∀ x, D x x = 0)
    (u : G) (v w : G × K) (T : Set (G × K)) (negT : ∀ q ∈ T, -q ∈ T)
    (hPair : B u v.1 ≠ 0) (hLeaf : ∀ q ∈ T, B q.1 u = 0)
    (hSame : B u w.1 = B u v.1) (hShift : B w.1 v.1 ≠ 0)
    (More : Set (G × K))
    (hMore : ∀ z ∈ More, B u z.1 ≠ 0 ∧ B u z.1 ≠ -(B u v.1) ∧ B u z.1 ≠ B u v.1 ∧
      B u z.1 ≠ -(B u v.1 + B u v.1) ∧ B u z.1 ≠ B u v.1 + B u v.1)
    (hDistinct : Set.InjOn (fun z : G × K => B u z.1) More)
    (rest : ∀ (L : AddSubgroup G) (f : (G × K) →+ (L × K)),
      (∀ q, (f q).2 = q.2) →
      (∀ q ∈ T, ∀ z ∈ T, B (f q).1.1 (f z).1.1 = B q.1 z.1) →
      HasCover (directionStep (productPairing (pullPairing B L.subtype) D) (f '' T))
        (active (productPairing (pullPairing B L.subtype) D) (f '' T))) :
    HasCover (directionStep (productPairing B D) (adjoinSignedFamily More (adjoinSigned w (adjoinSigned (u,0) (adjoinSigned v T)))))
      (active (productPairing B D) (adjoinSignedFamily More (adjoinSigned w (adjoinSigned (u,0) (adjoinSigned v T))))) :=
  cover_product_pure_leaf_shifted_family_with_probes_preserving hp hpOdd hG B D hAltB hAltD
    u v w T negT hPair hLeaf hSame hShift More
    (fun z hz => ⟨(hMore z hz).1,(hMore z hz).2.1,(hMore z hz).2.2.1⟩)
    (Or.inl (fun z hz => (hMore z hz).2.2.2)) hDistinct rest

theorem cover_product_pure_leaf_shifted_neighbor_preserving [Finite G] [Finite K] {p r : ℕ}
    (hp : p.Prime) (hpOdd : p % 2 = 1)
    (hG : ∀ x : G, p • x = 0)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ x, B x x = 0) (hAltD : ∀ x, D x x = 0)
    (u : G) (v w : G × K) (T : Set (G × K)) (negT : ∀ q ∈ T, -q ∈ T)
    (hPair : B u v.1 ≠ 0) (hLeaf : ∀ q ∈ T, B q.1 u = 0)
    (hSame : B u w.1 = B u v.1) (hShift : B w.1 v.1 ≠ 0)
    (rest : ∀ (L : AddSubgroup G) (f : (G × K) →+ (L × K)),
      (∀ q, (f q).2 = q.2) →
      (∀ q ∈ T, ∀ z ∈ T, B (f q).1.1 (f z).1.1 = B q.1 z.1) →
      HasCover (directionStep (productPairing (pullPairing B L.subtype) D) (f '' T))
        (active (productPairing (pullPairing B L.subtype) D) (f '' T))) :
    HasCover (directionStep (productPairing B D) (adjoinSigned w (adjoinSigned (u,0) (adjoinSigned v T))))
      (active (productPairing B D) (adjoinSigned w (adjoinSigned (u,0) (adjoinSigned v T)))) := by
  simpa only [adjoinSignedFamily,Set.image_empty,Set.union_empty] using
    cover_product_pure_leaf_shifted_family_preserving hp hpOdd hG B D hAltB hAltD u v w T negT
      hPair hLeaf hSame hShift ∅ (by simp) (by simp [Set.InjOn]) rest

theorem cover_product_pure_leaf_shifted_neighbor_odd [Finite G] [Finite K] {p r : ℕ}
    (hp : p.Prime) (hpOdd : p % 2 = 1)
    (hG : ∀ x : G, p • x = 0)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ x, B x x = 0) (hAltD : ∀ x, D x x = 0)
    (u : G) (v w : G × K) (T : Set (G × K)) (negT : ∀ q ∈ T, -q ∈ T)
    (hPair : B u v.1 ≠ 0) (hLeaf : ∀ q ∈ T, B q.1 u = 0)
    (hSame : B u w.1 = B u v.1) (hShift : B w.1 v.1 ≠ 0)
    (rest : ∀ (L : AddSubgroup G) (f : (G × K) →+ (L × K)),
      (∀ q ∈ T, ∀ z ∈ T, B (f q).1.1 (f z).1.1 = B q.1 z.1) →
      HasCover (directionStep (productPairing (pullPairing B L.subtype) D) (f '' T))
        (active (productPairing (pullPairing B L.subtype) D) (f '' T))) :
    HasCover (directionStep (productPairing B D) (adjoinSigned w (adjoinSigned (u,0) (adjoinSigned v T))))
      (active (productPairing B D) (adjoinSigned w (adjoinSigned (u,0) (adjoinSigned v T)))) :=
  cover_product_pure_leaf_shifted_neighbor_preserving hp hpOdd hG B D hAltB hAltD u v w T negT hPair
    hLeaf hSame hShift (fun L f _ => rest L f)

theorem cover_product_pure_leaf_shifted_neighbor [Finite G] [Finite K] {p r : ℕ}
    (hp : p.Prime) (hpOdd : p % 2 = 1) (_pLarge : 3 < p)
    (hG : ∀ x : G, p • x = 0)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ x, B x x = 0) (hAltD : ∀ x, D x x = 0)
    (u : G) (v w : G × K) (T : Set (G × K)) (negT : ∀ q ∈ T, -q ∈ T)
    (hPair : B u v.1 ≠ 0) (hLeaf : ∀ q ∈ T, B q.1 u = 0)
    (hSame : B u w.1 = B u v.1) (hShift : B w.1 v.1 ≠ 0)
    (rest : ∀ (L : AddSubgroup G) (f : (G × K) →+ (L × K)),
      (∀ q ∈ T, ∀ z ∈ T, B (f q).1.1 (f z).1.1 = B q.1 z.1) →
      HasCover (directionStep (productPairing (pullPairing B L.subtype) D) (f '' T))
        (active (productPairing (pullPairing B L.subtype) D) (f '' T))) :
    HasCover (directionStep (productPairing B D) (adjoinSigned w (adjoinSigned (u,0) (adjoinSigned v T))))
      (active (productPairing B D) (adjoinSigned w (adjoinSigned (u,0) (adjoinSigned v T)))) :=
  cover_product_pure_leaf_shifted_neighbor_odd hp hpOdd hG B D hAltB hAltD u v w T negT hPair
    hLeaf hSame hShift rest

end NonorthogonalSums

#print axioms NonorthogonalSums.cover_product_pure_leaf_shifted_neighbor
#print axioms NonorthogonalSums.cover_product_pure_leaf_shifted_neighbor_odd
#print axioms NonorthogonalSums.cover_product_pure_leaf_shifted_neighbor_preserving
#print axioms NonorthogonalSums.cover_product_pure_leaf_shifted_family_preserving
#print axioms NonorthogonalSums.cover_product_pure_leaf_shifted_family_with_probes_preserving
