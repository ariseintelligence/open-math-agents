import FourColorClassification
import FourSplittablePair
import CoupledDependent
import ComplementaryPathModel
import CrossedMatchingReduction
import TwoPrimeCore

namespace NonorthogonalSums

def supportColor {p r : ℕ} (a : ZMod p) (b : ZMod r) : Fin 3 :=
  if a = 0 then if b = 0 then 0 else 2 else 1

theorem supportColor_first {p r : ℕ} (a : ZMod p) (b : ZMod r) :
    supportColor a b = 1 ↔ a ≠ 0 := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [supportColor,ha,hb]

theorem supportColor_second {p r : ℕ} (a : ZMod p) (b : ZMod r) (h : a = 0 ∨ b = 0) :
    supportColor a b = 2 ↔ b ≠ 0 := by
  rcases h with ha | hb
  · by_cases h0 : b = 0 <;> simp [supportColor,ha,h0]
  · by_cases h0 : a = 0 <;> simp [supportColor,hb,h0]

variable {G K : Type*} [AddCommGroup G] [AddCommGroup K] {p r : ℕ}

def productSupport (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r)) (u v : G × K) : Fin 3 :=
  supportColor (B u.1 v.1) (D u.2 v.2)

private def revaluePairing {A C D : Type*} [AddCommGroup A] [AddCommGroup C] [AddCommGroup D]
    (f : C →+ D) (B : Pairing A C) : Pairing A D where
  toFun x := f.comp (B x)
  map_zero' := by ext y; simp
  map_add' x y := by ext z; simp

set_option maxHeartbeats 1000000 in
private theorem cover_four_split_prime [Finite G] [Finite K]
    (hp : p.Prime) (hr : r.Prime) (hpo : p % 2 = 1) (hro : r % 2 = 1) (cop : p.Coprime r)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ x,B x x = 0) (hAltD : ∀ x,D x x = 0) (u v w z : G × K)
    (huv : B u.1 v.1 ≠ 0) (hDuv : D u.2 v.2 = 0)
    (hU₁ : D u.2 w.2 = 0) (hU₂ : D u.2 z.2 = 0)
    (hV₁ : D v.2 w.2 = 0) (hV₂ : D v.2 z.2 = 0) :
    HasCover (directionStep (productPairing B D) (signedQuad u v w z))
      (active (productPairing B D) (signedQuad u v w z)) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero r := ⟨hr.ne_zero⟩
  let : NeZero (p*r) := ⟨mul_ne_zero hp.ne_zero hr.ne_zero⟩
  let E := (ZMod.chineseRemainder cop).toAddEquiv
  let P := productPairing B D
  let A := revaluePairing E.symm.toAddMonoidHom P
  let Q := signedQuad u v w z
  have hE (x y : G × K) : E (A x y) = (B x.1 y.1,D x.2 y.2) :=
    E.apply_symm_apply _
  have hAlt (x : G × K) : A x x = 0 := by
    apply E.injective
    rw [hE,hAltB,hAltD,map_zero]
    rfl
  have hOrd : addOrderOf (A u v) = p := by
    rw [crt_two_prime_addOrder hp hr cop]
    change (if (E (A u v)).1 = 0 then 1 else p) * (if (E (A u v)).2 = 0 then 1 else r) = p
    simp [hE,huv,hDuv]
  have hTest (x y : G × K) : P x y = 0 ↔ A x y = 0 := by
    change P x y = 0 ↔ E.symm (P x y) = 0
    constructor
    · intro h
      rw [h,map_zero]
    · intro h
      exact E.symm.injective (h.trans (map_zero _).symm)
  have hN : A u v ≠ 0 := fun h => huv (congrArg Prod.fst ((hTest u v).mpr h))
  have hKill (x y : G × K) (h : D y.2 x.2 = 0) : addOrderOf (A u v) • A x y = 0 := by
    have hdy : D x.2 y.2 = 0 := by rw [pairing_skew D hAltD x.2 y.2,h,neg_zero]
    apply E.injective
    rw [map_nsmul,map_zero,hE,hOrd,hdy]
    exact Prod.ext (ZModModule.char_nsmul_eq_zero p _) (nsmul_zero p)
  have h := cover_signedQuad_splittable_pair (zmod_addOrder_odd (by simp [Nat.mul_mod,hpo,hro]))
    A hAlt u v w z hN (hKill w u hU₁) (hKill w v hV₁) (hKill z u hU₂) (hKill z v hV₂)
  have hSet : active A Q = active P Q := by
    ext x
    constructor
    · rintro ⟨q,hq,hn⟩
      exact ⟨q,hq,fun h => hn ((hTest x q).mp h)⟩
    · rintro ⟨q,hq,hn⟩
      exact ⟨q,hq,fun h => hn ((hTest x q).mpr h)⟩
  rw [← hSet]
  exact h.mono_rel (by rintro x y ⟨q,hq,hn,he⟩; exact ⟨q,hq,fun h => hn ((hTest x q).mp h),he⟩)

theorem cover_four_local_colors [Finite G] [Finite K]
    (hp : p.Prime) (hr : r.Prime) (hpo : p % 2 = 1) (hro : r % 2 = 1) (cop : p.Coprime r)
    (hG : ∀ x : G,p • x = 0) (hK : ∀ y : K,r • y = 0)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ x,B x x = 0) (hAltD : ∀ x,D x x = 0) (u v w z : G × K)
    (hExclusive : ∀ x ∈ signedQuad u v w z,∀ y ∈ signedQuad u v w z,B x.1 y.1 = 0 ∨ D x.2 y.2 = 0)
    (hRules : coveredFourColors (productSupport B D u v) (productSupport B D u w)
      (productSupport B D u z) (productSupport B D v w) (productSupport B D v z) (productSupport B D w z)) :
    HasCover (directionStep (productPairing B D) (signedQuad u v w z))
      (active (productPairing B D) (signedQuad u v w z)) := by
  let Q := signedQuad u v w z
  have hu : u ∈ Q := Or.inr (Or.inl rfl)
  have hv : v ∈ Q := Or.inl (Or.inr (Or.inl rfl))
  have hw : w ∈ Q := Or.inl (Or.inl (Or.inr (Or.inl rfl)))
  have hz : z ∈ Q := Or.inl (Or.inl (Or.inl (Or.inr (Or.inl rfl))))
  have colorFirst (x y : G × K) : productSupport B D x y = 1 ↔ B x.1 y.1 ≠ 0 := supportColor_first _ _
  have colorSecond (x y : G × K) (hx : x ∈ Q) (hy : y ∈ Q) :
      productSupport B D x y = 2 ↔ D x.2 y.2 ≠ 0 := supportColor_second _ _ (hExclusive x hx y hy)
  simp only [coveredFourColors,ne_eq,colorFirst,colorSecond u v hu hv,colorSecond u w hu hw,colorSecond u z hu hz,
    colorSecond v w hv hw,colorSecond v z hv hz,colorSecond w z hw hz,not_not] at hRules
  rcases hRules with h | h | h | h | h | h
  · rcases h with ⟨he,hvw,hvz,huv,huw,huz⟩
    exact cover_product_signedQuad_leaf hp hr hpo hro cop hG hK B D hAltB hAltD u v w z
      he (by rw [pairing_skew B hAltB w.1 v.1,hvw,neg_zero])
      (by rw [pairing_skew B hAltB z.1 v.1,hvz,neg_zero]) huv huw huz
  · rcases h with ⟨huv,hwz,huw,huvR,huwR,huzR,hvwR,hvzR⟩
    exact cover_product_signedQuad_isotropic_cross hp hr hpo hro cop hG hK B D hAltB hAltD u v w z
      huv hwz huw huvR huwR huzR hvwR hvzR
  · rcases h with ⟨huw,hvz,huz,hvw,hwz,huzR,hvwR,huvR,huwR,hvzR,hwzR⟩
    exact cover_signedQuad_crossed_matchings hp hr hpo hro cop B D hAltB hAltD u v w z
      huw hvz huzR hvwR huz hvw hwz huvR huwR hvzR hwzR
  · rcases h with ⟨huv,hwz,huw,hvw,huvR,hwzR,huwR,huzR,hvwR,hvzR⟩
    exact cover_signedQuad_coupled_planes hp hr hpo hro cop B D hAltB hAltD u v w z
      huv hwz huw hvw huvR hwzR huwR huzR hvwR hvzR
  · rcases h with ⟨huw,hvz,hwz,huv,huz,hvw,huzR,hvwR,huwR,hvzR,hwzR⟩
    exact cover_signedQuad_complementary_paths hp hr hpo hro cop B D hAltB hAltD u v w z
      huw hvz hwz huzR hvwR huv huz hvw huwR hvzR hwzR
  · rcases h with ⟨huv,huwR,huzR,hvwR,hvzR⟩
    exact cover_four_split_prime hp hr hpo hro cop B D hAltB hAltD u v w z huv
      ((hExclusive u hu v hv).resolve_left huv) huwR huzR hvwR hvzR

private theorem productSupport_symm (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ x,B x x = 0) (hAltD : ∀ x,D x x = 0) (x y : G × K) :
    productSupport B D x y = productSupport B D y x := by
  unfold productSupport
  rw [pairing_skew B hAltB x.1 y.1,pairing_skew D hAltD x.2 y.2]
  simp only [supportColor,neg_eq_zero]

private theorem supportColor_flip (a : ZMod p) (b : ZMod r) (h : a = 0 ∨ b = 0) :
    fourEdgeRecolor true (supportColor a b) = supportColor b a := by
  rcases h with ha | hb
  · by_cases hb : b = 0 <;> simp [fourEdgeRecolor,supportColor,ha,hb]
  · by_cases ha : a = 0 <;> simp [fourEdgeRecolor,supportColor,ha,hb]

theorem cover_four_mixed_product [Finite G] [Finite K]
    (hp : p.Prime) (hr : r.Prime) (hpo : p % 2 = 1) (hro : r % 2 = 1) (cop : p.Coprime r)
    (hG : ∀ x : G,p • x = 0) (hK : ∀ y : K,r • y = 0)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ x,B x x = 0) (hAltD : ∀ x,D x x = 0) (q : Fin 4 → G × K)
    (hExclusive : ∀ i j,B (q i).1 (q j).1 = 0 ∨ D (q i).2 (q j).2 = 0)
    (hFirst : ∃ i j,B (q i).1 (q j).1 ≠ 0) (hSecond : ∃ i j,D (q i).2 (q j).2 ≠ 0) :
    HasCover (directionStep (productPairing B D) (indexedSignedDirections q))
      (active (productPairing B D) (indexedSignedDirections q)) := by
  let C (i j : Fin 4) := productSupport B D (q i) (q j)
  let a : Fin 6 → Fin 3 := ![C 0 1,C 0 2,C 0 3,C 1 2,C 1 3,C 2 3]
  have hSym (i j : Fin 4) : C i j = C j i := productSupport_symm B D hAltB hAltD _ _
  have hEdge (i j : Fin 4) : fourEdgeAt a i j = C i j := by
    fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact hSym 0 1
    | exact hSym 0 2
    | exact hSym 0 3
    | exact hSym 1 2
    | exact hSym 1 3
    | exact hSym 2 3
    | simp [fourEdgeAt,C,productSupport,supportColor,hAltB,hAltD]
  have hColor₁ : ∃ k,a k = 1 := by
    obtain ⟨i,j,h⟩ := hFirst
    have hC : C i j = 1 := (supportColor_first _ _).mpr h
    rw [← hEdge] at hC
    rcases fourEdgeAt_digit a i j with hE | ⟨k,hE⟩
    · rw [hE] at hC
      exact ((by decide : (0 : Fin 3) ≠ 1) hC).elim
    · exact ⟨k,hE.symm.trans hC⟩
  have hColor₂ : ∃ k,a k = 2 := by
    obtain ⟨i,j,h⟩ := hSecond
    have hC : C i j = 2 := (supportColor_second _ _ (hExclusive i j)).mpr h
    rw [← hEdge] at hC
    rcases fourEdgeAt_digit a i j with hE | ⟨k,hE⟩
    · rw [hE] at hC
      exact ((by decide : (0 : Fin 3) ≠ 2) hC).elim
    · exact ⟨k,hE.symm.trans hC⟩
  obtain ⟨row,swap,hRules⟩ := four_color_classification a hColor₁ hColor₂
  let f := fourOrderRows row
  let u := q (f 0)
  let v := q (f 1)
  let w := q (f 2)
  let z := q (f 3)
  have hEta : (![u,v,w,z] : Fin 4 → G × K) = q ∘ f := by
    funext i
    fin_cases i <;> rfl
  have hDirs : indexedSignedDirections q = signedQuad u v w z := by
    rw [← indexed_signed_quad,hEta]
    ext x
    constructor
    · rintro ⟨i,hi⟩
      obtain ⟨j,rfl⟩ := (fourOrderRows_bijective row).2 i
      exact ⟨j,hi⟩
    · rintro ⟨i,hi⟩
      exact ⟨f i,hi⟩
  have hEx (x : G × K) (hx : x ∈ signedQuad u v w z)
      (y : G × K) (hy : y ∈ signedQuad u v w z) : B x.1 y.1 = 0 ∨ D x.2 y.2 = 0 := by
    rw [← hDirs] at hx hy
    obtain ⟨i,hi | hi⟩ := hx <;> obtain ⟨j,hj | hj⟩ := hy <;> rw [hi,hj] <;>
      simpa only [Prod.fst_neg,Prod.snd_neg,map_neg,AddMonoidHom.neg_apply,neg_eq_zero] using hExclusive i j
  rw [hDirs]
  cases swap
  · exact cover_four_local_colors hp hr hpo hro cop hG hK B D hAltB hAltD u v w z hEx
      (by simpa only [colorAfter,hEdge,fourEdgeRecolor,Bool.false_eq_true,if_false] using hRules)
  · let E : (K × G) ≃+ (G × K) := AddEquiv.prodComm
    apply cover_via_zero_equiv E (productPairing D B) (productPairing B D) (signedQuad u v w z)
    · intro x y
      exact ⟨fun h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h),
        fun h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)⟩
    · have hPre : E ⁻¹' signedQuad u v w z =
          signedQuad (E.symm u) (E.symm v) (E.symm w) (E.symm z) := by
        change E ⁻¹' adjoinSigned u (signedTriple v w z) = _
        rw [preimage_adjoinSigned_equiv,preimage_signedTriple]
        rfl
      rw [hPre]
      have hSwap (i j : Fin 4) : fourEdgeRecolor true (C (f i) (f j)) =
          productSupport D B (E.symm (q (f i))) (E.symm (q (f j))) :=
        supportColor_flip _ _ (hExclusive (f i) (f j))
      apply cover_four_local_colors hr hp hro hpo cop.symm hK hG D B hAltD hAltB
      · intro x hx y hy
        rw [← hPre] at hx hy
        exact (hEx (E x) hx (E y) hy).symm
      · dsimp only [f] at hSwap
        simpa only [colorAfter,hEdge,hSwap] using hRules

end NonorthogonalSums

#print axioms NonorthogonalSums.cover_four_local_colors
#print axioms NonorthogonalSums.cover_four_mixed_product
