import CoupledPlaneReduction

namespace NonorthogonalSums

variable {G K C I : Type*} [AddCommGroup G] [AddCommGroup K] [AddCommGroup C] [AddCommGroup I]

private theorem cover_translation_choice (P : Pairing G C) (Q : Set G) (A : Set G)
    (score : G →+ I) (u v : G) (hu : u ∈ Q) (hv : v ∈ Q)
    (hsu : score u = 0) (hsv : score v = 0)
    (hStayU : ∀ x ∈ A,x+u ∈ A) (hStayV : ∀ x ∈ A,x+v ∈ A)
    (hU : ∀ x ∈ A,score x ≠ 0 → P x u ≠ 0)
    (hV : ∀ x ∈ A,score x = 0 → P x v ≠ 0) :
    HasCover (directionStep P Q) A := by
  classical
  let f (x : G) := if score x = 0 then x+v else x+u
  have hF (x : G) : score (f x) = score x := by
    by_cases h : score x = 0 <;> simp [f,h,hsu,hsv]
  refine ⟨f,?_,?_,?_⟩
  · intro x hx
    by_cases hd : score x = 0
    · simpa only [f,if_pos hd] using hStayV x hx
    · simpa only [f,if_neg hd] using hStayU x hx
  · intro x _ y _ he
    have hEq := congrArg score he
    rw [hF,hF] at hEq
    change (if score x = 0 then x+v else x+u) = (if score y = 0 then y+v else y+u) at he
    rw [hEq] at he
    split at he <;> exact add_right_cancel he
  · intro x hx
    by_cases hd : score x = 0
    · exact ⟨v,hv,hV x hx hd,if_pos hd⟩
    · exact ⟨u,hu,hU x hx hd,if_neg hd⟩

private theorem cover_extend_with_complement {V : Type*} [AddCommGroup V]
    (f : V →+ G) (hf : Function.Injective f) (P : Pairing G C) (Q : Set G)
    (hQ : Q ⊆ Set.range f)
    (hOut : HasCover (directionStep P Q) (Set.range f)ᶜ)
    (hLocal : HasCover (directionStep (pullPairing P f) (f ⁻¹' Q))
      (active (pullPairing P f) (f ⁻¹' Q))) :
    HasCover (directionStep P Q) (active P Q) := by
  let A := f '' active (pullPairing P f) (f ⁻¹' Q)
  have hA : HasCover (directionStep P Q) A := by
    apply hLocal.image f hf
    rintro x _ ⟨q,hq,hb,rfl⟩
    exact ⟨f q,hq,hb,map_add f x q⟩
  have hDis : Disjoint A (Set.range f)ᶜ := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨y,_,rfl⟩ h
    exact h ⟨y,rfl⟩
  have hCov := hA.union hOut hDis
  have hSet : A ∪ (Set.range f)ᶜ = active P Q := by
    ext x
    constructor
    · intro hx
      obtain ⟨g,_,_,h⟩ := hCov
      obtain ⟨q,hq,hn,_⟩ := h x hx
      exact ⟨q,hq,hn⟩
    · intro hx
      by_cases he : x ∈ Set.range f
      · obtain ⟨y,rfl⟩ := he
        obtain ⟨q,hq,hB⟩ := hx
        obtain ⟨v,rfl⟩ := hQ hq
        exact Or.inl ⟨y,⟨v,hq,hB⟩,rfl⟩
      · exact Or.inr he
  rwa [← hSet]

private def balanceReading {p : ℕ} (a b : G →+ ZMod p) (s t : ZMod p) : G →+ ZMod p where
  toFun x := a x*s - t*b x
  map_zero' := by simp
  map_add' x y := by simp only [map_add]; ring

/-- A singular cross block can have affine test offsets outside its
direction span. Each nonzero offset supplies a translation choice.
On the joint kernel the two tests in each family are proportional. -/
theorem cover_signedQuad_coupled_rank_one {p r : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hpo : p % 2 = 1) (hro : r % 2 = 1) (cop : p.Coprime r)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ x,B x x = 0) (hAltD : ∀ x,D x x = 0) (u v w z : G × K)
    (hUV : B u.1 v.1 = 0) (hWZ : B w.1 z.1 = 0)
    (hUW : B u.1 w.1 ≠ 0) (hVW : B v.1 w.1 ≠ 0)
    (hDet : crossPairingDet B u.1 v.1 w.1 z.1 = 0)
    (hα : D u.2 v.2 ≠ 0) (hβ : D w.2 z.2 ≠ 0)
    (hU₁ : D u.2 w.2 = 0) (hU₂ : D u.2 z.2 = 0)
    (hV₁ : D v.2 w.2 = 0) (hV₂ : D v.2 z.2 = 0) :
    HasCover (directionStep (productPairing B D) (signedQuad u v w z))
      (active (productPairing B D) (signedQuad u v w z)) := by
  let φ := balanceReading (B v.1) (B u.1) (B u.1 w.1) (B v.1 w.1)
  let ψ := balanceReading (B.flip z.1) (B.flip w.1) (B u.1 w.1) (B u.1 z.1)
  let H := (φ.prod ψ).ker
  let F : H × K →+ G × K := H.subtype.prodMap (AddMonoidHom.id K)
  let P := productPairing B D
  let Q := signedQuad u v w z
  have hVU : B v.1 u.1 = 0 := by rw [pairing_skew B hAltB v.1 u.1,hUV,neg_zero]
  have hZW : B z.1 w.1 = 0 := by rw [pairing_skew B hAltB z.1 w.1,hWZ,neg_zero]
  have hd : B u.1 w.1 * B v.1 z.1 = B u.1 z.1 * B v.1 w.1 := sub_eq_zero.mp hDet
  have hdφ : B v.1 z.1 * B u.1 w.1 = B v.1 w.1 * B u.1 z.1 := by
    calc
      _ = B u.1 w.1 * B v.1 z.1 := mul_comm _ _
      _ = B u.1 z.1 * B v.1 w.1 := hd
      _ = _ := mul_comm _ _
  have hdψ : B v.1 z.1 * B u.1 w.1 = B u.1 z.1 * B v.1 w.1 :=
    (mul_comm _ _).trans hd
  have hm (x : G) : x ∈ H ↔ φ x = 0 ∧ ψ x = 0 := by
    rw [AddMonoidHom.mem_ker]
    exact Prod.ext_iff
  have huK : u.1 ∈ H := (hm _).mpr ⟨
    by simp [φ,balanceReading,hAltB,hVU],
    by simp [ψ,balanceReading,mul_comm]⟩
  have hvK : v.1 ∈ H := (hm _).mpr ⟨
    by simp [φ,balanceReading,hAltB,hUV],
    by simpa [ψ,balanceReading,sub_eq_zero] using hdψ⟩
  have hwK : w.1 ∈ H := (hm _).mpr ⟨
    by simp [φ,balanceReading],
    by simp [ψ,balanceReading,hAltB,hWZ]⟩
  have hzK : z.1 ∈ H := (hm _).mpr ⟨
    by simpa [φ,balanceReading,sub_eq_zero] using hdφ,
    by simp [ψ,balanceReading,hAltB,hZW]⟩
  let U : H × K := (⟨u.1,huK⟩,u.2)
  let V : H × K := (⟨v.1,hvK⟩,v.2)
  let W : H × K := (⟨w.1,hwK⟩,w.2)
  let Z : H × K := (⟨z.1,hzK⟩,z.2)
  have hInF : Function.Injective F := by
    intro x y h
    exact Prod.ext (Subtype.ext (congrArg (fun a : G × K => a.1) h))
      (congrArg (fun a : G × K => a.2) h)
  have hPreimage : F ⁻¹' Q = signedQuad U V W Z := by
    change F ⁻¹' adjoinSigned (F U) (adjoinSigned (F V) (adjoinSigned (F W)
      (adjoinSigned (F Z) ∅))) = _
    rw [preimage_adjoinSigned F hInF,preimage_adjoinSigned F hInF,preimage_adjoinSigned F hInF,
      preimage_adjoinSigned F hInF,Set.preimage_empty]
    rfl
  have hRange (x : G × K) : x ∈ Set.range F ↔ x.1 ∈ H := by
    constructor
    · rintro ⟨y,rfl⟩
      exact y.1.2
    · intro h
      exact ⟨(⟨x.1,h⟩,x.2),rfl⟩
  have hQ : Q ⊆ Set.range F := by
    rintro x ((((h | rfl | rfl) | rfl | rfl) | rfl | rfl) | rfl | rfl) <;> apply (hRange _).mpr
    · exact h.elim
    · exact hzK
    · exact H.neg_mem hzK
    · exact hwK
    · exact H.neg_mem hwK
    · exact hvK
    · exact H.neg_mem hvK
    · exact huK
    · exact H.neg_mem huK
  apply cover_extend_with_complement F hInF P Q hQ
  · let A : Set (G × K) := {x | φ x.1 ≠ 0}
    let E : Set (G × K) := {x | φ x.1 = 0 ∧ ψ x.1 ≠ 0}
    let scoreL := (B u.1).comp (AddMonoidHom.fst G K)
    let scoreR := (B.flip w.1).comp (AddMonoidHom.fst G K)
    have hA : HasCover (directionStep P Q) A := by
      refine cover_translation_choice P Q A scoreL u v (Or.inr (Or.inl rfl))
        (Or.inl (Or.inr (Or.inl rfl))) (hAltB _) hUV ?_ ?_ ?_ ?_
      · intro x hx
        change φ (x.1+u.1) ≠ 0
        rw [map_add,((hm _).mp huK).1,add_zero]
        exact hx
      · intro x hx
        change φ (x.1+v.1) ≠ 0
        rw [map_add,((hm _).mp hvK).1,add_zero]
        exact hx
      · intro x hx hd he
        have hh : B x.1 u.1 = 0 := congrArg Prod.fst he
        apply hd
        change B u.1 x.1 = 0
        rw [pairing_skew B hAltB u.1 x.1,hh,neg_zero]
      · intro x hx h0 he
        have hh : B x.1 v.1 = 0 := congrArg Prod.fst he
        have he' : B v.1 x.1 = 0 := by rw [pairing_skew B hAltB v.1 x.1,hh,neg_zero]
        apply hx
        change B v.1 x.1 * B u.1 w.1 - B v.1 w.1 * B u.1 x.1 = 0
        simp [he',show B u.1 x.1 = 0 from h0]
    have hE : HasCover (directionStep P Q) E := by
      refine cover_translation_choice P Q E scoreR w z (Or.inl (Or.inl (Or.inr (Or.inl rfl))))
        (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl rfl))))) (hAltB _) hZW ?_ ?_ ?_ ?_
      · intro x hx
        change φ (x.1+w.1) = 0 ∧ ψ (x.1+w.1) ≠ 0
        rw [map_add,map_add,((hm _).mp hwK).1,((hm _).mp hwK).2,add_zero,add_zero]
        exact hx
      · intro x hx
        change φ (x.1+z.1) = 0 ∧ ψ (x.1+z.1) ≠ 0
        rw [map_add,map_add,((hm _).mp hzK).1,((hm _).mp hzK).2,add_zero,add_zero]
        exact hx
      · intro x hx hd he
        exact hd (congrArg Prod.fst he)
      · intro x hx h0 he
        have hh : B x.1 z.1 = 0 := congrArg Prod.fst he
        apply hx.2
        change B x.1 z.1 * B u.1 w.1 - B u.1 z.1 * B x.1 w.1 = 0
        simp [hh,show B x.1 w.1 = 0 from h0]
    have hDis : Disjoint A E := by
      apply Set.disjoint_left.mpr
      intro x hx hy
      exact hx hy.1
    have hSet : (Set.range F)ᶜ = A ∪ E := by
      ext x
      simp only [Set.mem_compl_iff,hRange,hm,Set.mem_union,A,E,Set.mem_ofPred_eq]
      tauto
    rw [hSet]
    exact hA.union hE hDis
  · rw [hPreimage]
    let B' := pullPairing B H.subtype
    change HasCover (directionStep (productPairing B' D) (signedQuad U V W Z))
      (active (productPairing B' D) (signedQuad U V W Z))
    refine cover_signedQuad_coupled_rank_one_core hp hr hpo hro cop B' D
      (fun x => hAltB x.1) hAltD U V W Z hUV hWZ hUW hVW ?_ ?_ hα hβ hU₁ hU₂ hV₁ hV₂
    · intro x
      exact sub_eq_zero.mp ((hm _).mp x.2).1
    · intro x
      exact sub_eq_zero.mp ((hm _).mp x.2).2

theorem cover_signedQuad_coupled_planes {p r : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hpo : p % 2 = 1) (hro : r % 2 = 1) (cop : p.Coprime r)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ x,B x x = 0) (hAltD : ∀ x,D x x = 0) (u v w z : G × K)
    (hUV : B u.1 v.1 = 0) (hWZ : B w.1 z.1 = 0)
    (hUW : B u.1 w.1 ≠ 0) (hVW : B v.1 w.1 ≠ 0)
    (hα : D u.2 v.2 ≠ 0) (hβ : D w.2 z.2 ≠ 0)
    (hU₁ : D u.2 w.2 = 0) (hU₂ : D u.2 z.2 = 0)
    (hV₁ : D v.2 w.2 = 0) (hV₂ : D v.2 z.2 = 0) :
    HasCover (directionStep (productPairing B D) (signedQuad u v w z))
      (active (productPairing B D) (signedQuad u v w z)) := by
  by_cases hDet : crossPairingDet B u.1 v.1 w.1 z.1 = 0
  · exact cover_signedQuad_coupled_rank_one hp hr hpo hro cop B D hAltB hAltD u v w z
      hUV hWZ hUW hVW hDet hα hβ hU₁ hU₂ hV₁ hV₂
  · exact cover_signedQuad_coupled_full_rank hp hr hpo hro cop B D hAltB hAltD u v w z
      hUV hWZ hUW hVW hDet hα hβ hU₁ hU₂ hV₁ hV₂

open OMA.S_mo_482432

set_option maxHeartbeats 800000 in
/-- The original four-direction bound when one factor has the cross
pairings and the other consists of the two internal pairings. -/
theorem mo_482432_four_coupled_planes {p r n : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hpo : p % 2 = 1) (hro : r % 2 = 1) (cop : p.Coprime r)
    (P Q : Finset (Vec (p*r) n)) (u v w z : Vec (p*r) n) (hQ : Q = {u,v,w,z})
    (hUV : (ZMod.chineseRemainder cop (pairing u v)).1 = 0)
    (hWZ : (ZMod.chineseRemainder cop (pairing w z)).1 = 0)
    (hUW : (ZMod.chineseRemainder cop (pairing u w)).1 ≠ 0)
    (hVW : (ZMod.chineseRemainder cop (pairing v w)).1 ≠ 0)
    (hα : (ZMod.chineseRemainder cop (pairing u v)).2 ≠ 0)
    (hβ : (ZMod.chineseRemainder cop (pairing w z)).2 ≠ 0)
    (hU₁ : (ZMod.chineseRemainder cop (pairing u w)).2 = 0)
    (hU₂ : (ZMod.chineseRemainder cop (pairing u z)).2 = 0)
    (hV₁ : (ZMod.chineseRemainder cop (pairing v w)).2 = 0)
    (hV₂ : (ZMod.chineseRemainder cop (pairing v z)).2 = 0)
    (detects : ∀ x ∈ P,∃ q ∈ Q,pairing x q ≠ 0) :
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
    simp only [hFirst,hSecond] at hUV hWZ hUW hVW hα hβ hU₁ hU₂ hV₁ hV₂
    exact cover_signedQuad_coupled_planes hp hr hpo hro cop B D matrixPairing_alt matrixPairing_alt
      (f u) (f v) (f w) (f z) hUV hWZ hUW hVW hα hβ hU₁ hU₂ hV₁ hV₂

end NonorthogonalSums

#print axioms NonorthogonalSums.cover_signedQuad_coupled_rank_one
#print axioms NonorthogonalSums.cover_signedQuad_coupled_planes
#print axioms NonorthogonalSums.mo_482432_four_coupled_planes
