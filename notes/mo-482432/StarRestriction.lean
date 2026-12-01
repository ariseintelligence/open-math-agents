import StarLane

namespace NonorthogonalSums

universe v

variable {G C V : Type*} {K : Type v} [AddCommGroup G] [AddCommGroup K] [AddCommGroup C] [AddCommGroup V]

/-- Extend a cover across an additive embedding when a single direction
detects the entire complement of its image. -/
theorem cover_extend_by_translation (f : V →+ G) (hf : Function.Injective f)
    (B : Pairing G C) (Q : Set G) (hQ : Q ⊆ Set.range f)
    (u : V) (hu : f u ∈ Q)
    (hOut : ∀ x ∉ Set.range f, B x (f u) ≠ 0)
    (hCover : HasCover (directionStep (pullPairing B f) (f ⁻¹' Q))
      (active (pullPairing B f) (f ⁻¹' Q))) :
    HasCover (directionStep B Q) (active B Q) := by
  let A := f '' active (pullPairing B f) (f ⁻¹' Q)
  let D := (Set.range f)ᶜ
  have coverA : HasCover (directionStep B Q) A := by
    apply hCover.image f hf
    rintro x _ ⟨q,hq,hb,rfl⟩
    exact ⟨f q,hq,hb,map_add f x q⟩
  have coverD : HasCover (directionStep B Q) D := by
    refine ⟨fun x => x + f u, ?_, ?_, ?_⟩
    · rintro x hx ⟨z,hz⟩
      apply hx
      refine ⟨z-u,?_⟩
      rw [map_sub,hz,add_sub_cancel_right]
    · intro _ _ _ _ h
      exact add_right_cancel h
    · intro x hx
      exact ⟨f u,hu,hOut x hx,rfl⟩
  have hDis : Disjoint A D := Set.disjoint_left.mpr (by
    rintro _ ⟨y,_,rfl⟩ hx
    exact hx ⟨y,rfl⟩)
  have hSet : A ∪ D = active B Q := by
    ext x
    constructor
    · rintro (⟨y,⟨q,hq,hb⟩,rfl⟩ | hx)
      · exact ⟨f q,hq,hb⟩
      · exact ⟨f u,hu,hOut x hx⟩
    · rintro ⟨q,hq,hb⟩
      by_cases hx : x ∈ Set.range f
      · obtain ⟨y,rfl⟩ := hx
        obtain ⟨z,rfl⟩ := hQ hq
        exact Or.inl ⟨y,⟨z,hq,hb⟩,rfl⟩
      · exact Or.inr hx
  rw [← hSet]
  exact coverA.union coverD hDis

/-- A direction orthogonal to the whole family in the second factor can
be treated as a pure first-factor direction after restriction and quotient.
The map on the remaining directions preserves their first components
and commutes with taking their negatives. -/
theorem cover_product_from_pure_models_preserving [Finite K] {p r : ℕ}
    (hK : ∀ x : K, r • x = 0) (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltD : ∀ x, D x x = 0) (u : G × K) (T : Set (G × K))
    (hOrth : ∀ q ∈ T, D u.2 q.2 = 0)
    (hSolve : ∀ (K' : Type v) [AddCommGroup K'] [Finite K'],
      (∀ x : K', r • x = 0) → ∀ (D' : Pairing K' (ZMod r)), (∀ x, D' x x = 0) →
      ∀ f : G × K → G × K', (∀ q ∈ T, (f q).1 = q.1) →
      (∀ q ∈ T, f (-q) = -(f q)) →
      (∀ q ∈ T, ∀ w ∈ T, D' (f q).2 (f w).2 = D q.2 w.2) →
      (∀ q ∈ T, q.2 = 0 → (f q).2 = 0) →
      HasCover (directionStep (productPairing B D') (adjoinSigned (u.1,0) (f '' T)))
        (active (productPairing B D') (adjoinSigned (u.1,0) (f '' T)))) :
    HasCover (directionStep (productPairing B D) (adjoinSigned u T))
      (active (productPairing B D) (adjoinSigned u T))
:= by
  classical
  let P := productPairing B D
  let Q := adjoinSigned u T
  let L := (D.flip u.2).ker
  let E : (G × L) →+ (G × K) := (AddMonoidHom.id G).prodMap L.subtype
  have hRev (q : G × K) (hq : q ∈ T) : q.2 ∈ L := by
    apply AddMonoidHom.mem_ker.mpr
    change D q.2 u.2 = 0
    rw [pairing_skew D hAltD q.2 u.2,hOrth q hq,neg_zero]
  have huL : u.2 ∈ L := AddMonoidHom.mem_ker.mpr (hAltD u.2)
  let U : G × L := (u.1,⟨u.2,huL⟩)
  have hU : E U = u := rfl
  have hInject : Function.Injective E := by
    intro x y h
    have h₁ := congrArg (fun z : G × K => z.1) h
    have h₂ := congrArg (fun z : G × K => z.2) h
    exact Prod.ext h₁ (Subtype.ext h₂)
  have hQ : Q ⊆ Set.range E := by
    rintro q (hq | rfl | rfl)
    · exact ⟨(q.1,⟨q.2,hRev q hq⟩),rfl⟩
    · exact ⟨U,hU⟩
    · exact ⟨-U,by rw [map_neg,hU]⟩
  have hOut (x : G × K) (hx : x ∉ Set.range E) : P x (E U) ≠ 0 := by
    intro he
    rw [hU] at he
    have he₂ := congrArg (fun y : ZMod p × ZMod r => y.2) he
    change D x.2 u.2 = 0 at he₂
    exact hx ⟨(x.1,⟨x.2,AddMonoidHom.mem_ker.mpr he₂⟩),rfl⟩
  apply cover_extend_by_translation E hInject P Q hQ U (hU.symm ▸ Or.inr (Or.inl rfl)) hOut
  let D' := pullPairing D L.subtype
  have Dalt (x : L) : D' x x = 0 := hAltD x.1
  have huRad : U.2 ∈ D'.ker := by
    apply AddMonoidHom.mem_ker.mpr
    ext y
    change D u.2 y.1 = 0
    have hy : D y.1 u.2 = 0 := AddMonoidHom.mem_ker.mp y.2
    rw [pairing_skew D hAltD u.2 y.1,hy,neg_zero]
  let ρ := QuotientAddGroup.mk' D'.ker
  let K' := L ⧸ D'.ker
  let π : (G × L) →+ (G × K') := (AddMonoidHom.id G).prodMap ρ
  let D'' := radicalPairing D' Dalt
  have huZero : ρ U.2 = 0 := by
    apply AddMonoidHom.mem_ker.mp
    rw [QuotientAddGroup.ker_mk']
    exact huRad
  have hπU : π U = (u.1,0) := Prod.ext rfl huZero
  let S := E ⁻¹' T
  let S' := π '' S
  have hEq : π '' (E ⁻¹' Q) = adjoinSigned (u.1,0) S' := by
    have hPre : E ⁻¹' Q = adjoinSigned U S := by
      have he := preimage_adjoinSigned E hInject U T
      rw [hU] at he
      exact he
    rw [hPre,image_adjoinSigned,hπU]
  let R := productPairing B D''
  apply cover_lift_pairing π (pullPairing P E) R (E ⁻¹' Q) (fun _ _ => rfl)
  rw [hEq]
  let f (q : G × K) : G × K' :=
    if h : q.2 ∈ L then π (q.1,⟨q.2,h⟩) else (q.1,0)
  have hF (q : G × K) (hq : q ∈ T) : f q = π (q.1,⟨q.2,hRev q hq⟩) := dif_pos (hRev q hq)
  have hFst (q : G × K) (hq : q ∈ T) : (f q).1 = q.1 := by
    rw [hF q hq]
    rfl
  have hFNeg (q : G × K) (hq : q ∈ T) : f (-q) = -(f q) := by
    have hh := hRev q hq
    have hn : (-q).2 ∈ L := L.neg_mem hh
    rw [hF q hq]
    change (if h : (-q).2 ∈ L then π ((-q).1,⟨(-q).2,h⟩) else ((-q).1,0)) =
      -π (q.1,⟨q.2,hh⟩)
    rw [dif_pos hn]
    exact map_neg π (q.1,⟨q.2,hh⟩)
  have hFPair (q : G × K) (hq : q ∈ T) (w : G × K) (hw : w ∈ T) :
      D'' (f q).2 (f w).2 = D q.2 w.2 := by
    rw [hF q hq,hF w hw]
    rfl
  have hFZero (q : G × K) (hq : q ∈ T) (hz : q.2 = 0) : (f q).2 = 0 := by
    rw [hF q hq]
    change ρ (⟨q.2,hRev q hq⟩ : L) = 0
    rw [show (⟨q.2,hRev q hq⟩ : L) = 0 from Subtype.ext hz,map_zero]
  have hImg : S' = f '' T := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨E x,hx,?_⟩
      rw [hF (E x) hx]
      rfl
    · rintro ⟨x,hx,rfl⟩
      exact ⟨(x.1,⟨x.2,hRev x hx⟩),hx,(hF x hx).symm⟩
  have hK' (x : K') : r • x = 0 := by
    obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective D'.ker x
    change r • ρ y = 0
    rw [← map_nsmul,show r • y = 0 from Subtype.ext (hK y.1),map_zero]
  rw [hImg]
  exact hSolve K' hK' D'' (radicalPairing_alt D' Dalt) f hFst hFNeg hFPair hFZero

theorem cover_product_from_pure_models [Finite K] {p r : ℕ}
    (hK : ∀ x : K, r • x = 0) (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltD : ∀ x, D x x = 0) (u : G × K) (T : Set (G × K))
    (hOrth : ∀ q ∈ T, D u.2 q.2 = 0)
    (hSolve : ∀ (K' : Type v) [AddCommGroup K'] [Finite K'],
      (∀ x : K', r • x = 0) → ∀ (D' : Pairing K' (ZMod r)), (∀ x, D' x x = 0) →
      ∀ f : G × K → G × K', (∀ q ∈ T, (f q).1 = q.1) →
      (∀ q ∈ T, f (-q) = -(f q)) →
      HasCover (directionStep (productPairing B D') (adjoinSigned (u.1,0) (f '' T)))
        (active (productPairing B D') (adjoinSigned (u.1,0) (f '' T)))) :
    HasCover (directionStep (productPairing B D) (adjoinSigned u T))
      (active (productPairing B D) (adjoinSigned u T)) := by
  apply cover_product_from_pure_models_preserving hK B D hAltD u T hOrth
  intro K' _ _ hAnn E hAlt f hFst hNeg _ _
  exact hSolve K' hAnn E hAlt f hFst hNeg

theorem cover_product_star [Finite G] [Finite K] {p r : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hpOdd : p % 2 = 1) (hrOdd : r % 2 = 1) (cop : p.Coprime r)
    (hG : ∀ x : G, p • x = 0) (hK : ∀ x : K, r • x = 0)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ x, B x x = 0) (hAltD : ∀ x, D x x = 0)
    (u : G × K) (T : Set (G × K)) (hNeg : ∀ q ∈ T, -q ∈ T)
    (hIso : ∀ q ∈ T, ∀ w ∈ T, B q.1 w.1 = 0)
    (hOrth : ∀ q ∈ T, D u.2 q.2 = 0)
    (v : G × K) (hv : v ∈ T) (hNonzero : B u.1 v.1 ≠ 0) :
    HasCover (directionStep (productPairing B D) (adjoinSigned u T))
      (active (productPairing B D) (adjoinSigned u T)) := by
  apply cover_product_from_pure_models hK B D hAltD u T hOrth
  intro K' _ _ hK' D' hAltD' f hFst hFNeg
  have hSign : ∀ q ∈ f '' T, -q ∈ f '' T := by
    rintro _ ⟨q,hq,rfl⟩
    exact ⟨-q,hNeg q hq,hFNeg q hq⟩
  have hStillIso : ∀ q ∈ f '' T, ∀ z ∈ f '' T, B q.1 z.1 = 0 := by
    rintro _ ⟨q,hq,rfl⟩ _ ⟨z,hz,rfl⟩
    simpa only [hFst q hq,hFst z hz] using hIso q hq z hz
  exact cover_product_pure_axis hp hr hpOdd hrOdd cop hG hK' B D' hAltB hAltD'
    u.1 (f '' T) hSign hStillIso (f v) ⟨v,hv,rfl⟩ (by simpa only [hFst v hv] using hNonzero)

end NonorthogonalSums

#print axioms NonorthogonalSums.cover_product_from_pure_models
#print axioms NonorthogonalSums.cover_product_from_pure_models_preserving
#print axioms NonorthogonalSums.cover_product_star
