import SecondSupportReduction

namespace NonorthogonalSums

open OMA.S_mo_482432

private theorem cover_indexed_signed_of_original {I : Type*} [Fintype I] {m n : ℕ} [NeZero m]
    (q : I → Vec m n)
    (bound : ∀ P : Finset (Vec m n), (∀ x ∈ P,∃ i,pairing x (q i) ≠ 0) →
      P.card ≤ (values P (Finset.univ.image q)).ncard) :
    HasCover (directionStep matrixPairing (indexedSignedDirections q))
      (active matrixPairing (indexedSignedDirections q)) := by
  classical
  let B : Pairing (Vec m n) (ZMod m) := matrixPairing
  let Q := indexedSignedDirections q
  change HasCover (directionStep B Q) (active B Q)
  apply HasCover.of_hall
  · rintro x _ y ⟨v,hv,hd,rfl⟩
    have hZero : B v v = 0 := matrixPairing_alt v
    exact ⟨v,hv,by simpa only [map_add,AddMonoidHom.add_apply,hZero,add_zero] using hd⟩
  · intro P hP
    have hDetect : ∀ x ∈ P,∃ i,pairing x (q i) ≠ 0 := by
      intro x hx
      obtain ⟨v,⟨i,h | h⟩,hv⟩ := hP hx
      · rw [h] at hv
        exact ⟨i,hv⟩
      · rw [h,map_neg,neg_ne_zero] at hv
        exact ⟨i,hv⟩
    let N := HasCover.neighbors (directionStep B Q) P
    have hSub : values P (Finset.univ.image q) ⊆ (N : Set (Vec m n)) := by
      rintro x ⟨y,hy,v,hv,hd,h | h⟩
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,y,hy,q i,⟨i,Or.inl rfl⟩,hd,h⟩
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
        change B y (q i) ≠ 0 at hd
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,y,hy,-q i,⟨i,Or.inr rfl⟩,
            by simpa only [map_neg,neg_ne_zero] using hd,h.trans (sub_eq_add_neg _ _)⟩
    exact (bound P hDetect).trans (by simpa only [Set.ncard_coe_finset] using Set.ncard_le_ncard hSub)

set_option maxHeartbeats 1600000 in
private theorem bounded_support_cover_from_original {G : Type*} [AddCommGroup G] [DecidableEq G]
    {p r k : ℕ} (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r)
    (small : ∀ n (P A T : Finset (Vec (p*r) n)), A.card ≤ k → T.card ≤ A.card →
      (∀ x ∈ A ∪ T,∀ y ∈ T,(ZMod.chineseRemainder cop (pairing x y)).2 = 0) →
      (∀ x ∈ P,∃ q ∈ A ∪ T,pairing x q ≠ 0) → P.card ≤ (values P (A ∪ T)).ncard)
    (B : Pairing G (ZMod (p*r))) (alt : ∀ x,B x x = 0)
    (A T : Finset G) (hA : A.card ≤ k) (hT : T.card ≤ A.card)
    (outside : ∀ x ∈ A ∪ T,∀ y ∈ T,(ZMod.chineseRemainder cop (B x y)).2 = 0) :
    HasCover (directionStep B (signedDirectionsOfFinset (A ∪ T)))
      (active B (signedDirectionsOfFinset (A ∪ T))) := by
  classical
  let m := p*r
  let : NeZero m := ⟨mul_ne_zero hp.ne_zero hr.ne_zero⟩
  have hm : 1 < m := by
    change 1 < p*r
    have hp' := hp.two_le
    have hr' := hr.two_le
    nlinarith
  let : Nontrivial (ZMod m) := ZMod.nontrivial_iff.mpr hm.ne'
  let Q := A ∪ T
  let s := Q.card
  let e : Q ≃ Fin s := Fintype.equivFinOfCardEq (Fintype.card_coe Q)
  let g (i : Fin s) : G := (e.symm i).1
  let M (i j : Fin s) : ZMod m := B (g i) (g j)
  have hM0 (i : Fin s) : M i i = 0 := alt (g i)
  have hMskew (i j : Fin s) : M i j = -M j i := pairing_skew B alt (g i) (g j)
  let z := canonicalProfileEmbed m s
  let q (i : Fin s) := z (skewMatrixDirections M i)
  have hEq (i j : Fin s) : pairing (q i) (q j) = M i j := by
    change pairing (z (skewMatrixDirections M i)) (z (skewMatrixDirections M j)) = M i j
    rw [canonicalProfileEmbed_pairing,skewMatrixDirections_pairing M hM0 hMskew]
  have hInj : Function.Injective q := by
    intro i j he
    by_contra hij
    have ht := (canonicalProfileEmbed_injective (m := m) (k := s)) he
    have hOne := congrArg (fun t : (Fin s → ZMod m) × (Fin s → ZMod m) => t.1 i) ht
    change (if i = i then (1 : ZMod m) else 0) = (if i = j then 1 else 0) at hOne
    simp [hij] at hOne
  have hFull : Function.Surjective (directionProfile matrixPairing q) := by
    intro x
    obtain ⟨w,hw⟩ := skewMatrixDirections_full M x
    refine ⟨z w,?_⟩
    funext i
    change pairing (z w) (z (skewMatrixDirections M i)) = x i
    rw [canonicalProfileEmbed_pairing]
    exact congrFun hw i
  let f (x : G) : Vec m (s*3) := if hx : x ∈ Q then q (e ⟨x,hx⟩) else 0
  have hF (x : G) (hx : x ∈ Q) : f x = q (e ⟨x,hx⟩) := dif_pos hx
  have hFInj : Set.InjOn f (Q : Set G) := by
    intro x hx y hy he
    rw [hF x hx,hF y hy] at he
    exact congrArg Subtype.val (e.injective (hInj he))
  have hAllF (i : Fin s) : f (g i) = q i := by
    rw [hF (g i) (e.symm i).2]
    exact congrArg q (e.apply_symm_apply i)
  have hValues (x : G) (hx : x ∈ Q) (y : G) (hy : y ∈ Q) :
      pairing (f x) (f y) = B x y := by
    rw [hF x hx,hF y hy,hEq]
    simp only [M,g,e.symm_apply_apply]
  let A' := A.image f
  let T' := T.image f
  have hQC : Finset.univ.image q = A' ∪ T' := by
    change Finset.univ.image q = A.image f ∪ T.image f
    rw [← Finset.image_union]
    change Finset.univ.image q = Q.image f
    ext x
    constructor
    · intro hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨g i,(e.symm i).2,hAllF i⟩
    · intro hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      rw [hF y hy]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hA' : A'.card = A.card :=
    Finset.card_image_of_injOn (fun x hx y hy =>
      hFInj (Finset.mem_union_left _ hx) (Finset.mem_union_left _ hy))
  have hT' : T'.card = T.card :=
    Finset.card_image_of_injOn (fun x hx y hy =>
      hFInj (Finset.mem_union_right _ hx) (Finset.mem_union_right _ hy))
  have hOutside' : ∀ x ∈ A' ∪ T',∀ y ∈ T',
      (ZMod.chineseRemainder cop (pairing x y)).2 = 0 := by
    intro x hx y hy
    have hx' : x ∈ Q.image f := by
      change x ∈ A.image f ∪ T.image f at hx
      rwa [← Finset.image_union] at hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx'
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    rw [hValues a ha b (Finset.mem_union_right _ hb)]
    exact outside a ha b hb
  have hC : HasCover (directionStep matrixPairing (indexedSignedDirections q))
      (active matrixPairing (indexedSignedDirections q)) := by
    apply cover_indexed_signed_of_original q
    intro P detect
    rw [hQC]
    apply small (s*3) P A' T' (hA' ▸ hA) (by rwa [hT',hA']) hOutside'
    intro x hx
    obtain ⟨i,hi⟩ := detect x hx
    exact ⟨q i,hQC ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i),hi⟩
  have hProfile := cover_of_surjective_profiles matrixPairing matrixPairing_alt q hFull hC
  have hMtx : (fun i j => matrixPairing (q i) (q j)) = M := funext (fun i => funext (hEq i))
  rw [hMtx] at hProfile
  have hLift := cover_from_direction_matrix B g hProfile
  have hSigned : indexedSignedDirections g = signedDirectionsOfFinset Q := by
    ext x
    constructor
    · rintro ⟨i,h⟩
      exact ⟨g i,(e.symm i).2,h⟩
    · rintro ⟨y,hy,h⟩
      exact ⟨e ⟨y,hy⟩,by simpa only [g,e.symm_apply_apply] using h⟩
  rwa [hSigned] at hLift

set_option maxHeartbeats 1000000 in
/-- For the original inequality, when the second-prime support is confined
to a core of at most `k` directions, it suffices to prove the same
inequality with at most one outside direction per core direction. -/
theorem mo_482432_two_prime_reduce_second_support
    {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r)
    (hpOdd : p % 2 = 1) (hrOdd : r % 2 = 1) (k : ℕ)
    (small : ∀ n (P A T : Finset (Vec (p*r) n)), A.card ≤ k → T.card ≤ A.card →
      (∀ x ∈ A ∪ T,∀ y ∈ T,(ZMod.chineseRemainder cop (pairing x y)).2 = 0) →
      (∀ x ∈ P,∃ q ∈ A ∪ T,pairing x q ≠ 0) → P.card ≤ (values P (A ∪ T)).ncard)
    {n : ℕ} (P A T : Finset (Vec (p*r) n)) (hA : A.card ≤ k)
    (outside : ∀ x ∈ A ∪ T,∀ y ∈ T,(ZMod.chineseRemainder cop (pairing x y)).2 = 0)
    (detect : ∀ x ∈ P,∃ q ∈ A ∪ T,pairing x q ≠ 0) :
    P.card ≤ (values P (A ∪ T)).ncard := by
  classical
  let : NeZero (p*r) := ⟨mul_ne_zero hp.ne_zero hr.ne_zero⟩
  apply matrix_values_bound_of_cover P (A ∪ T) (signedDirectionsOfFinset (A ∪ T))
    (fun _ => Iff.rfl) ?_ detect
  apply cover_from_bounded_second_support hp hr cop hpOdd hrOdd k ?_ matrixPairing matrixPairing_alt A T hA outside
  intro G _ _ _ B alt A T hA hT hSecond
  exact bounded_support_cover_from_original hp hr cop small B alt A T hA hT hSecond

end NonorthogonalSums

#print axioms NonorthogonalSums.mo_482432_two_prime_reduce_second_support
