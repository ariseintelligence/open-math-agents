import CanonicalProfileRealization
import FourPrimeTheorem

namespace NonorthogonalSums

variable {G K : Type*} [AddCommGroup G] [AddCommGroup K] {p r k : ℕ}

theorem cover_product_at_most_four
    (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r) (hpo : p % 2 = 1) (hro : r % 2 = 1)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ x,B x x = 0) (hAltD : ∀ x,D x x = 0) (q : Fin k → G × K) (hk : k ≤ 4) :
    HasCover (directionStep (productPairing B D) (indexedSignedDirections q))
      (active (productPairing B D) (indexedSignedDirections q)) := by
  let : NeZero (p*r) := ⟨mul_ne_zero hp.ne_zero hr.ne_zero⟩
  let E := (ZMod.chineseRemainder cop).toAddEquiv
  let P := productPairing B D
  let M (i j : Fin k) := E.symm (P (q i) (q j))
  have hAlt (x : G × K) : P x x = 0 := Prod.ext (hAltB x.1) (hAltD x.2)
  have hDiag (i : Fin k) : M i i = 0 := by
    change E.symm (P (q i) (q i)) = 0
    rw [hAlt,map_zero]
  have hSkew (i j : Fin k) : M i j = -M j i := by
    change E.symm (P (q i) (q j)) = -E.symm (P (q j) (q i))
    rw [pairing_skew P hAlt (q i) (q j),map_neg]
  have h := skew_profiles_of_bounded_original
    (fun X Y hY => mo_482432_two_prime_at_most_four hp hr cop hpo hro X Y (hY.trans hk))
    M hDiag hSkew
  apply cover_from_direction_matrix P q
  exact cover_of_profile_transport (Equiv.refl _) E.symm _ M (fun _ _ => rfl) h

theorem image_indexed_signed_of_neg {A J : Type*} [AddCommGroup A] {I : Type*}
    [AddCommGroup J] (q : I → A) (f : A → J)
    (hNeg : ∀ i,f (-q i) = -f (q i)) :
    f '' indexedSignedDirections q = indexedSignedDirections (f ∘ q) := by
  ext x
  constructor
  · rintro ⟨y,⟨i,rfl | rfl⟩,rfl⟩
    · exact ⟨i,Or.inl rfl⟩
    · exact ⟨i,Or.inr (hNeg i)⟩
  · rintro ⟨i,hi | hi⟩
    · exact ⟨q i,⟨i,Or.inl rfl⟩,hi.symm⟩
    · exact ⟨-q i,⟨i,Or.inr rfl⟩,(hNeg i).trans hi.symm⟩

/-- Remove one direction whose second-prime pairings all vanish, using
another direction with no other first-prime pairing as an axis. -/
theorem cover_product_leaf_plus_at_most_four [Finite G] [Finite K]
    (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r) (hpo : p % 2 = 1) (hro : r % 2 = 1)
    (hG : ∀ x : G,p • x = 0) (hK : ∀ y : K,r • y = 0)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ x,B x x = 0) (hAltD : ∀ x,D x x = 0)
    (u : G × K) (q : Fin k → G × K) (i : Fin k) (hk : k ≤ 4)
    (hAxis : B u.1 (q i).1 ≠ 0) (hLane : ∀ j,B (q j).1 (q i).1 = 0)
    (hOrth : ∀ j,D u.2 (q j).2 = 0) :
    HasCover (directionStep (productPairing B D) (adjoinSigned u (indexedSignedDirections q)))
      (active (productPairing B D) (adjoinSigned u (indexedSignedDirections q))) := by
  let T := indexedSignedDirections q
  have hT (j : Fin k) : q j ∈ T := ⟨j,Or.inl rfl⟩
  have hNeg : ∀ z ∈ T,-z ∈ T := by
    rintro z ⟨j,rfl | rfl⟩
    · exact ⟨j,Or.inr rfl⟩
    · exact ⟨j,Or.inl (neg_neg _)⟩
  have hU : ∀ z ∈ T,D u.2 z.2 = 0 := by
    rintro z ⟨j,rfl | rfl⟩
    · exact hOrth j
    · simpa only [Prod.snd_neg,map_neg,neg_eq_zero] using hOrth j
  apply cover_product_from_pure_models hK B D hAltD u T hU
  intro K' _ _ hK' D' hAltD' f hFst hFNeg
  refine cover_product_pure_axis_from_lane hp hr hpo hro cop hG hK' B D' hAltB hAltD'
    u.1 (f '' T) ?_ (f (q i)) ⟨q i,hT i,rfl⟩ ?_ ?_ ?_
  · rintro z ⟨a,ha,rfl⟩
    exact ⟨-a,hNeg a ha,hFNeg a ha⟩
  · simpa only [hFst (q i) (hT i)] using hAxis
  · rintro z ⟨a,ha,rfl⟩
    simp only [hFst a ha,hFst (q i) (hT i)]
    obtain ⟨j,rfl | rfl⟩ := ha
    · exact hLane j
    · simpa only [Prod.fst_neg,map_neg,AddMonoidHom.neg_apply,neg_eq_zero] using hLane j
  · intro H g _
    have hImage : g '' (f '' T) = indexedSignedDirections (g ∘ f ∘ q) := by
      rw [Set.image_image]
      exact image_indexed_signed_of_neg q (g ∘ f) (fun j => by
        change g (f (-q j)) = -g (f (q j))
        rw [hFNeg (q j) (hT j),map_neg])
    rw [hImage]
    exact cover_product_at_most_four hp hr cop hpo hro (pullPairing B H.subtype) D'
      (fun x => hAltB x.1) hAltD' (g ∘ f ∘ q) hk

open OMA.S_mo_482432

set_option maxHeartbeats 1000000 in
theorem mo_482432_five_with_leaf
    (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r) (hpo : p % 2 = 1) (hro : r % 2 = 1)
    {n : ℕ} (P Q : Finset (Vec (p*r) n)) (u : Vec (p*r) n) (q : Fin 4 → Vec (p*r) n)
    (hQ : Q = insert u (Finset.univ.image q))
    (i : Fin 4) (hAxis : (ZMod.chineseRemainder cop (pairing u (q i))).1 ≠ 0)
    (hLane : ∀ j,(ZMod.chineseRemainder cop (pairing (q j) (q i))).1 = 0)
    (hOrth : ∀ j,(ZMod.chineseRemainder cop (pairing u (q j))).2 = 0)
    (hDetect : ∀ x ∈ P,∃ w ∈ Q,pairing x w ≠ 0) :
    P.card ≤ (values P Q).ncard := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero r := ⟨hr.ne_zero⟩
  let : NeZero (p*r) := ⟨mul_ne_zero hp.ne_zero hr.ne_zero⟩
  let F := vectorsCRT cop n
  let e := F.symm
  let S := adjoinSigned u (indexedSignedDirections q)
  let B : Pairing (Vec p n) (ZMod p) := matrixPairing
  let D : Pairing (Vec r n) (ZMod r) := matrixPairing
  have hFirst (x y : Vec (p*r) n) :
      (ZMod.chineseRemainder cop (pairing x y)).1 = B (F x).1 (F y).1 :=
    congrArg Prod.fst (vectorsCRT_pairing cop x y)
  have hSecond (x y : Vec (p*r) n) :
      (ZMod.chineseRemainder cop (pairing x y)).2 = D (F x).2 (F y).2 :=
    congrArg Prod.snd (vectorsCRT_pairing cop x y)
  have hMem (j : Fin 4) : q j ∈ Q := by
    rw [hQ]
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem q (Finset.mem_univ j))
  have hMemU : u ∈ Q := by
    rw [hQ]
    exact Finset.mem_insert_self _ _
  apply matrix_values_bound_of_cover P Q S ?_ ?_ hDetect
  · intro x
    constructor
    · rintro (⟨j,h⟩ | h | h)
      · exact ⟨q j,hMem j,h⟩
      · exact ⟨u,hMemU,Or.inl h⟩
      · exact ⟨u,hMemU,Or.inr h⟩
    · rintro ⟨y,hy,h⟩
      rw [hQ] at hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact Or.inr h
      · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
        exact Or.inl ⟨j,h⟩
  · apply cover_via_zero_equiv e (productPairing B D) matrixPairing S
    · intro x y
      have he : ZMod.chineseRemainder cop (matrixPairing (e x) (e y)) =
          productPairing B D x y := by
        simpa only [F,e,AddEquiv.apply_symm_apply] using vectorsCRT_pairing cop (e x) (e y)
      rw [← he]
      constructor
      · intro hz
        exact (ZMod.chineseRemainder cop).injective (hz.trans (map_zero _).symm)
      · intro hz
        rw [hz,map_zero]
    · have hPre : e ⁻¹' indexedSignedDirections q = indexedSignedDirections (F ∘ q) := by
        have hMinus (j : Fin 4) : e (-(F (q j))) = -(q j) :=
          (map_neg e _).trans (congrArg Neg.neg (F.symm_apply_apply _))
        ext x
        constructor
        · rintro ⟨j,h | h⟩
          · exact ⟨j,Or.inl (e.injective (h.trans (F.symm_apply_apply _).symm))⟩
          · exact ⟨j,Or.inr (e.injective (h.trans (hMinus j).symm))⟩
        · rintro ⟨j,rfl | rfl⟩
          · exact ⟨j,Or.inl (F.symm_apply_apply _)⟩
          · exact ⟨j,Or.inr (hMinus j)⟩
      change HasCover (directionStep (productPairing B D) (e ⁻¹' adjoinSigned u (indexedSignedDirections q))) _
      rw [preimage_adjoinSigned_equiv,hPre]
      exact cover_product_leaf_plus_at_most_four hp hr cop hpo hro
        (fun x => funext (fun j => ZModModule.char_nsmul_eq_zero p (x j)))
        (fun x => funext (fun j => ZModModule.char_nsmul_eq_zero r (x j)))
        B D matrixPairing_alt matrixPairing_alt (F u) (F ∘ q) i le_rfl
        (hFirst u (q i) ▸ hAxis) (fun j => hFirst (q j) (q i) ▸ hLane j)
        (fun j => hSecond u (q j) ▸ hOrth j)

end NonorthogonalSums

#print axioms NonorthogonalSums.cover_product_at_most_four
#print axioms NonorthogonalSums.cover_product_leaf_plus_at_most_four
#print axioms NonorthogonalSums.mo_482432_five_with_leaf
