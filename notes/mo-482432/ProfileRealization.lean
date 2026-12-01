import PrimePairNormalization

namespace NonorthogonalSums

variable {G H C I : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup C]

private theorem card_preimage_addHom [Finite G] [Finite H]
    (p : G →+ H) (hp : Function.Surjective p) (S : Set H) :
    (p ⁻¹' S).ncard = S.ncard * Nat.card p.ker := by
  classical
  let rep := Function.surjInv hp
  have hRep (y : H) : p (rep y) = y := Function.rightInverse_surjInv hp y
  have hMem (y : S) (z : p.ker) : p (rep y.1 + z.1) = y.1 := by
    rw [map_add,hRep,AddMonoidHom.mem_ker.mp z.2,add_zero]
  let e : (p ⁻¹' S : Set G) ≃ S × p.ker :=
    { toFun := fun x => (⟨p x.1,x.2⟩,⟨x.1 - rep (p x.1),by
        apply AddMonoidHom.mem_ker.mpr
        rw [map_sub,hRep,sub_self]⟩)
      invFun := fun yz => ⟨rep yz.1.1 + yz.2.1,by
        change p (rep yz.1.1 + yz.2.1) ∈ S
        rw [hMem]
        exact yz.1.2⟩
      left_inv := by
        intro x
        apply Subtype.ext
        change rep (p x.1) + (x.1 - rep (p x.1)) = x.1
        abel
      right_inv := by
        rintro ⟨y,z⟩
        apply Prod.ext <;> apply Subtype.ext
        · exact hMem y z
        · change rep y.1 + z.1 - rep (p (rep y.1 + z.1)) = z.1
          rw [hMem,add_sub_cancel_left] }
  change Nat.card (p ⁻¹' S : Set G) = Nat.card S * Nat.card p.ker
  rw [Nat.card_congr e,Nat.card_prod]

/-- A cover descends along a surjective additive map, since all fibers
have the same size. A Hall deficit below would give a Hall deficit above. -/
theorem HasCover.project_surjective [Finite G] [Fintype H] (p : G →+ H)
    (hp : Function.Surjective p) (A : Set H) (R : G → G → Prop) (S : H → H → Prop)
    (hClosed : ∀ x ∈ A, ∀ y, S x y → y ∈ A)
    (hStep : ∀ x y, R x y → S (p x) (p y))
    (hCover : HasCover R (p ⁻¹' A)) : HasCover S A := by
  classical
  obtain ⟨f,_,hi,hm⟩ := hCover
  apply HasCover.of_hall hClosed
  intro T hT
  let N := HasCover.neighbors S T
  have hA (x : G) (hx : x ∈ p ⁻¹' (T : Set H)) : x ∈ p ⁻¹' A := hT hx
  have hMap : Set.MapsTo f (p ⁻¹' (T : Set H)) (p ⁻¹' (N : Set H)) := by
    intro x hx
    change p (f x) ∈ N
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p x,hx,hStep x _ (hm x (hA x hx))⟩
  have hInj : Set.InjOn f (p ⁻¹' (T : Set H)) :=
    fun x hx y hy he => hi (hA x hx) (hA y hy) he
  have hCard := Set.ncard_le_ncard_of_injOn f hMap hInj
  rw [card_preimage_addHom p hp,card_preimage_addHom p hp,
    Set.ncard_coe_finset,Set.ncard_coe_finset] at hCard
  exact Nat.le_of_mul_le_mul_right hCard Nat.card_pos

theorem profile_step_of_direction_step (B : Pairing G C) (q : I → G) {x y : G}
    (h : directionStep B (indexedSignedDirections q) x y) :
    profileStep (fun i j => B (q i) (q j)) (directionProfile B q x) (directionProfile B q y) := by
  let p := directionProfile B q
  obtain ⟨u,⟨i,h | h⟩,hn,e⟩ := h
  · subst u
    exact ⟨i,hn,Or.inl ((congrArg p e).trans (map_add p x (q i)))⟩
  · subst u
    have h0 : p x i ≠ 0 := by
      rw [map_neg,neg_ne_zero] at hn
      exact hn
    have he : p y = p x - p (q i) := by
      rw [e,map_add,map_neg,sub_eq_add_neg]
    exact ⟨i,h0,Or.inr he⟩

theorem cover_of_surjective_profiles [Finite G] [Finite I] [Finite C]
    (B : Pairing G C) (hAlt : ∀ x, B x x = 0) (q : I → G)
    (hFull : Function.Surjective (directionProfile B q))
    (hCover : HasCover (directionStep B (indexedSignedDirections q)) (active B (indexedSignedDirections q))) :
    HasCover (profileStep (fun i j => B (q i) (q j))) {x : I → C | x ≠ 0} := by
  classical
  let : Fintype I := Fintype.ofFinite I
  let : Fintype C := Fintype.ofFinite C
  let p := directionProfile B q
  let R := directionStep B (indexedSignedDirections q)
  let S := profileStep (fun i j => B (q i) (q j))
  let A : Set (I → C) := {x | x ≠ 0}
  have hSet : active B (indexedSignedDirections q) = p ⁻¹' A := by
    ext x
    change x ∈ active B (indexedSignedDirections q) ↔ p x ≠ 0
    constructor
    · rintro ⟨u,⟨i,h | h⟩,hn⟩ he
      · subst u
        exact hn (congrFun he i)
      · subst u
        rw [map_neg,neg_ne_zero] at hn
        exact hn (congrFun he i)
    · intro he
      by_contra hn
      apply he
      funext i
      change B x (q i) = 0
      by_contra hb
      exact hn ⟨q i,⟨i,Or.inl rfl⟩,hb⟩
  rw [hSet] at hCover
  apply HasCover.project_surjective p hFull A R S ?_ (fun _ _ => profile_step_of_direction_step B q) hCover
  rintro x _ y ⟨i,hi,h | h⟩ he
  · apply hi
    have ht := congrFun (h.symm.trans he) i
    simpa only [Pi.add_apply,Pi.zero_apply,hAlt,add_zero] using ht
  · apply hi
    have ht := congrFun (h.symm.trans he) i
    simpa only [Pi.sub_apply,Pi.zero_apply,hAlt,sub_zero] using ht

theorem cover_iff_of_surjective_profiles [Finite G] [Finite I] [Finite C]
    (B : Pairing G C) (hAlt : ∀ x, B x x = 0) (q : I → G)
    (hFull : Function.Surjective (directionProfile B q)) :
    HasCover (directionStep B (indexedSignedDirections q)) (active B (indexedSignedDirections q)) ↔
      HasCover (profileStep (fun i j => B (q i) (q j))) {x : I → C | x ≠ 0} :=
  ⟨cover_of_surjective_profiles B hAlt q hFull, cover_from_direction_matrix B q⟩

section Realization

variable {J R : Type*} [Fintype J] [CommRing R]

/-- The standard alternating pairing on a vector space and its dual. -/
def standardProfilePairing : Pairing ((J → R) × (J → R)) R where
  toFun a :=
    { toFun := fun b => ∑ j, (a.1 j * b.2 j - a.2 j * b.1 j)
      map_zero' := by simp
      map_add' b c := by
        simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,mul_add,add_sub_add_comm,
          Finset.sum_add_distrib] }
  map_zero' := by
    apply AddMonoidHom.ext
    intro b
    change (∑ j : J, ((0 : R) * b.2 j - 0 * b.1 j)) = 0
    simp
  map_add' a b := by
    apply AddMonoidHom.ext
    intro c
    change (∑ j, ((a+b).1 j * c.2 j - (a+b).2 j * c.1 j)) =
      (∑ j, (a.1 j * c.2 j - a.2 j * c.1 j)) + ∑ j, (b.1 j * c.2 j - b.2 j * c.1 j)
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,add_mul,add_sub_add_comm,
      Finset.sum_add_distrib]

@[simp]
theorem standardProfilePairing_apply (x y : (J → R) × (J → R)) :
    standardProfilePairing x y = ∑ j, (x.1 j * y.2 j - x.2 j * y.1 j) := rfl

theorem standardProfilePairing_alt (x : (J → R) × (J → R)) :
    standardProfilePairing x x = 0 := by
  simp [mul_comm]

variable [LinearOrder J]

/-- A skew matrix is realized by taking independent first coordinates
and an upper triangular array for the second coordinates. -/
def skewMatrixDirections (M : J → J → R) (i : J) : (J → R) × (J → R) :=
  (fun j => if j = i then 1 else 0, fun j => if j < i then M j i else 0)

theorem skewMatrixDirections_pairing (M : J → J → R)
    (hDiag : ∀ i, M i i = 0) (hSkew : ∀ i j, M i j = -M j i) (i j : J) :
    standardProfilePairing (skewMatrixDirections M i) (skewMatrixDirections M j) = M i j := by
  simp only [standardProfilePairing_apply,skewMatrixDirections,Finset.sum_sub_distrib,
    ite_mul,mul_ite,one_mul,zero_mul,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  have hEval : (∑ k, if k < j then if k = i then M k j else 0 else 0) =
      if i < j then M i j else 0 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk
      by_cases he : k < j <;> simp [he,hk]
    · simp
  rw [hEval]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij,not_lt_of_ge hij.le]
  · simp [hDiag]
  · simpa only [if_neg (not_lt_of_ge hji.le),if_pos hji,zero_sub] using (hSkew i j).symm

theorem skewMatrixDirections_full (M : J → J → R) :
    Function.Surjective (directionProfile standardProfilePairing (skewMatrixDirections M)) := by
  intro x
  refine ⟨(0,-x),?_⟩
  funext i
  change standardProfilePairing (0,-x) (skewMatrixDirections M i) = x i
  simp [skewMatrixDirections,mul_ite]

/-- Every finite skew matrix with zero diagonal is a complete instance
of the alternating-pairing cover problem. -/
theorem cover_skew_matrix_iff [Finite R] (M : J → J → R)
    (hDiag : ∀ i, M i i = 0) (hSkew : ∀ i j, M i j = -M j i) :
    HasCover (profileStep M) {x : J → R | x ≠ 0} ↔
      HasCover (directionStep standardProfilePairing (indexedSignedDirections (skewMatrixDirections M)))
        (active standardProfilePairing (indexedSignedDirections (skewMatrixDirections M))) := by
  have hM : (fun i j => standardProfilePairing (skewMatrixDirections M i)
      (skewMatrixDirections M j)) = M := funext (fun i => funext (skewMatrixDirections_pairing M hDiag hSkew i))
  have h := (cover_iff_of_surjective_profiles standardProfilePairing standardProfilePairing_alt
    (skewMatrixDirections M) (skewMatrixDirections_full M)).symm
  rwa [hM] at h

end Realization

end NonorthogonalSums

#print axioms NonorthogonalSums.HasCover.project_surjective
#print axioms NonorthogonalSums.cover_iff_of_surjective_profiles
#print axioms NonorthogonalSums.cover_skew_matrix_iff