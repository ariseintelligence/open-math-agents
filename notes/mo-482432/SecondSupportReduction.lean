import SecondSupportBasis

namespace NonorthogonalSums

universe u

private theorem indexed_signed_sum_family {I J V : Type*} [Fintype I] [Fintype J]
    [AddCommGroup V] [DecidableEq V] (f : I ⊕ J → V) :
    indexedSignedDirections f = signedDirectionsOfFinset
      ((Finset.univ.image (fun i : I => f (Sum.inl i))) ∪
        Finset.univ.image (fun j : J => f (Sum.inr j))) := by
  ext x
  constructor
  · rintro ⟨i,h⟩
    rcases i with i | j
    · exact ⟨_,Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)),h⟩
    · exact ⟨_,Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)),h⟩
  · rintro ⟨y,hy,h⟩
    rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
      exact ⟨Sum.inl i,h⟩
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
      exact ⟨Sum.inr j,h⟩

private theorem image_finset_subtype {V : Type*} [DecidableEq V] (T : Finset V) :
    Finset.univ.image (fun t : T => t.1) = T := by
  ext x
  constructor
  · intro hx
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hx
    exact t.2
  · intro hx
    exact Finset.mem_image_of_mem _ (Finset.mem_univ (⟨x,hx⟩ : T))

set_option maxHeartbeats 2500000 in
/-- If every nonzero pairing in the second prime is within at most
`k` directions, it suffices to handle that core together with at most
as many outside directions. The original family can be arbitrarily large. -/
theorem cover_from_bounded_second_support
    {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r)
    (hpOdd : p % 2 = 1) (hrOdd : r % 2 = 1) (k : ℕ)
    (small : ∀ (V : Type u) [AddCommGroup V] [Finite V] [DecidableEq V],
      ∀ (B : Pairing V (ZMod (p*r))), (∀ x,B x x = 0) →
      ∀ A T : Finset V,A.card ≤ k → T.card ≤ A.card →
      (∀ x ∈ A ∪ T,∀ y ∈ T,(ZMod.chineseRemainder cop (B x y)).2 = 0) →
      HasCover (directionStep B (signedDirectionsOfFinset (A ∪ T)))
        (active B (signedDirectionsOfFinset (A ∪ T))))
    {G : Type u} [AddCommGroup G] [Finite G] [DecidableEq G]
    (B : Pairing G (ZMod (p*r))) (alt : ∀ x,B x x = 0) (A T : Finset G) (hSize : A.card ≤ k)
    (outside : ∀ x ∈ A ∪ T,∀ y ∈ T,(ZMod.chineseRemainder cop (B x y)).2 = 0) :
    HasCover (directionStep B (signedDirectionsOfFinset (A ∪ T)))
      (active B (signedDirectionsOfFinset (A ∪ T))) := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero r := ⟨hr.ne_zero⟩
  let : NeZero (p*r) := ⟨mul_ne_zero hp.ne_zero hr.ne_zero⟩
  let : Fact r.Prime := ⟨hr⟩
  let E := (ZMod.chineseRemainder cop).toAddEquiv
  have hpCast : (p : ZMod r) ≠ 0 := by
    intro h
    have hd := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff p r).mp h) (Nat.dvd_refl r)
    have hg : p.gcd r = 1 := cop
    rw [hg] at hd
    exact hr.ne_one (Nat.dvd_one.mp hd)
  have hOdd : ∀ z : ZMod (p*r),addOrderOf z % 2 = 1 :=
    zmod_addOrder_odd (by simp [Nat.mul_mod,hpOdd,hrOdd])
  have claim : ∀ n : ℕ,∀ (V : Type u) [AddCommGroup V] [Finite V] [DecidableEq V],
      ∀ (P : Pairing V (ZMod (p*r))), (∀ x,P x x = 0) →
      ∀ A T : Finset V,A.card ≤ k → T.card = n →
      (∀ x ∈ A ∪ T,∀ y ∈ T,(E (P x y)).2 = 0) →
      HasCover (directionStep P (signedDirectionsOfFinset (A ∪ T)))
        (active P (signedDirectionsOfFinset (A ∪ T))) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro V _ _ _ P hAlt A T hA hT hOutside
      by_cases hIso : ∀ x ∈ T,∀ y ∈ T,P x y = 0
      · obtain ⟨S,hST,hSmall,hReduce⟩ := cover_reduce_isotropic_outside hp hr cop P A T hIso
          (fun x hx y hy => hOutside x (Finset.mem_union_left _ hx) y hy)
        apply hReduce
        apply small V P hAlt A S hA hSmall
        intro x hx y hy
        rcases Finset.mem_union.mp hx with ha | hs
        · exact hOutside x (Finset.mem_union_left _ ha) y (hST hy)
        · exact hOutside x (Finset.mem_union_right _ (hST hs)) y (hST hy)
      push Not at hIso
      obtain ⟨a,ha,b,hb,hab⟩ := hIso
      have hne : a ≠ b := by
        intro h
        apply hab
        rw [h]
        exact hAlt b
      have hb' : b ∈ T.erase a := Finset.mem_erase.mpr ⟨hne.symm,hb⟩
      let R := (T.erase a).erase b
      have hRT : R ⊆ T := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have hLT : R.card < n :=
        hT ▸ (Finset.card_le_card (Finset.erase_subset b (T.erase a))).trans_lt
          (Finset.card_erase_lt_of_mem ha)
      have hrPair : (E (P a b)).2 = 0 := hOutside a (Finset.mem_union_right _ ha) b hb
      have hpPair : (E (P a b)).1 ≠ 0 := by
        intro hz
        apply hab
        apply E.injective
        rw [map_zero]
        exact Prod.ext hz hrPair
      have hOrd : addOrderOf (P a b) = p := by
        rw [crt_two_prime_addOrder hp hr cop]
        change (if (E (P a b)).1 = 0 then 1 else p) *
          (if (E (P a b)).2 = 0 then 1 else r) = p
        simp [hpPair,hrPair]
      have hAnn (x : V) (hx : x ∈ A ∪ T) (y : V) (hy : y ∈ T) :
          addOrderOf (P a b) • P x y = 0 := by
        rw [hOrd]
        apply E.injective
        rw [map_nsmul,map_zero]
        exact Prod.ext (ZModModule.char_nsmul_eq_zero p _) (by
          change p • (E (P x y)).2 = 0
          rw [hOutside x hx y hy,nsmul_zero])
      let I := {x // x ∈ A}
      let J := {x // x ∈ R}
      let q : I ⊕ J → V
        | Sum.inl i => i.1
        | Sum.inr j => j.1
      have hKeep (i : I ⊕ J) : q i ∈ A ∪ T := by
        cases i with
        | inl i => exact Finset.mem_union_left _ i.2
        | inr j => exact Finset.mem_union_right _ (hRT j.2)
      have hEnum : indexedSignedDirections q = signedDirectionsOfFinset (A ∪ R) := by
        rw [indexed_signed_sum_family]
        change signedDirectionsOfFinset ((Finset.univ.image (fun i : A => i.1)) ∪
          Finset.univ.image (fun j : R => j.1)) = _
        simp only [image_finset_subtype]
      have hWhole : insert a (insert b (A ∪ R)) = A ∪ T := by
        rw [← Finset.union_insert,← Finset.union_insert]
        change A ∪ insert a (insert b ((T.erase a).erase b)) = _
        rw [Finset.insert_erase hb',Finset.insert_erase ha]
      rw [← hWhole,signedDirectionsOfFinset_insert,signedDirectionsOfFinset_insert,← hEnum]
      apply cover_indexed_splittable_pair_with_projection hOdd P hAlt a b q hab
        (fun i => ⟨hAnn (q i) (hKeep i) a ha,hAnn (q i) (hKeep i) b hb⟩)
      intro W _ _ D hAltD z compare
      let A' := Finset.univ.image (fun i : I => z (Sum.inl i))
      let R' := Finset.univ.image (fun j : J => z (Sum.inr j))
      have hCA : A'.card ≤ A.card := Finset.card_image_le.trans (by simp [I])
      have hCR : R'.card ≤ R.card := Finset.card_image_le.trans (by simp [J])
      have hSame (i j : I ⊕ J) : (E (D (z i) (z j))).2 = (E (P (q i) (q j))).2 := by
        have he := compare i j
        rw [hOrd] at he
        have hz := congrArg Prod.snd (congrArg E he)
        rw [map_nsmul,map_sub,map_zero] at hz
        change p • ((E (P (q i) (q j))).2 - (E (D (z i) (z j))).2) = 0 at hz
        rw [nsmul_eq_mul] at hz
        exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hpCast)).symm
      rw [indexed_signed_sum_family]
      apply ih R'.card (hCR.trans_lt hLT) W D hAltD A' R' (hCA.trans hA) rfl
      intro x hx y hy
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
      have hj : q (Sum.inr j) ∈ T := hRT j.2
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
        exact (hSame (Sum.inl i) (Sum.inr j)).trans (hOutside _ (hKeep (Sum.inl i)) _ hj)
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
        exact (hSame (Sum.inr i) (Sum.inr j)).trans (hOutside _ (hKeep (Sum.inr i)) _ hj)
  exact claim T.card G B alt A T hSize rfl outside

end NonorthogonalSums

#print axioms NonorthogonalSums.cover_from_bounded_second_support
