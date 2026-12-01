import TwoPrimeAxisElimination

namespace NonorthogonalSums

universe u

private theorem sum_eliminated_columns {p l : ℕ}
    (f a b c : Fin l → ZMod p) (s t : ZMod p) :
    (∑ i,f i * (a i - s * b i - t * c i)) =
      (∑ i,f i * a i) - (s * (∑ i,f i * b i) + t * (∑ i,f i * c i)) := by
  simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

set_option maxHeartbeats 3200000 in
/-- If the second-prime pairing only uses the core and the cross-pairing
matrix factors through `l` first-prime coordinates, the family reduces
to the core plus at most `l` directions. Here the bound is used with the
verified four-direction theorem. -/
theorem cover_two_prime_small_core_and_cross_rank
    {p r l : ℕ} (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r)
    (hpOdd : p % 2 = 1) (hrOdd : r % 2 = 1)
    {G : Type u} [AddCommGroup G] [Finite G] [DecidableEq G]
    (B : Pairing G (ZMod (p*r))) (alt : ∀ x,B x x = 0) (A T : Finset G)
    (size : A.card+l ≤ 4)
    (outside : ∀ x ∈ A ∪ T,∀ y ∈ T,(ZMod.chineseRemainder cop (B x y)).2 = 0)
    (f g : G → Fin l → ZMod p)
    (factor : ∀ x ∈ A,∀ y ∈ T,(ZMod.chineseRemainder cop (B x y)).1 = ∑ i,f x i * g y i) :
    HasCover (directionStep B (signedDirectionsOfFinset (A ∪ T)))
      (active B (signedDirectionsOfFinset (A ∪ T))) := by
  classical
  let E := (ZMod.chineseRemainder cop).toAddEquiv
  let F := (AddMonoidHom.fst (ZMod p) (ZMod r)).comp E.toAddMonoidHom
  have claim : ∀ n : ℕ,∀ (V : Type u) [AddCommGroup V] [Finite V] [DecidableEq V],
      ∀ (P : Pairing V (ZMod (p*r))), (∀ x,P x x = 0) →
      ∀ A T : Finset V,A.card+l ≤ 4 → T.card = n →
      (∀ x ∈ A ∪ T,∀ y ∈ T,(E (P x y)).2 = 0) →
      ∀ f g : V → Fin l → ZMod p,
      (∀ x ∈ A,∀ y ∈ T,F (P x y) = ∑ i,f x i * g y i) →
      HasCover (directionStep P (signedDirectionsOfFinset (A ∪ T)))
        (active P (signedDirectionsOfFinset (A ∪ T))) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro V _ _ _ P hAlt A T hSize hT hOutside f g hFactor
      by_cases hIso : ∀ x ∈ T,∀ y ∈ T,P x y = 0
      · obtain ⟨S,_,hDim,hReduce⟩ := cover_reduce_isotropic_outside_dimension hp hr cop P A T hIso
          (fun x hx y hy => hOutside x (Finset.mem_union_left _ hx) y hy)
        have hRank := firstPairingProfile_dimension_le hp cop P A T f g hFactor
        apply hReduce
        apply cover_zmod_small_signed_family hp hr cop hpOdd hrOdd P hAlt
        exact (Finset.card_union_le _ _).trans ((Nat.add_le_add_left (hDim.trans hRank) _).trans hSize)
      push Not at hIso
      obtain ⟨u,hu,v,hv,huv⟩ := hIso
      have hne : u ≠ v := by
        intro he
        apply huv
        rw [he]
        exact hAlt v
      let R := (T.erase u).erase v
      have hv' : v ∈ T.erase u := Finset.mem_erase.mpr ⟨hne.symm,hv⟩
      have hRT : R ⊆ T := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have hLT : R.card < n := hT ▸ (Finset.card_le_card (Finset.erase_subset v (T.erase u))).trans_lt
        (Finset.card_erase_lt_of_mem hu)
      let q : A ⊕ R → V := Sum.elim Subtype.val Subtype.val
      have hKeep (i : A ⊕ R) : q i ∈ A ∪ T := by
        rcases i with i | i
        · exact Finset.mem_union_left _ i.2
        · exact Finset.mem_union_right _ (hRT i.2)
      have hEnum : indexedSignedDirections q = signedDirectionsOfFinset (A ∪ R) := by
        rw [indexed_signed_sum_family]
        change signedDirectionsOfFinset ((Finset.univ.image (fun i : A => i.1)) ∪
          Finset.univ.image (fun j : R => j.1)) = _
        simp only [image_finset_subtype]
      have hWhole : insert u (insert v (A ∪ R)) = A ∪ T := by
        rw [← Finset.union_insert,← Finset.union_insert]
        change A ∪ insert u (insert v ((T.erase u).erase v)) = _
        rw [Finset.insert_erase hv',Finset.insert_erase hu]
      rw [← hWhole,signedDirectionsOfFinset_insert,signedDirectionsOfFinset_insert,← hEnum]
      apply cover_indexed_first_prime_axes hp hr cop hpOdd hrOdd P hAlt u v q huv
        (hOutside u (Finset.mem_union_right _ hu) v hv)
        (fun i => ⟨hOutside _ (hKeep i) u hu,hOutside _ (hKeep i) v hv⟩)
      intro W _ _ D hAltD z sameSecond coordinates
      obtain ⟨s,t,hCoords⟩ := coordinates
      let A' := Finset.univ.image (fun i : A => z (Sum.inl i))
      let R' := Finset.univ.image (fun j : R => z (Sum.inr j))
      have hCA : A'.card ≤ A.card := Finset.card_image_le.trans (by simp)
      have hCR : R'.card ≤ R.card := Finset.card_image_le.trans (by simp)
      have hOutside' : ∀ x ∈ A' ∪ R',∀ y ∈ R',(E (D x y)).2 = 0 := by
        intro x hx y hy
        obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
        have hj : q (Sum.inr j) ∈ T := hRT j.2
        rcases Finset.mem_union.mp hx with hi | hi
        · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hi
          exact (sameSecond (Sum.inl i) (Sum.inr j)).trans (hOutside _ (hKeep (Sum.inl i)) _ hj)
        · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hi
          exact (sameSecond (Sum.inr i) (Sum.inr j)).trans (hOutside _ (hKeep (Sum.inr i)) _ hj)
      have pullA (x : A') : ∃ i : A,z (Sum.inl i) = x.1 := by
        obtain ⟨i,_,hi⟩ := Finset.mem_image.mp x.2
        exact ⟨i,hi⟩
      have pullR (x : R') : ∃ i : R,z (Sum.inr i) = x.1 := by
        obtain ⟨i,_,hi⟩ := Finset.mem_image.mp x.2
        exact ⟨i,hi⟩
      choose fromA hPullA using pullA
      choose fromR hPullR using pullR
      let f' (x : W) (i : Fin l) := if hx : x ∈ A' then f (fromA ⟨x,hx⟩).1 i else 0
      let g' (y : W) (i : Fin l) := if hy : y ∈ R' then
        let j : A ⊕ R := Sum.inr (fromR ⟨y,hy⟩)
        g (q j) i - (s j : ZMod p) * g u i - (t j : ZMod p) * g v i else 0
      have hFactor' : ∀ x ∈ A',∀ y ∈ R',F (D x y) = ∑ i,f' x i * g' y i := by
        intro x hx y hy
        let i : A ⊕ R := Sum.inl (fromA ⟨x,hx⟩)
        let j : A ⊕ R := Sum.inr (fromR ⟨y,hy⟩)
        have hi : z i = x := hPullA ⟨x,hx⟩
        have hj : z j = y := hPullR ⟨y,hy⟩
        have hCols := congrArg F (hCoords i j)
        simp only [map_add,map_nsmul] at hCols
        have hiA : q i ∈ A := (fromA ⟨x,hx⟩).2
        have hjT : q j ∈ T := hRT (fromR ⟨y,hy⟩).2
        calc
          F (D x y) = F (D (z i) (z j)) := by rw [hi,hj]
          _ = F (P (q i) (q j)) - (s j • F (P (q i) u) + t j • F (P (q i) v)) := by
            rw [hCols]
            abel
          _ = _ := by
            rw [hFactor _ hiA _ hjT,hFactor _ hiA _ hu,hFactor _ hiA _ hv]
            simp only [nsmul_eq_mul,f',g',dif_pos hx,dif_pos hy]
            exact (sum_eliminated_columns (f (q i)) (g (q j)) (g u) (g v) (s j) (t j)).symm
      rw [indexed_signed_sum_family]
      exact ih R'.card (hCR.trans_lt hLT) W D hAltD A' R'
        ((Nat.add_le_add_right hCA _).trans hSize) rfl hOutside' f' g' hFactor'
  exact claim T.card G B alt A T size rfl outside f g factor

open OMA.S_mo_482432

set_option maxHeartbeats 1000000 in
theorem mo_482432_two_prime_small_core_and_cross_rank {p r l n : ℕ}
    (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r) (hpOdd : p % 2 = 1) (hrOdd : r % 2 = 1)
    (P A T : Finset (Vec (p*r) n)) (size : A.card+l ≤ 4)
    (outside : ∀ x ∈ A ∪ T,∀ y ∈ T,(ZMod.chineseRemainder cop (pairing x y)).2 = 0)
    (f g : Vec (p*r) n → Fin l → ZMod p)
    (factor : ∀ x ∈ A,∀ y ∈ T,(ZMod.chineseRemainder cop (pairing x y)).1 = ∑ i,f x i * g y i)
    (detect : ∀ x ∈ P,∃ q ∈ A ∪ T,pairing x q ≠ 0) :
    P.card ≤ (values P (A ∪ T)).ncard := by
  classical
  let : NeZero (p*r) := ⟨mul_ne_zero hp.ne_zero hr.ne_zero⟩
  apply matrix_values_bound_of_cover P _ _ (fun _ => Iff.rfl) ?_ detect
  exact cover_two_prime_small_core_and_cross_rank hp hr cop hpOdd hrOdd
    matrixPairing matrixPairing_alt A T size outside f g factor

/-- The orthogonal outside family may have arbitrary size or internal
pairings if every cross-pairing is through one of at most three core
directions. -/
theorem mo_482432_two_prime_three_core_one_cross_direction {p r n : ℕ}
    (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r) (hpOdd : p % 2 = 1) (hrOdd : r % 2 = 1)
    (P A T : Finset (Vec (p*r) n)) (size : A.card ≤ 3) (a : Vec (p*r) n)
    (outside : ∀ x ∈ A ∪ T,∀ y ∈ T,(ZMod.chineseRemainder cop (pairing x y)).2 = 0)
    (cross : ∀ x ∈ A,x ≠ a → ∀ y ∈ T,(ZMod.chineseRemainder cop (pairing x y)).1 = 0)
    (detect : ∀ x ∈ P,∃ q ∈ A ∪ T,pairing x q ≠ 0) :
    P.card ≤ (values P (A ∪ T)).ncard := by
  classical
  apply mo_482432_two_prime_small_core_and_cross_rank (l := 1) hp hr cop hpOdd hrOdd P A T
    (by omega) outside (fun x _ => if x = a then 1 else 0)
    (fun y _ => (ZMod.chineseRemainder cop (pairing a y)).1) ?_ detect
  intro x hx y hy
  by_cases h : x = a
  · subst x
    simp
  · simpa [h] using cross x hx h y hy

end NonorthogonalSums

#print axioms NonorthogonalSums.cover_two_prime_small_core_and_cross_rank
#print axioms NonorthogonalSums.mo_482432_two_prime_small_core_and_cross_rank
#print axioms NonorthogonalSums.mo_482432_two_prime_three_core_one_cross_direction
