import SingleEdgeIsotropicFamily
import IndexedAxisSplitting

namespace NonorthogonalSums

universe u

private theorem signed_option_family {I H : Type*} [Fintype I] [AddCommGroup H] [DecidableEq H]
    (q : Option (Option I) → H) :
    indexedSignedDirections q = signedDirectionsOfFinset
      (insert (q none) (insert (q (some none)) (Finset.univ.image (fun i : I => q (some (some i)))))) := by
  ext x
  constructor
  · rintro ⟨i,h⟩
    rcases i with _ | i
    · exact ⟨_,Finset.mem_insert_self _ _,h⟩
    rcases i with _ | i
    · exact ⟨_,Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),h⟩
    · exact ⟨_,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem (fun i => q (some (some i))) (Finset.mem_univ i))),h⟩
  · rintro ⟨y,hy,h⟩
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact ⟨none,h⟩
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact ⟨some none,h⟩
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    exact ⟨some (some i),h⟩

set_option maxHeartbeats 2800000 in
/-- A single nonzero pairing in the second factor suffices for a cover
with arbitrarily many directions. Splitting a first-factor axis pair
among the other directions preserves all retained second-factor values. -/
theorem cover_single_second_pair_support
    {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r) (hpo : p % 2 = 1) (hro : r % 2 = 1)
    {G : Type u} [AddCommGroup G] [Finite G] [DecidableEq G]
    (B : Pairing G (ZMod (p*r))) (alt : ∀ x,B x x = 0) (a b : G) (T : Finset G)
    (hSecond : ∀ x ∈ insert a (insert b T),∀ y ∈ T,(ZMod.chineseRemainder cop (B x y)).2 = 0) :
    HasCover (directionStep B (signedDirectionsOfFinset (insert a (insert b T))))
      (active B (signedDirectionsOfFinset (insert a (insert b T)))) := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero r := ⟨hr.ne_zero⟩
  let : NeZero (p*r) := ⟨mul_ne_zero hp.ne_zero hr.ne_zero⟩
  let : Fact r.Prime := ⟨hr⟩
  let E := (ZMod.chineseRemainder cop).toAddEquiv
  have hCast : (p : ZMod r) ≠ 0 := by
    intro h
    have hd := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff p r).mp h) (Nat.dvd_refl r)
    have hg : p.gcd r = 1 := cop
    rw [hg] at hd
    exact hr.ne_one (Nat.dvd_one.mp hd)
  have hOdd : ∀ z : ZMod (p*r),addOrderOf z % 2 = 1 :=
    zmod_addOrder_odd (by simp [Nat.mul_mod,hpo,hro])
  have claim : ∀ k : ℕ,∀ (V : Type u) [AddCommGroup V] [Finite V] [DecidableEq V],
      ∀ (A : Pairing V (ZMod (p*r))), (∀ x,A x x = 0) → ∀ (s t : V) (S : Finset V), S.card = k →
      (∀ x ∈ insert s (insert t S),∀ y ∈ S,(E (A x y)).2 = 0) →
      HasCover (directionStep A (signedDirectionsOfFinset (insert s (insert t S))))
        (active A (signedDirectionsOfFinset (insert s (insert t S)))) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro V _ _ _ A hAlt s t S hCard second
      by_cases hIso : ∀ x ∈ S,∀ y ∈ S,A x y = 0
      · exact cover_single_second_pair_with_isotropic_family hp hr cop hpo hro A hAlt s t S hIso second
      push Not at hIso
      obtain ⟨u,hu,v,hv,huv⟩ := hIso
      have hne : u ≠ v := by
        intro he
        apply huv
        rw [he]
        exact hAlt v
      have hv' : v ∈ S.erase u := Finset.mem_erase.mpr ⟨hne.symm,hv⟩
      let R := (S.erase u).erase v
      have hR : R ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have hLT : R.card < k :=
        hCard ▸ (Finset.card_le_card (Finset.erase_subset v (S.erase u))).trans_lt
          (Finset.card_erase_lt_of_mem hu)
      have hD : (E (A u v)).2 = 0 := second u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)) v hv
      have hB : (E (A u v)).1 ≠ 0 := by
        intro hz
        apply huv
        apply E.injective
        rw [map_zero]
        exact Prod.ext hz hD
      have hOrd : addOrderOf (A u v) = p := by
        rw [crt_two_prime_addOrder hp hr cop]
        change (if (E (A u v)).1 = 0 then 1 else p) * (if (E (A u v)).2 = 0 then 1 else r) = p
        simp [hB,hD]
      have hAnn (x : V) (hx : x ∈ insert s (insert t S)) (y : V) (hy : y ∈ S) :
          addOrderOf (A u v) • A x y = 0 := by
        rw [hOrd]
        apply E.injective
        rw [map_nsmul,map_zero]
        exact Prod.ext (ZModModule.char_nsmul_eq_zero p _) (by
          change p • (E (A x y)).2 = 0
          rw [second x hx y hy,nsmul_zero])
      let I := {x // x ∈ R}
      let q : Option (Option I) → V
        | none => s
        | some none => t
        | some (some i) => i.1
      have hKeep (i : Option (Option I)) : q i ∈ insert s (insert t S) := by
        rcases i with _ | i
        · exact Finset.mem_insert_self _ _
        rcases i with _ | i
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hR i.2))
      have hImage : (Finset.univ.image (fun i : I => q (some (some i)))) = R := by
        ext x
        constructor
        · intro h
          obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
          exact i.2
        · intro h
          exact Finset.mem_image_of_mem _ (Finset.mem_univ (⟨x,h⟩ : I))
      have hEnum : indexedSignedDirections q = signedDirectionsOfFinset (insert s (insert t R)) := by
        rw [signed_option_family,hImage]
      have hQ : insert u (insert v (insert s (insert t R))) = insert s (insert t S) := by
        rw [Finset.insert_comm v s,Finset.insert_comm u s,Finset.insert_comm v t,Finset.insert_comm u t]
        change insert s (insert t (insert u (insert v ((S.erase u).erase v)))) = _
        rw [Finset.insert_erase hv',Finset.insert_erase hu]
      rw [← hQ,signedDirectionsOfFinset_insert,signedDirectionsOfFinset_insert,← hEnum]
      apply cover_indexed_splittable_pair_with_projection hOdd A hAlt u v q huv
        (fun i => ⟨hAnn (q i) (hKeep i) u hu,hAnn (q i) (hKeep i) v hv⟩)
      intro H _ _ D hAltD z compare
      let U := Finset.univ.image (fun i : I => z (some (some i)))
      have hSub : U.card ≤ R.card := Finset.card_image_le.trans (by simp [I])
      have hSame (i j : Option (Option I)) : (E (D (z i) (z j))).2 = (E (A (q i) (q j))).2 := by
        have he := compare i j
        rw [hOrd] at he
        have hz := congrArg Prod.snd (congrArg E he)
        rw [map_nsmul,map_sub,map_zero] at hz
        change p • ((E (A (q i) (q j))).2 - (E (D (z i) (z j))).2) = 0 at hz
        rw [nsmul_eq_mul] at hz
        exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hCast)).symm
      rw [signed_option_family]
      apply ih U.card (hSub.trans_lt hLT) H D hAltD (z none) (z (some none)) U rfl
      intro x hx y hy
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
      have hj : q (some (some j)) ∈ S := hR j.2
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact (hSame none _).trans (second _ (hKeep none) _ hj)
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact (hSame (some none) _).trans (second _ (hKeep (some none)) _ hj)
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact (hSame (some (some i)) _).trans (second _ (hKeep (some (some i))) _ hj)
  exact claim T.card G B alt a b T rfl hSecond

open OMA.S_mo_482432

set_option maxHeartbeats 1000000 in
/-- The original inequality in every dimension and with any number of
directions when one prime component has at most one nonzero pair. -/
theorem mo_482432_two_prime_single_second_pair {p r n : ℕ}
    (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r) (hpo : p % 2 = 1) (hro : r % 2 = 1)
    (P Q T : Finset (Vec (p*r) n)) (a b : Vec (p*r) n)
    (hQ : Q = insert a (insert b T))
    (hSecond : ∀ x ∈ Q,∀ y ∈ T,(ZMod.chineseRemainder cop (pairing x y)).2 = 0)
    (hDetect : ∀ x ∈ P,∃ y ∈ Q,pairing x y ≠ 0) :
    P.card ≤ (values P Q).ncard := by
  classical
  let : NeZero (p*r) := ⟨mul_ne_zero hp.ne_zero hr.ne_zero⟩
  apply matrix_values_bound_of_cover P Q (signedDirectionsOfFinset Q) (fun _ => Iff.rfl) ?_ hDetect
  rw [hQ] at hSecond ⊢
  exact cover_single_second_pair_support hp hr cop hpo hro matrixPairing matrixPairing_alt a b T hSecond

end NonorthogonalSums

#print axioms NonorthogonalSums.cover_single_second_pair_support
#print axioms NonorthogonalSums.mo_482432_two_prime_single_second_pair
