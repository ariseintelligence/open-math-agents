import FourPrimeCases

namespace NonorthogonalSums

set_option maxHeartbeats 800000 in
theorem cover_four_mixed_profiles {p r : ℕ}
    (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r) (hpo : p % 2 = 1) (hro : r % 2 = 1)
    (M : Fin 4 → Fin 4 → ZMod (p*r)) (hDiag : ∀ i,M i i = 0) (hSkew : ∀ i j,M i j = -M j i)
    (hFull : ∀ i j,addOrderOf (M i j) ≠ p*r)
    (hP : ∃ i j,p • M i j ≠ 0) (hR : ∃ i j,r • M i j ≠ 0) :
    HasCover (profileStep M) {x : Fin 4 → ZMod (p*r) | x ≠ 0} := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero r := ⟨hr.ne_zero⟩
  let : NeZero (p*r) := ⟨mul_ne_zero hp.ne_zero hr.ne_zero⟩
  let E := (ZMod.chineseRemainder cop).toAddEquiv
  let M₁ (i j : Fin 4) := (E (M i j)).1
  let M₂ (i j : Fin 4) := (E (M i j)).2
  have hDiag₁ (i : Fin 4) : M₁ i i = 0 := by simp [M₁,hDiag]
  have hDiag₂ (i : Fin 4) : M₂ i i = 0 := by simp [M₂,hDiag]
  have hSkew₁ (i j : Fin 4) : M₁ i j = -M₁ j i := by
    change (E (M i j)).1 = -(E (M j i)).1
    rw [hSkew i j,map_neg]
    rfl
  have hSkew₂ (i j : Fin 4) : M₂ i j = -M₂ j i := by
    change (E (M i j)).2 = -(E (M j i)).2
    rw [hSkew i j,map_neg]
    rfl
  let G := (Fin 4 → ZMod p) × (Fin 4 → ZMod p)
  let K := (Fin 4 → ZMod r) × (Fin 4 → ZMod r)
  let B : Pairing G (ZMod p) := standardProfilePairing
  let D : Pairing K (ZMod r) := standardProfilePairing
  let P := productPairing B D
  let q (i : Fin 4) : G × K := (skewMatrixDirections M₁ i,skewMatrixDirections M₂ i)
  have hB (i j : Fin 4) : B (q i).1 (q j).1 = M₁ i j :=
    skewMatrixDirections_pairing M₁ hDiag₁ hSkew₁ i j
  have hD (i j : Fin 4) : D (q i).2 (q j).2 = M₂ i j :=
    skewMatrixDirections_pairing M₂ hDiag₂ hSkew₂ i j
  have hExclusive (i j : Fin 4) : B (q i).1 (q j).1 = 0 ∨ D (q i).2 (q j).2 = 0 := by
    rw [hB,hD]
    by_contra! h
    have h₁ : (ZMod.chineseRemainder cop (M i j)).1 ≠ 0 := h.1
    have h₂ : (ZMod.chineseRemainder cop (M i j)).2 ≠ 0 := h.2
    exact hFull i j (by rw [crt_two_prime_addOrder hp hr cop,if_neg h₁,if_neg h₂])
  have hFirst : ∃ i j,B (q i).1 (q j).1 ≠ 0 := by
    obtain ⟨i,j,h⟩ := hR
    refine ⟨i,j,?_⟩
    rw [hB]
    intro he
    apply h
    apply E.injective
    rw [map_nsmul,map_zero]
    exact Prod.ext (by change r • M₁ i j = 0; simp [he])
      (ZModModule.char_nsmul_eq_zero r _)
  have hSecond : ∃ i j,D (q i).2 (q j).2 ≠ 0 := by
    obtain ⟨i,j,h⟩ := hP
    refine ⟨i,j,?_⟩
    rw [hD]
    intro he
    apply h
    apply E.injective
    rw [map_nsmul,map_zero]
    exact Prod.ext (ZModModule.char_nsmul_eq_zero p _)
      (by change p • M₂ i j = 0; simp [he])
  have hG (x : G) : p • x = 0 :=
    Prod.ext (funext fun i => ZModModule.char_nsmul_eq_zero p (x.1 i))
      (funext fun i => ZModModule.char_nsmul_eq_zero p (x.2 i))
  have hK (x : K) : r • x = 0 :=
    Prod.ext (funext fun i => ZModModule.char_nsmul_eq_zero r (x.1 i))
      (funext fun i => ZModModule.char_nsmul_eq_zero r (x.2 i))
  have hCov := cover_four_mixed_product hp hr hpo hro cop hG hK B D
    standardProfilePairing_alt standardProfilePairing_alt q hExclusive hFirst hSecond
  have hFullProfile : Function.Surjective (directionProfile P q) := by
    intro z
    obtain ⟨x,hx⟩ := skewMatrixDirections_full M₁ (fun i => (z i).1)
    obtain ⟨y,hy⟩ := skewMatrixDirections_full M₂ (fun i => (z i).2)
    refine ⟨(x,y),?_⟩
    funext i
    exact Prod.ext (congrFun hx i) (congrFun hy i)
  have hAlt (x : G × K) : P x x = 0 :=
    Prod.ext (standardProfilePairing_alt x.1) (standardProfilePairing_alt x.2)
  have hProfile := cover_of_surjective_profiles P hAlt q hFullProfile hCov
  apply cover_of_profile_transport (Equiv.refl (Fin 4)) E M (fun i j => P (q i) (q j)) ?_ hProfile
  intro i j
  exact Prod.ext (hB i j) (hD i j)

open OMA.S_mo_482432

/-- Every instance with at most four directions over a product of two
distinct odd primes satisfies the original inequality. -/
theorem mo_482432_two_prime_at_most_four {p r n : ℕ}
    (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r) (hpo : p % 2 = 1) (hro : r % 2 = 1)
    (P Q : Finset (Vec (p*r) n)) (hSize : Q.card ≤ 4)
    (detects : ∀ x ∈ P,∃ q ∈ Q,pairing x q ≠ 0) :
    P.card ≤ (values P Q).ncard := by
  refine mo_482432_four_from_mixed_matrices hp hr cop hpo hro ?_ P Q hSize detects
  intro I _ hI M hDiag hSkew hFull hP hR
  let e : I ≃ Fin 4 := (Fintype.equivFin I).trans (finCongr hI)
  let N (i j : Fin 4) := M (e.symm i) (e.symm j)
  have hP' : ∃ i j,p • N i j ≠ 0 := by
    obtain ⟨i,j,h⟩ := hP
    exact ⟨e i,e j,by simpa [N] using h⟩
  have hR' : ∃ i j,r • N i j ≠ 0 := by
    obtain ⟨i,j,h⟩ := hR
    exact ⟨e i,e j,by simpa [N] using h⟩
  apply cover_of_profile_transport e (AddEquiv.refl _) M N (by simp [N])
  exact cover_four_mixed_profiles hp hr cop hpo hro N (fun i => hDiag _) (fun i j => hSkew _ _)
    (fun i j => hFull _ _) hP' hR'

end NonorthogonalSums

#print axioms NonorthogonalSums.cover_four_mixed_profiles
#print axioms NonorthogonalSums.mo_482432_two_prime_at_most_four
