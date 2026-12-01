import TripleDominatingPair
import PairingProfileCovers

namespace NonorthogonalSums

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

def signedQuad (u v w z : G) : Set G :=
  adjoinSigned u (signedTriple v w z)

private theorem preimage_adjoinSigned_equiv (e : G ≃+ H) (u : H) (S : Set H) :
    e ⁻¹' adjoinSigned u S = adjoinSigned (e.symm u) (e ⁻¹' S) := by
  have h := preimage_adjoinSigned e.toAddMonoidHom e.injective (e.symm u) S
  change e ⁻¹' adjoinSigned (e (e.symm u)) S = adjoinSigned (e.symm u) (e ⁻¹' S) at h
  rwa [e.apply_symm_apply] at h

set_option maxHeartbeats 1000000 in
theorem cover_signedQuad_full_order [Finite G] {m : ℕ} [NeZero m]
    (hm : 2 < m) (ho : m % 2 = 1) (hG : ∀ x : G, m • x = 0)
    (B : Pairing G (ZMod m)) (alt : ∀ x, B x x = 0)
    (u v w z : G) (hOrd : addOrderOf (B u v) = m) :
    HasCover (directionStep B (signedQuad u v w z)) (active B (signedQuad u v w z)) := by
  obtain ⟨φ,hφ,U,e,e₁,e₂,hCoord⟩ := plane_split_full_order B alt u v (hG u) (hG v) hOrd
  let : Fintype U := Fintype.ofFinite U
  let A : Pairing U (ZMod m) := pullPairing B U.subtype
  let S := signedQuad u v w z
  let T := e ⁻¹' S
  let c := e.symm w
  let d := e.symm z
  have hT : T = signedQuad ((1,0),0) ((0,1),0) c d := by
    change e ⁻¹' adjoinSigned u (signedTriple v w z) = _
    rw [preimage_adjoinSigned_equiv,preimage_signedTriple,← e₁,← e₂,
      e.symm_apply_apply,e.symm_apply_apply]
    rfl
  have hNeg : ∀ x ∈ T, -x ∈ T := by
    rw [hT]
    exact adjoinSigned_neg _ _ (signedTriple_neg _ _ _)
  have h₁ : ((1,0),0) ∈ T := by
    rw [hT]
    exact Or.inr (Or.inl rfl)
  have h₂ : ((0,1),0) ∈ T := by
    rw [hT]
    exact Or.inl (Or.inr (Or.inl rfl))
  have hProj : Prod.snd '' T = signedTriple 0 c.2 d.2 := by
    rw [hT]
    change AddMonoidHom.snd (Grid m) U '' adjoinSigned _ (signedTriple _ c d) = _
    rw [image_adjoinSigned,image_signedTriple]
    change adjoinSigned 0 (signedTriple 0 c.2 d.2) = _
    ext x
    simp only [signedTriple,adjoinSigned,Set.mem_ofPred_eq,neg_zero]
    tauto
  have hA (x : U) : A x x = 0 := alt x.1
  have hCover : HasCover (directionStep A (Prod.snd '' T)) (active A (Prod.snd '' T)) := by
    rw [hProj,signedTriple_rotate 0 c.2 d.2]
    by_cases h : A c.2 d.2 = 0
    · exact isotropic_cover A _ (signedTriple_isotropic A hA _ _ _ h (by simp) (by simp))
    · exact cover_signedTriple_dominating_pair (zmod_addOrder_odd ho) A hA c.2 d.2 (0 : U) h (by simp) (by simp)
  exact cover_via_addEquiv e B (splitPairing φ A) S hCoord
    (split_pairing_cover hm ho φ hφ A hA T hNeg h₁ h₂ hCover)

open OMA.S_mo_482432

private theorem mem_signedQuad_iff {N : Type*} [AddCommGroup N] [DecidableEq N]
    {u v w z x : N} :
    x ∈ signedQuad u v w z ↔ ∃ q ∈ ({u,v,w,z} : Finset N), x = q ∨ x = -q := by
  constructor
  · rintro (hx | he | he)
    · obtain ⟨q,hq,h⟩ := mem_signedTriple_iff.mp hx
      exact ⟨q,Finset.mem_insert_of_mem hq,h⟩
    · exact ⟨u,Finset.mem_insert_self _ _,Or.inl he⟩
    · exact ⟨u,Finset.mem_insert_self _ _,Or.inr he⟩
  · rintro ⟨q,hq,h⟩
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact Or.inr h
    · exact Or.inl (mem_signedTriple_iff.mpr ⟨q,hq,h⟩)

set_option maxHeartbeats 800000 in
theorem mo_482432_four_of_full_order {m n : ℕ}
    (hm : 2 < m) (ho : m % 2 = 1) (P Q : Finset (Vec m n)) (hSize : Q.card = 4)
    (u : Vec m n) (hu : u ∈ Q) (v : Vec m n) (hv : v ∈ Q)
    (hOrd : addOrderOf (pairing u v) = m)
    (detects : ∀ x ∈ P, ∃ q ∈ Q, pairing x q ≠ 0) :
    P.card ≤ (values P Q).ncard := by
  classical
  let : NeZero m := ⟨by omega⟩
  have hne : v ≠ u := by
    intro h
    subst v
    have ha : pairing u u = 0 := matrixPairing_alt u
    rw [ha,addOrderOf_zero] at hOrd
    omega
  let A := Q.erase u
  let T := A.erase v
  have hvA : v ∈ A := Finset.mem_erase.mpr ⟨hne,hv⟩
  have hCard : T.card = 2 := by
    change (Q.erase u |>.erase v).card = 2
    rw [Finset.card_erase_of_mem hvA,Finset.card_erase_of_mem hu,hSize]
  obtain ⟨w,z,_,hT⟩ := Finset.card_eq_two.mp hCard
  have hQ : Q = {u,v,w,z} := by
    calc
      Q = insert u A := (Finset.insert_erase hu).symm
      _ = insert u (insert v T) := congrArg (insert u) (Finset.insert_erase hvA).symm
      _ = _ := by rw [hT]
  exact matrix_values_bound_of_cover P Q (signedQuad u v w z)
    (fun q => by rw [hQ]; exact mem_signedQuad_iff)
    (cover_signedQuad_full_order hm ho (fun x => funext (fun i => ZModModule.char_nsmul_eq_zero m (x i)))
      matrixPairing matrixPairing_alt u v w z hOrd) detects

set_option maxHeartbeats 800000 in
/-- For four directions at a product of two distinct odd primes, it remains
to cover only the four-coordinate matrices with both prime orders and no
pairing of full product order. -/
theorem mo_482432_four_from_mixed_matrices {p r n : ℕ} (hp : p.Prime) (hr : r.Prime)
    (cop : p.Coprime r) (hpOdd : p % 2 = 1) (hrOdd : r % 2 = 1)
    (hMixed : ∀ (I : Type) [Fintype I], Fintype.card I = 4 →
      ∀ (M : I → I → ZMod (p*r)), (∀ i, M i i = 0) →
      (∀ i j, M i j = -M j i) → (∀ i j, addOrderOf (M i j) ≠ p*r) →
      (∃ i j, p • M i j ≠ 0) → (∃ i j, r • M i j ≠ 0) →
      HasCover (profileStep M) {x : I → ZMod (p*r) | x ≠ 0})
    (P Q : Finset (Vec (p*r) n)) (hSize : Q.card ≤ 4)
    (detects : ∀ x ∈ P, ∃ q ∈ Q, pairing x q ≠ 0) :
    P.card ≤ (values P Q).ncard := by
  classical
  by_cases hSmall : Q.card ≤ 3
  · exact mo_482432_two_prime_at_most_three hp hr cop hpOdd hrOdd P Q hSmall detects
  have hFour : Q.card = 4 := by omega
  have hm : 2 < p*r := by
    have hp3 : 2 < p := by have hh := hp.two_le; omega
    have hpLe : p ≤ p*r := by
      simpa only [mul_one] using Nat.mul_le_mul_left p (Nat.one_le_iff_ne_zero.mpr hr.ne_zero)
    exact lt_of_lt_of_le hp3 hpLe
  have ho : (p*r) % 2 = 1 := by simp [Nat.mul_mod p r,hpOdd,hrOdd]
  by_cases hFull : ∃ u ∈ Q, ∃ v ∈ Q, addOrderOf (pairing u v) = p*r
  · obtain ⟨u,hu,v,hv,h⟩ := hFull
    exact mo_482432_four_of_full_order hm ho P Q hFour u hu v hv h detects
  by_cases hP : ∀ u ∈ Q, ∀ v ∈ Q, p • pairing u v = 0
  · exact mo_482432_primary_pairings (e := 1) (mul_pos hp.pos hr.pos) hp hpOdd P Q detects
      (by simpa only [pow_one] using hP)
  by_cases hR : ∀ u ∈ Q, ∀ v ∈ Q, r • pairing u v = 0
  · exact mo_482432_primary_pairings (e := 1) (mul_pos hp.pos hr.pos) hr hrOdd P Q detects
      (by simpa only [pow_one] using hR)
  apply mo_482432_from_direction_matrix (mul_pos hp.pos hr.pos) P Q ?_ detects
  let I := {x : Vec (p*r) n // x ∈ Q}
  apply hMixed I (by simpa [I,Fintype.card_coe] using hFour) (fun i j => pairing i.1 j.1)
  · exact fun x => matrixPairing_alt x.1
  · exact fun x y => pairing_skew matrixPairing matrixPairing_alt x.1 y.1
  · exact fun x y h => hFull ⟨x.1,x.2,y.1,y.2,h⟩
  · push Not at hP
    obtain ⟨u,hu,v,hv,h⟩ := hP
    exact ⟨⟨u,hu⟩,⟨v,hv⟩,h⟩
  · push Not at hR
    obtain ⟨u,hu,v,hv,h⟩ := hR
    exact ⟨⟨u,hu⟩,⟨v,hv⟩,h⟩

end NonorthogonalSums

#print axioms NonorthogonalSums.mo_482432_four_of_full_order
#print axioms NonorthogonalSums.mo_482432_four_from_mixed_matrices