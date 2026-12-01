import ThreeDirections

namespace NonorthogonalSums

open OMA.S_mo_482432

def vectorsCRT {p r : ℕ} (cop : p.Coprime r) (n : ℕ) :
    Vec (p*r) n ≃+ (Vec p n × Vec r n) where
  toFun x := (fun i => (ZMod.chineseRemainder cop (x i)).1,
    fun i => (ZMod.chineseRemainder cop (x i)).2)
  invFun y i := (ZMod.chineseRemainder cop).symm (y.1 i,y.2 i)
  left_inv x := by
    funext i
    exact (ZMod.chineseRemainder cop).symm_apply_apply (x i)
  right_inv y := by
    apply Prod.ext <;> funext i
    · exact congrArg Prod.fst ((ZMod.chineseRemainder cop).apply_symm_apply (y.1 i,y.2 i))
    · exact congrArg Prod.snd ((ZMod.chineseRemainder cop).apply_symm_apply (y.1 i,y.2 i))
  map_add' x y := by
    apply Prod.ext <;> funext i
    · exact congrArg Prod.fst ((ZMod.chineseRemainder cop).map_add (x i) (y i))
    · exact congrArg Prod.snd ((ZMod.chineseRemainder cop).map_add (x i) (y i))

private theorem pairing_ringHom {m k n : ℕ} (f : ZMod m →+* ZMod k) (x y : Vec m n) :
    f (pairing x y) = pairing (fun i => f (x i)) (fun i => f (y i)) := by
  classical
  simp only [pairing,map_sum,map_mul]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl ?_)
  intro j _
  by_cases hi : i < j <;> by_cases hj : j < i <;> simp [hi,hj]

theorem vectorsCRT_pairing {p r n : ℕ} (cop : p.Coprime r) (x y : Vec (p*r) n) :
    ZMod.chineseRemainder cop (matrixPairing x y) =
      productPairing matrixPairing matrixPairing (vectorsCRT cop n x) (vectorsCRT cop n y) := by
  exact Prod.ext
    (pairing_ringHom ((RingHom.fst (ZMod p) (ZMod r)).comp (ZMod.chineseRemainder cop).toRingHom) x y)
    (pairing_ringHom ((RingHom.snd (ZMod p) (ZMod r)).comp (ZMod.chineseRemainder cop).toRingHom) x y)

theorem cover_matrix_signedTriple {p r n : ℕ} (hp : p.Prime) (hr : r.Prime)
    (cop : p.Coprime r) (hpOdd : p % 2 = 1) (hrOdd : r % 2 = 1)
    (u v w : Vec (p*r) n) :
    HasCover (directionStep matrixPairing (signedTriple u v w))
      (active matrixPairing (signedTriple u v w)) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero r := ⟨hr.ne_zero⟩
  let E := (vectorsCRT cop n).symm
  let B : Pairing (Vec (p*r) n) (ZMod (p*r)) := matrixPairing
  let P : Pairing (Vec p n × Vec r n) (ZMod p × ZMod r) :=
    productPairing matrixPairing matrixPairing
  refine cover_via_zero_equiv E P B (signedTriple u v w) ?_ ?_
  · intro x y
    have h := vectorsCRT_pairing cop (E x) (E y)
    have he : ZMod.chineseRemainder cop (B (E x) (E y)) = P x y := by
      change ZMod.chineseRemainder cop (B (E x) (E y)) =
        P (vectorsCRT cop n (E x)) (vectorsCRT cop n (E y)) at h
      simpa only [E,AddEquiv.apply_symm_apply] using h
    rw [← he]
    constructor
    · intro he'
      exact (ZMod.chineseRemainder cop).injective (he'.trans (map_zero _).symm)
    · intro he'
      rw [he',map_zero]
  · rw [preimage_signedTriple]
    apply cover_product_signedTriple hp hr hpOdd hrOdd cop ?_ ?_
      matrixPairing matrixPairing matrixPairing_alt matrixPairing_alt
    · intro x
      funext i
      exact ZModModule.char_nsmul_eq_zero p (x i)
    · intro x
      funext i
      exact ZModModule.char_nsmul_eq_zero r (x i)

private theorem exists_triple_of_card_le_three {N : Type*} [DecidableEq N]
    (Q : Finset N) (hNonempty : Q.Nonempty) (hCard : Q.card ≤ 3) :
    ∃ u v w, Q = {u,v,w} := by
  have hPos := Finset.card_pos.mpr hNonempty
  have h : Q.card = 1 ∨ Q.card = 2 ∨ Q.card = 3 := by omega
  rcases h with h | h | h
  · obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp h
    exact ⟨x,x,x,by simp⟩
  · obtain ⟨x,y,_,rfl⟩ := Finset.card_eq_two.mp h
    exact ⟨x,y,y,by simp⟩
  · obtain ⟨x,y,z,_,_,_,rfl⟩ := Finset.card_eq_three.mp h
    exact ⟨x,y,z,rfl⟩

theorem mem_signedTriple_iff {N : Type*} [AddCommGroup N] [DecidableEq N]
    {u v w q : N} :
    q ∈ signedTriple u v w ↔ ∃ z ∈ ({u,v,w} : Finset N), q = z ∨ q = -z := by
  simp only [signedTriple,adjoinSigned,Set.mem_ofPred_eq,Set.mem_empty_iff_false,false_or,
    Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro (((h | h) | h | h) | h | h)
    · exact ⟨w,Or.inr (Or.inr rfl),Or.inl h⟩
    · exact ⟨w,Or.inr (Or.inr rfl),Or.inr h⟩
    · exact ⟨v,Or.inr (Or.inl rfl),Or.inl h⟩
    · exact ⟨v,Or.inr (Or.inl rfl),Or.inr h⟩
    · exact ⟨u,Or.inl rfl,Or.inl h⟩
    · exact ⟨u,Or.inl rfl,Or.inr h⟩
  · rintro ⟨z,rfl | rfl | rfl,h⟩ <;> tauto

/-- A cover for the signed directions in the original statement yields
the corresponding inequality for the original sums and differences. -/
theorem matrix_values_bound_of_cover {m n : ℕ} [NeZero m]
    (P Q : Finset (Vec m n)) (A : Set (Vec m n))
    (hDir : ∀ q, q ∈ A ↔ ∃ z ∈ Q, q = z ∨ q = -z)
    (hCover : HasCover (directionStep matrixPairing A) (active matrixPairing A))
    (detects : ∀ x ∈ P, ∃ q ∈ Q, pairing x q ≠ 0) : P.card ≤ (values P Q).ncard := by
  classical
  obtain ⟨f,_,hInj,hStep⟩ := hCover
  have hActive (x : Vec m n) (hx : x ∈ P) : x ∈ active matrixPairing A := by
    obtain ⟨q,hq,hB⟩ := detects x hx
    exact ⟨q,(hDir q).mpr ⟨q,hq,Or.inl rfl⟩,hB⟩
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn f ?_ ?_
  · intro x hx
    obtain ⟨a,ha,hTest,hMove⟩ := hStep x (hActive x hx)
    obtain ⟨q,hq,e | e⟩ := (hDir a).mp ha
    · subst a
      exact ⟨x,hx,q,hq,hTest,Or.inl hMove⟩
    · subst a
      refine ⟨x,hx,q,hq,?_,Or.inr ?_⟩
      · simpa only [map_neg,neg_ne_zero,matrixPairing_apply] using hTest
      · simpa only [sub_eq_add_neg] using hMove
  · intro x hx y hy he
    exact hInj (hActive x hx) (hActive y hy) he

/-- MO-482432 in arbitrary dimension at the product of two distinct odd
primes, provided the input direction set has at most three elements. -/
theorem mo_482432_two_prime_at_most_three {p r n : ℕ} (hp : p.Prime) (hr : r.Prime)
    (cop : p.Coprime r) (hpOdd : p % 2 = 1) (hrOdd : r % 2 = 1)
    (P Q : Finset (Vec (p*r) n)) (hCard : Q.card ≤ 3)
    (detects : ∀ x ∈ P, ∃ q ∈ Q, pairing x q ≠ 0) :
    P.card ≤ (values P Q).ncard := by
  classical
  let : NeZero (p*r) := ⟨mul_ne_zero hp.ne_zero hr.ne_zero⟩
  by_cases hEmpty : Q.Nonempty
  swap
  · have hP : P = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro x hx
      obtain ⟨q,hq,_⟩ := detects x hx
      exact hEmpty ⟨q,hq⟩)
    simp [hP]
  obtain ⟨u,v,w,hQ⟩ := exists_triple_of_card_le_three Q hEmpty hCard
  let A := signedTriple u v w
  have hDir (q : Vec (p*r) n) : q ∈ A ↔ ∃ z ∈ Q, q = z ∨ q = -z := by
    rw [hQ]
    exact mem_signedTriple_iff
  exact matrix_values_bound_of_cover P Q A hDir
    (cover_matrix_signedTriple hp hr cop hpOdd hrOdd u v w) detects

end NonorthogonalSums

#print axioms NonorthogonalSums.cover_matrix_signedTriple
#print axioms NonorthogonalSums.mo_482432_two_prime_at_most_three