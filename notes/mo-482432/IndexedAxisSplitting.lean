import FiveDirectionLeaf
import SmallDirectionFamilies

namespace NonorthogonalSums

universe u

variable {G H C I : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup C]

private theorem preimage_indexed_signed_injective (f : G →+ H) (hf : Function.Injective f) (q : I → G) :
    f ⁻¹' indexedSignedDirections (f ∘ q) = indexedSignedDirections q := by
  ext x
  constructor
  · rintro ⟨i,h | h⟩
    · exact ⟨i,Or.inl (hf h)⟩
    · exact ⟨i,Or.inr (hf (h.trans (map_neg f _).symm))⟩
  · rintro ⟨i,rfl | rfl⟩
    · exact ⟨i,Or.inl rfl⟩
    · exact ⟨i,Or.inr (map_neg f _)⟩

private theorem cover_adjoin_zero (A : Pairing G C) (T : Set G)
    (hCover : HasCover (directionStep A T) (active A T)) :
    HasCover (directionStep A (adjoinSigned 0 T)) (active A (adjoinSigned 0 T)) := by
  have hSame : active A (adjoinSigned 0 T) = active A T := by
    ext x
    constructor
    · rintro ⟨q,(hq | rfl | rfl),h⟩
      · exact ⟨q,hq,h⟩
      · simp at h
      · simp at h
    · rintro ⟨q,hq,h⟩
      exact ⟨q,Or.inl hq,h⟩
  rw [hSame]
  exact hCover.mono_rel (by rintro x y ⟨q,hq,h,he⟩; exact ⟨q,Or.inl hq,h,he⟩)

private theorem cover_split_indexed_projection
    {V : Type u} [AddCommGroup V] {X : Type*} [AddCommGroup X] [Finite X]
    {d : ℕ} [NeZero d] (hd : 2 < d) (ho : d % 2 = 1)
    (A : Pairing V X) (alt : ∀ x,A x x = 0) (v w : V) (q : I → V)
    (φ : ZMod d →+ X) (hφ : Function.Injective φ) (W : AddSubgroup V)
    (e : (Grid d × W) ≃+ V) (e₁ : e ((1,0),0) = v) (e₂ : e ((0,1),0) = w)
    (hCoord : ∀ x y,splitPairing φ (pullPairing A W.subtype) x y = A (e x) (e y))
    (hCover : HasCover (directionStep (pullPairing A W.subtype)
      (indexedSignedDirections (fun i => (e.symm (q i)).2)))
      (active (pullPairing A W.subtype) (indexedSignedDirections (fun i => (e.symm (q i)).2))))
    [Finite V] :
    HasCover (directionStep A (adjoinSigned v (adjoinSigned w (indexedSignedDirections q))))
      (active A (adjoinSigned v (adjoinSigned w (indexedSignedDirections q)))) := by
  let : Fintype W := Fintype.ofFinite W
  let P := pullPairing A W.subtype
  let Q := adjoinSigned v (adjoinSigned w (indexedSignedDirections q))
  let T := e ⁻¹' Q
  let z := e.symm ∘ q
  have hTail : e ⁻¹' indexedSignedDirections q = indexedSignedDirections z := by
    have hq : q = e.toAddMonoidHom ∘ z := by funext i; exact (e.apply_symm_apply _).symm
    conv_lhs => rw [hq]
    exact preimage_indexed_signed_injective e.toAddMonoidHom e.injective z
  have hT : T = adjoinSigned ((1,0),0) (adjoinSigned ((0,1),0) (indexedSignedDirections z)) := by
    change e ⁻¹' adjoinSigned v (adjoinSigned w (indexedSignedDirections q)) = _
    rw [preimage_adjoinSigned_equiv,preimage_adjoinSigned_equiv,hTail,← e₁,← e₂,
      e.symm_apply_apply,e.symm_apply_apply]
  have hNeg : ∀ x ∈ T,-x ∈ T := by
    rw [hT]
    apply adjoinSigned_neg
    apply adjoinSigned_neg
    rintro x ⟨i,rfl | rfl⟩
    · exact ⟨i,Or.inr rfl⟩
    · exact ⟨i,Or.inl (neg_neg _)⟩
  have hv : ((1,0),0) ∈ T := by rw [hT]; exact Or.inr (Or.inl rfl)
  have hw : ((0,1),0) ∈ T := by rw [hT]; exact Or.inl (Or.inr (Or.inl rfl))
  have hProj : Prod.snd '' T = adjoinSigned 0 (indexedSignedDirections (fun i => (z i).2)) := by
    rw [hT]
    let f := AddMonoidHom.snd (Grid d) W
    change f '' adjoinSigned _ (adjoinSigned _ (indexedSignedDirections z)) = _
    rw [image_adjoinSigned,image_adjoinSigned,image_indexed_signed_of_neg z f (fun i => map_neg f (z i))]
    change adjoinSigned (0 : W) (adjoinSigned 0 (indexedSignedDirections (fun i => (z i).2))) = _
    ext x
    simp only [adjoinSigned,Set.mem_ofPred_eq,neg_zero]
    tauto
  apply cover_via_addEquiv e A (splitPairing φ P) Q hCoord
  apply split_pairing_cover hd ho φ hφ P (fun x => alt x.1) T hNeg hv hw
  rw [hProj]
  exact cover_adjoin_zero P _ hCover

set_option maxHeartbeats 1800000 in
/-- An axis pair whose order annihilates all incident pairings removes
both axes. The cover for the remaining indexed family may be supplied
uniformly on the resulting orthogonal complement. -/
theorem cover_indexed_splittable_pair_with_coordinates {V : Type u} [AddCommGroup V] [Finite V]
    [Finite C] [IsAddCyclic C] (hOdd : ∀ x : C,addOrderOf x % 2 = 1)
    (B : Pairing V C) (alt : ∀ x,B x x = 0) (u v : V) (q : I → V)
    (huv : B u v ≠ 0)
    (hAnn : ∀ i,addOrderOf (B u v) • B (q i) u = 0 ∧ addOrderOf (B u v) • B (q i) v = 0)
    (hRemaining : ∀ (H : Type u) [AddCommGroup H] [Finite H], ∀ (P : Pairing H C),
      (∀ x,P x x = 0) → ∀ z : I → H,
      (∀ i j,addOrderOf (B u v) • (B (q i) (q j) - P (z i) (z j)) = 0) →
      (∃ s t : I → ℕ,∀ i j,B (q i) (q j) = P (z i) (z j) + s j • B (q i) u + t j • B (q i) v) →
      HasCover (directionStep P (indexedSignedDirections z)) (active P (indexedSignedDirections z))) :
    HasCover (directionStep B (adjoinSigned u (adjoinSigned v (indexedSignedDirections q))))
      (active B (adjoinSigned u (adjoinSigned v (indexedSignedDirections q)))) := by
  classical
  let c := B u v
  let d := addOrderOf c
  have d0 : 0 < d := addOrderOf_pos c
  have dOdd : d % 2 = 1 := hOdd c
  have dNotOne : d ≠ 1 := fun h => huv (AddMonoid.addOrderOf_eq_one_iff.mp h)
  have hd : 2 < d := by omega
  let : NeZero d := ⟨d0.ne'⟩
  obtain ⟨φ,hφ,hφ1,hRange⟩ := cyclic_axis_range c d0
  let D := φ.range
  let W := axisDomain B D u v
  let Q := adjoinSigned u (adjoinSigned v (indexedSignedDirections q))
  have hc : c ∈ D := (hRange c).mpr (addOrderOf_nsmul_eq_zero c)
  have hu : u ∈ W := (axisDomain_mem B D u v u).mpr ⟨by rw [alt]; exact D.zero_mem,hc⟩
  have hv : v ∈ W := (axisDomain_mem B D u v v).mpr ⟨
    by rw [pairing_skew B alt v u]; exact D.neg_mem hc,by rw [alt]; exact D.zero_mem⟩
  have hq (i : I) : q i ∈ W := ⟨(hRange _).mpr (hAnn i).1,(hRange _).mpr (hAnn i).2⟩
  have hQ : Q ⊆ W := by
    rintro x ((⟨i,rfl | rfl⟩ | rfl | rfl) | rfl | rfl)
    · exact hq i
    · exact W.neg_mem (hq i)
    · exact hv
    · exact W.neg_mem hv
    · exact hu
    · exact W.neg_mem hu
  apply axisDomain_extend B D u v Q (Or.inr (Or.inl rfl)) (Or.inl (Or.inr (Or.inl rfl))) hQ
  let U : W := ⟨u,hu⟩
  let V' : W := ⟨v,hv⟩
  let t (i : I) : W := ⟨q i,hq i⟩
  let S := adjoinSigned U (adjoinSigned V' (indexedSignedDirections t))
  let P := pullPairing B W.subtype
  have hPre : W.subtype ⁻¹' Q = S := by
    change W.subtype ⁻¹' adjoinSigned (W.subtype U) (adjoinSigned (W.subtype V')
      (indexedSignedDirections (W.subtype ∘ t))) = _
    simp only [preimage_adjoinSigned W.subtype Subtype.val_injective,
      preimage_indexed_signed_injective W.subtype Subtype.val_injective]
    rfl
  change HasCover (directionStep P (W.subtype ⁻¹' Q)) (active P (W.subtype ⁻¹' Q))
  rw [hPre]
  have hAltP (x : W) : P x x = 0 := alt x.1
  let π := QuotientAddGroup.mk' P.ker
  let A := radicalPairing P hAltP
  have hAltA : ∀ x,A x x = 0 := radicalPairing_alt P hAltP
  have kills (q : W) (h : ∀ x,P x q ∈ D) : d • π q = 0 := by
    rw [← map_nsmul]
    apply AddMonoidHom.mem_ker.mp
    rw [QuotientAddGroup.ker_mk']
    apply AddMonoidHom.mem_ker.mpr
    ext x
    change (P.flip x) (d • q) = 0
    rw [map_nsmul,AddMonoidHom.flip_apply,pairing_skew P hAltP q x,smul_neg,
      (hRange _).mp (h x),neg_zero]
  have hR₁ (x : W) : P x U ∈ D := x.2.1
  have hR₂ (x : W) : P x V' ∈ D := x.2.2
  have hAxis₁ (x : W ⧸ P.ker) : A x (π U) ∈ D := by
    obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective P.ker x
    exact hR₁ y
  have hAxis₂ (x : W ⧸ P.ker) : A x (π V') ∈ D := by
    obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective P.ker x
    exact hR₂ y
  apply cover_lift_pairing π P A S (fun _ _ => rfl)
  change HasCover (directionStep A (π '' adjoinSigned U (adjoinSigned V' (indexedSignedDirections t))))
    (active A (π '' adjoinSigned U (adjoinSigned V' (indexedSignedDirections t))))
  rw [image_adjoinSigned,image_adjoinSigned,image_indexed_signed_of_neg t π (fun i => map_neg π (t i))]
  obtain ⟨H,e,e₁,e₂,hCoord⟩ := plane_split A hAltA φ hφ _ _
    (kills U hR₁) (kills V' hR₂) hφ1.symm hAxis₁ hAxis₂
  let L := pullPairing A H.subtype
  let z (i : I) := (e.symm (π (t i))).2
  have hValues (i j : I) : addOrderOf (B u v) • (B (q i) (q j) - L (z i) (z j)) = 0 := by
    let x := e.symm (π (t i))
    let y := e.symm (π (t j))
    have he : splitPairing φ L x y = B (q i) (q j) := by
      calc
        _ = A (e x) (e y) := hCoord x y
        _ = A (π (t i)) (π (t j)) := by simp only [x,y,e.apply_symm_apply]
        _ = _ := rfl
    rw [← he,splitPairing_apply]
    change d • (φ (x.1.1 * y.1.2 - x.1.2 * y.1.1) + L (z i) (z j) - L (z i) (z j)) = 0
    rw [add_sub_cancel_right]
    exact (hRange _).mp ⟨_,rfl⟩
  let w (i : I) := e.symm (π (t i))
  let s₁ (i : I) := (w i).1.1.val
  let s₂ (i : I) := (w i).1.2.val
  have hCoords (i j : I) :
      B (q i) (q j) = L (z i) (z j) + s₁ j • B (q i) u + s₂ j • B (q i) v := by
    have hDec : w j = s₁ j • (((1,0),0) : Grid d × H) + s₂ j • ((0,1),0) + (0,z j) := by
      apply Prod.ext
      · apply Prod.ext
        · change (w j).1.1 = s₁ j • (1 : ZMod d) + s₂ j • 0 + 0
          simp [s₁,nsmul_eq_mul]
        · change (w j).1.2 = s₁ j • (0 : ZMod d) + s₂ j • 1 + 0
          simp [s₂,nsmul_eq_mul]
      · change z j = s₁ j • (0 : H) + s₂ j • 0 + z j
        simp
    have hSum : π (t j) = s₁ j • π U + s₂ j • π V' + e (0,z j) := by
      have he := congrArg e hDec
      simpa only [w,e.apply_symm_apply,map_add,map_nsmul,e₁,e₂] using he
    have hOrth : A (π (t i)) (e (0,z j)) = L (z i) (z j) := by
      calc
        _ = A (e (w i)) (e (0,z j)) := by simp only [w,e.apply_symm_apply]
        _ = splitPairing φ L (w i) (0,z j) := (hCoord _ _).symm
        _ = _ := by
          rw [splitPairing_apply]
          change φ ((w i).1.1 * 0 - (w i).1.2 * 0) + L (z i) (z j) = L (z i) (z j)
          simp
    calc
      B (q i) (q j) = A (π (t i)) (π (t j)) := rfl
      _ = s₁ j • A (π (t i)) (π U) + s₂ j • A (π (t i)) (π V') + L (z i) (z j) := by
        rw [hSum,map_add,map_add,map_nsmul,map_nsmul,hOrth]
      _ = _ := by
        change s₁ j • B (q i) u + s₂ j • B (q i) v + L (z i) (z j) = _
        abel
  exact cover_split_indexed_projection hd dOdd A hAltA _ _ (π ∘ t) φ hφ H e e₁ e₂ hCoord
    (hRemaining H L (fun x => hAltA x.1) z hValues ⟨s₁,s₂,hCoords⟩)

set_option maxHeartbeats 800000 in
/-- Splitting a pair preserves all other pairing values modulo the cyclic
subgroup generated by its pairing. -/
theorem cover_indexed_splittable_pair_with_projection {V : Type u} [AddCommGroup V] [Finite V]
    [Finite C] [IsAddCyclic C] (hOdd : ∀ x : C,addOrderOf x % 2 = 1)
    (B : Pairing V C) (alt : ∀ x,B x x = 0) (u v : V) (q : I → V)
    (huv : B u v ≠ 0)
    (hAnn : ∀ i,addOrderOf (B u v) • B (q i) u = 0 ∧ addOrderOf (B u v) • B (q i) v = 0)
    (hRemaining : ∀ (H : Type u) [AddCommGroup H] [Finite H], ∀ (P : Pairing H C),
      (∀ x,P x x = 0) → ∀ z : I → H,
      (∀ i j,addOrderOf (B u v) • (B (q i) (q j) - P (z i) (z j)) = 0) →
      HasCover (directionStep P (indexedSignedDirections z)) (active P (indexedSignedDirections z))) :
    HasCover (directionStep B (adjoinSigned u (adjoinSigned v (indexedSignedDirections q))))
      (active B (adjoinSigned u (adjoinSigned v (indexedSignedDirections q)))) := by
  apply cover_indexed_splittable_pair_with_coordinates hOdd B alt u v q huv hAnn
  intro H _ _ P hAltP z hValues _
  exact hRemaining H P hAltP z hValues

set_option maxHeartbeats 800000 in
/-- The axis pair can be removed when the resulting indexed family
has a cover without any further restrictions. -/
theorem cover_indexed_splittable_pair {V : Type u} [AddCommGroup V] [Finite V]
    [Finite C] [IsAddCyclic C] (hOdd : ∀ x : C,addOrderOf x % 2 = 1)
    (B : Pairing V C) (alt : ∀ x,B x x = 0) (u v : V) (q : I → V)
    (huv : B u v ≠ 0)
    (hAnn : ∀ i,addOrderOf (B u v) • B (q i) u = 0 ∧ addOrderOf (B u v) • B (q i) v = 0)
    (hRemaining : ∀ (H : Type u) [AddCommGroup H] [Finite H], ∀ (P : Pairing H C),
      (∀ x,P x x = 0) → ∀ z : I → H,
      HasCover (directionStep P (indexedSignedDirections z)) (active P (indexedSignedDirections z))) :
    HasCover (directionStep B (adjoinSigned u (adjoinSigned v (indexedSignedDirections q))))
      (active B (adjoinSigned u (adjoinSigned v (indexedSignedDirections q)))) := by
  apply cover_indexed_splittable_pair_with_projection hOdd B alt u v q huv hAnn
  intro H _ _ P hAltP z _
  exact hRemaining H P hAltP z

set_option maxHeartbeats 1200000 in
theorem cover_two_prime_splittable_pair_and_at_most_four {V : Type u} [AddCommGroup V] [Finite V]
    {p r k : ℕ} (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r)
    (hpo : p % 2 = 1) (hro : r % 2 = 1)
    (B : Pairing V (ZMod (p*r))) (alt : ∀ x,B x x = 0) (u v : V) (q : Fin k → V) (hk : k ≤ 4)
    (huv : B u v ≠ 0)
    (hAnn : ∀ i,addOrderOf (B u v) • B (q i) u = 0 ∧ addOrderOf (B u v) • B (q i) v = 0) :
    HasCover (directionStep B (adjoinSigned u (adjoinSigned v (indexedSignedDirections q))))
      (active B (adjoinSigned u (adjoinSigned v (indexedSignedDirections q)))) := by
  let : NeZero (p*r) := ⟨mul_ne_zero hp.ne_zero hr.ne_zero⟩
  apply cover_indexed_splittable_pair (zmod_addOrder_odd (by simp [Nat.mul_mod,hpo,hro])) B alt u v q huv hAnn
  intro H _ _ P hAltP z
  exact cover_zmod_at_most_four hp hr cop hpo hro P hAltP z hk

open OMA.S_mo_482432

set_option maxHeartbeats 1200000 in
/-- The original bound for one splittable pair and at most four other directions. -/
theorem mo_482432_two_prime_splittable_pair_and_at_most_four
    {p r n : ℕ} (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r)
    (hpo : p % 2 = 1) (hro : r % 2 = 1)
    (P Q T : Finset (Vec (p*r) n)) (u v : Vec (p*r) n) (hQ : Q = insert u (insert v T))
    (hSize : T.card ≤ 4) (huv : pairing u v ≠ 0)
    (hAnnihilates : ∀ w ∈ T,addOrderOf (pairing u v) • pairing w u = 0 ∧
      addOrderOf (pairing u v) • pairing w v = 0)
    (hDetect : ∀ x ∈ P,∃ w ∈ Q,pairing x w ≠ 0) :
    P.card ≤ (values P Q).ncard := by
  classical
  let : NeZero (p*r) := ⟨mul_ne_zero hp.ne_zero hr.ne_zero⟩
  let e := Fintype.equivFin {x // x ∈ T}
  let q (i : Fin (Fintype.card {x // x ∈ T})) : Vec (p*r) n := (e.symm i).1
  have hq : Fintype.card {x // x ∈ T} ≤ 4 := by simpa only [Fintype.card_coe] using hSize
  apply matrix_values_bound_of_cover P Q (adjoinSigned u (adjoinSigned v (indexedSignedDirections q))) ?_ ?_ hDetect
  · intro x
    rw [hQ]
    constructor
    · rintro ((⟨i,he⟩ | he | he) | he | he)
      · exact ⟨q i,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (e.symm i).2),he⟩
      · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),Or.inl he⟩
      · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),Or.inr he⟩
      · exact ⟨u,Finset.mem_insert_self _ _,Or.inl he⟩
      · exact ⟨u,Finset.mem_insert_self _ _,Or.inr he⟩
    · rintro ⟨w,hw,he⟩
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact Or.inr he
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact Or.inl (Or.inr he)
      · exact Or.inl (Or.inl ⟨e ⟨w,hw⟩,by simpa only [q,e.symm_apply_apply] using he⟩)
  · exact cover_two_prime_splittable_pair_and_at_most_four hp hr cop hpo hro matrixPairing matrixPairing_alt
      u v q hq huv (fun i => hAnnihilates _ (e.symm i).2)

end NonorthogonalSums

#print axioms NonorthogonalSums.cover_indexed_splittable_pair_with_coordinates
#print axioms NonorthogonalSums.cover_indexed_splittable_pair_with_projection
#print axioms NonorthogonalSums.cover_indexed_splittable_pair
#print axioms NonorthogonalSums.cover_two_prime_splittable_pair_and_at_most_four
#print axioms NonorthogonalSums.mo_482432_two_prime_splittable_pair_and_at_most_four
