import SecondSupportReduction

namespace NonorthogonalSums

universe u

set_option maxHeartbeats 1300000 in
/-- Splitting a pair supported on the first prime preserves every
retained second-prime pairing. In the first prime its effect is a
column update using the two columns of the removed directions. -/
theorem cover_indexed_first_prime_axes {V : Type u} [AddCommGroup V] [Finite V]
    {I : Type*} {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r)
    (hpOdd : p % 2 = 1) (hrOdd : r % 2 = 1)
    (B : Pairing V (ZMod (p*r))) (alt : ∀ x,B x x = 0)
    (u v : V) (q : I → V) (hNonzero : B u v ≠ 0)
    (hSecond : (ZMod.chineseRemainder cop (B u v)).2 = 0)
    (hIncident : ∀ i,(ZMod.chineseRemainder cop (B (q i) u)).2 = 0 ∧
      (ZMod.chineseRemainder cop (B (q i) v)).2 = 0)
    (projected : ∀ (W : Type u) [AddCommGroup W] [Finite W],
      ∀ (D : Pairing W (ZMod (p*r))), (∀ x,D x x = 0) → ∀ z : I → W,
      (∀ i j,(ZMod.chineseRemainder cop (D (z i) (z j))).2 =
        (ZMod.chineseRemainder cop (B (q i) (q j))).2) →
      (∃ s t : I → ℕ,∀ i j,B (q i) (q j) = D (z i) (z j) + s j • B (q i) u + t j • B (q i) v) →
      HasCover (directionStep D (indexedSignedDirections z)) (active D (indexedSignedDirections z))) :
    HasCover (directionStep B (adjoinSigned u (adjoinSigned v (indexedSignedDirections q))))
      (active B (adjoinSigned u (adjoinSigned v (indexedSignedDirections q)))) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero r := ⟨hr.ne_zero⟩
  let : NeZero (p*r) := ⟨mul_ne_zero hp.ne_zero hr.ne_zero⟩
  let : Fact r.Prime := ⟨hr⟩
  let E := (ZMod.chineseRemainder cop).toAddEquiv
  have hFirst : (E (B u v)).1 ≠ 0 := by
    intro h
    apply hNonzero
    apply E.injective
    rw [map_zero]
    exact Prod.ext h hSecond
  have hOrd : addOrderOf (B u v) = p := by
    rw [crt_two_prime_addOrder hp hr cop]
    change (if (E (B u v)).1 = 0 then 1 else p) * (if (E (B u v)).2 = 0 then 1 else r) = p
    simp [hFirst,show (E (B u v)).2 = 0 from hSecond]
  have kill (c : ZMod (p*r)) (hc : (E c).2 = 0) : addOrderOf (B u v) • c = 0 := by
    rw [hOrd]
    apply E.injective
    rw [map_nsmul,map_zero]
    exact Prod.ext (ZModModule.char_nsmul_eq_zero p _) (by
      change p • (E c).2 = 0
      rw [hc,nsmul_zero])
  have hpCast : (p : ZMod r) ≠ 0 := by
    intro h
    have hd := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff p r).mp h) (Nat.dvd_refl r)
    have hg : p.gcd r = 1 := cop
    rw [hg] at hd
    exact hr.ne_one (Nat.dvd_one.mp hd)
  have hOdd : ∀ z : ZMod (p*r),addOrderOf z % 2 = 1 :=
    zmod_addOrder_odd (by simp [Nat.mul_mod,hpOdd,hrOdd])
  apply cover_indexed_splittable_pair_with_coordinates hOdd B alt u v q hNonzero
    (fun i => ⟨kill _ (hIncident i).1,kill _ (hIncident i).2⟩)
  intro W _ _ D hAltD z difference coordinates
  apply projected W D hAltD z ?_ coordinates
  intro i j
  have h := difference i j
  rw [hOrd] at h
  have h2 := congrArg Prod.snd (congrArg E h)
  rw [map_nsmul,map_sub,map_zero] at h2
  change p • ((E (B (q i) (q j))).2 - (E (D (z i) (z j))).2) = 0 at h2
  rw [nsmul_eq_mul] at h2
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hpCast)).symm

end NonorthogonalSums

#print axioms NonorthogonalSums.cover_indexed_first_prime_axes
