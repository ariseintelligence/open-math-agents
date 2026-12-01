import MixedCoreProof

namespace NonorthogonalSums

private theorem zmod_prime_order {p : ℕ} (hp : p.Prime) [NeZero p] (x : ZMod p) :
    addOrderOf x = if x = 0 then 1 else p := by
  classical
  by_cases hx : x = 0
  · simp [hx]
  · have hd := addOrderOf_dvd_of_nsmul_eq_zero (ZModModule.char_nsmul_eq_zero p x)
    have he := ((Nat.dvd_prime hp).mp hd).resolve_left
      (fun h => hx (AddMonoid.addOrderOf_eq_one_iff.mp h))
    simpa only [if_neg hx] using he

private theorem crt_nsmul_zero {p r : ℕ} (cop : p.Coprime r) (n : ℕ) (x : ZMod (p*r)) :
    n • x = 0 ↔ n • (ZMod.chineseRemainder cop x).1 = 0 ∧
      n • (ZMod.chineseRemainder cop x).2 = 0 := by
  let F : ZMod (p*r) →+ ZMod p × ZMod r := (ZMod.chineseRemainder cop).toAddMonoidHom
  have hEq : (n • x = 0) ↔ F (n • x) = F 0 :=
    ⟨congrArg F,fun h => (ZMod.chineseRemainder cop).injective h⟩
  rw [hEq,map_nsmul,map_zero]
  exact Prod.ext_iff

private theorem crt_addOrder_lcm {p r : ℕ} (cop : p.Coprime r) (x : ZMod (p*r)) :
    addOrderOf x = Nat.lcm (addOrderOf (ZMod.chineseRemainder cop x).1)
      (addOrderOf (ZMod.chineseRemainder cop x).2) := by
  have hEq (n : ℕ) :
      addOrderOf x ∣ n ↔ Nat.lcm (addOrderOf (ZMod.chineseRemainder cop x).1)
        (addOrderOf (ZMod.chineseRemainder cop x).2) ∣ n := by
    rw [Nat.lcm_dvd_iff]
    simp only [addOrderOf_dvd_iff_nsmul_eq_zero]
    exact crt_nsmul_zero cop n x
  exact Nat.dvd_antisymm ((hEq _).mpr dvd_rfl) ((hEq _).mp dvd_rfl)

/-- At a product of distinct primes, the additive order records which CRT
components of the value are nonzero. -/
theorem crt_two_prime_addOrder {p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (cop : p.Coprime r) (x : ZMod (p*r)) :
    addOrderOf x =
      (if (ZMod.chineseRemainder cop x).1 = 0 then 1 else p) *
      (if (ZMod.chineseRemainder cop x).2 = 0 then 1 else r) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero r := ⟨hr.ne_zero⟩
  rw [crt_addOrder_lcm cop, zmod_prime_order hp, zmod_prime_order hr]
  split <;> split <;> simp [cop.lcm_eq_mul]

/-- At two distinct primes, a mixed core must have a pairing of each prime
order, and no pairing can be nonzero in both factors. -/
theorem mixed_pairing_core_two_primes {p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (cop : p.Coprime r) {G : Type*} [AddCommGroup G]
    (B : Pairing G (ZMod (p*r))) (Q : Set G) :
    IsMixedPairingCore B Q ↔
      (∀ x ∈ B.ker, x = 0) ∧
      (∃ u ∈ Q, ∃ v ∈ Q, addOrderOf (B u v) = p) ∧
      (∃ u ∈ Q, ∃ v ∈ Q, addOrderOf (B u v) = r) ∧
      (∀ u ∈ Q, ∀ v ∈ Q, addOrderOf (B u v) ≠ p*r) := by
  classical
  let : NeZero (p*r) := ⟨mul_ne_zero hp.ne_zero hr.ne_zero⟩
  have hp1 : p ≠ 1 := hp.one_lt.ne'
  have hr1 : r ≠ 1 := hr.one_lt.ne'
  have hpr1 : p*r ≠ 1 := by
    have hlt : r < p*r := by
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt hr.pos
    exact (lt_trans hr.one_lt hlt).ne'
  have nonzero (x : ZMod (p*r)) (h : addOrderOf x ≠ 1) : x ≠ 0 :=
    fun hx => h (AddMonoid.addOrderOf_eq_one_iff.mpr hx)
  have order_cases (x : ZMod (p*r)) :
      addOrderOf x = 1 ∨ addOrderOf x = p ∨ addOrderOf x = r ∨ addOrderOf x = p*r := by
    rw [crt_two_prime_addOrder hp hr cop]
    split <;> split <;> simp
  have p_not_r : ¬ p ∣ r := by
    intro h
    have hg : p ∣ Nat.gcd p r := Nat.dvd_gcd dvd_rfl h
    change Nat.gcd p r = 1 at cop
    rw [cop] at hg
    exact hp.not_dvd_one hg
  have r_not_p : ¬ r ∣ p := by
    intro h
    have hg : r ∣ Nat.gcd p r := Nat.dvd_gcd h dvd_rfl
    change Nat.gcd p r = 1 at cop
    rw [cop] at hg
    exact hr.not_dvd_one hg
  constructor
  · rintro ⟨hRad,hSome,hNoDom⟩
    have hNoFull (u : G) (hu : u ∈ Q) (v : G) (hv : v ∈ Q) :
        addOrderOf (B u v) ≠ p*r := by
      intro hFull
      apply hNoDom
      refine ⟨u,hu,v,hv,nonzero _ (by rw [hFull]; exact hpr1),?_⟩
      intro x _ y _
      rw [hFull]
      exact ZModModule.char_nsmul_eq_zero (p*r) (B x y)
    obtain ⟨s,hs,t,ht,hst⟩ := hSome
    have hst1 : addOrderOf (B s t) ≠ 1 :=
      fun he => hst (AddMonoid.addOrderOf_eq_one_iff.mp he)
    have hHasP : ∃ u ∈ Q, ∃ v ∈ Q, addOrderOf (B u v) = p := by
      by_contra hMissing
      have only_r (u : G) (hu : u ∈ Q) (v : G) (hv : v ∈ Q) :
          addOrderOf (B u v) = 1 ∨ addOrderOf (B u v) = r := by
        rcases order_cases (B u v) with h | h | h | h
        · exact Or.inl h
        · exact False.elim (hMissing ⟨u,hu,v,hv,h⟩)
        · exact Or.inr h
        · exact False.elim (hNoFull u hu v hv h)
      have hsOrder := (only_r s hs t ht).resolve_left hst1
      refine hNoDom ⟨s,hs,t,ht,hst,?_⟩
      intro x hx y hy
      apply addOrderOf_dvd_iff_nsmul_eq_zero.mp
      rw [hsOrder]
      rcases only_r x hx y hy with h | h <;> simp [h]
    have hHasR : ∃ u ∈ Q, ∃ v ∈ Q, addOrderOf (B u v) = r := by
      by_contra hMissing
      have only_p (u : G) (hu : u ∈ Q) (v : G) (hv : v ∈ Q) :
          addOrderOf (B u v) = 1 ∨ addOrderOf (B u v) = p := by
        rcases order_cases (B u v) with h | h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact False.elim (hMissing ⟨u,hu,v,hv,h⟩)
        · exact False.elim (hNoFull u hu v hv h)
      have hsOrder := (only_p s hs t ht).resolve_left hst1
      refine hNoDom ⟨s,hs,t,ht,hst,?_⟩
      intro x hx y hy
      apply addOrderOf_dvd_iff_nsmul_eq_zero.mp
      rw [hsOrder]
      rcases only_p x hx y hy with h | h <;> simp [h]
    exact ⟨hRad,hHasP,hHasR,hNoFull⟩
  · rintro ⟨hRad,⟨xp,hxp,yp,hyp,hP⟩,⟨xr,hxr,yr,hyr,hR⟩,hNoFull⟩
    refine ⟨hRad,⟨xp,hxp,yp,hyp,nonzero _ (by rw [hP]; exact hp1)⟩,?_⟩
    rintro ⟨u,hu,v,hv,hNZ,hDom⟩
    rcases order_cases (B u v) with h | h | h | h
    · exact hNZ (AddMonoid.addOrderOf_eq_one_iff.mp h)
    · have he := addOrderOf_dvd_of_nsmul_eq_zero (hDom xr hxr yr hyr)
      rw [hR,h] at he
      exact r_not_p he
    · have he := addOrderOf_dvd_of_nsmul_eq_zero (hDom xp hxp yp hyp)
      rw [hP,h] at he
      exact p_not_r he
    · exact hNoFull u hu v hv h

open OMA.S_mo_482432

/-- The remaining squarefree two-prime problem is a cover of nondegenerate
instances containing each prime order but no full-product order. -/
theorem mo_482432_from_two_prime_cores {p r n : ℕ} (hp : p.Prime) (hr : r.Prime)
    (cop : p.Coprime r) (hpOdd : p % 2 = 1) (hrOdd : r % 2 = 1)
    (hCore : ∀ (G : Type) [AddCommGroup G] [Finite G],
      ∀ (B : Pairing G (ZMod (p*r))), (∀ x, B x x = 0) →
      ∀ (A : Set G), (∀ q ∈ A, -q ∈ A) →
      (∀ x ∈ B.ker, x = 0) →
      (∃ u ∈ A, ∃ v ∈ A, addOrderOf (B u v) = p) →
      (∃ u ∈ A, ∃ v ∈ A, addOrderOf (B u v) = r) →
      (∀ u ∈ A, ∀ v ∈ A, addOrderOf (B u v) ≠ p*r) →
      HasCover (directionStep B A) (active B A))
    (P Q : Finset (Vec (p*r) n)) (detects : ∀ x ∈ P, ∃ q ∈ Q, pairing x q ≠ 0) :
    P.card ≤ (values P Q).ncard := by
  have hm : 2 < p*r := by
    have hp3 : 2 < p := by have h := hp.two_le; omega
    have hp_le : p ≤ p*r := by
      simpa only [mul_one] using Nat.mul_le_mul_left p (Nat.one_le_iff_ne_zero.mpr hr.ne_zero)
    exact lt_of_lt_of_le hp3 hp_le
  have ho : (p*r) % 2 = 1 := by simp [Nat.mul_mod p r, hpOdd, hrOdd]
  refine mo_482432_from_mixed_pairing_cores hm ho ?_ P Q detects
  intro G _ _ B alt A sign hd
  obtain ⟨hRad,hP,hR,hNoBoth⟩ := (mixed_pairing_core_two_primes hp hr cop B A).mp hd
  exact hCore G B alt A sign hRad hP hR hNoBoth

end NonorthogonalSums

#print axioms NonorthogonalSums.crt_two_prime_addOrder
#print axioms NonorthogonalSums.mixed_pairing_core_two_primes
#print axioms NonorthogonalSums.mo_482432_from_two_prime_cores