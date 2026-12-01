import Mathlib

namespace EnotsWolleyExchange

/-- The prime divisors above the chosen threshold. -/
def largeFactors (Y n : ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun p => Y < p)

private theorem insert_large_factor {Y r : ℕ} {small rest : Finset ℕ}
    (smallBound : ∀ p ∈ small, p ≤ Y) (hLarge : Y < r) :
    ((small ∪ rest ∪ {r}).filter fun p => Y < p) = insert r (rest.filter fun p => Y < p) := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
  constructor
  · rintro ⟨(hp | hp), hY⟩
    · rcases hp with hp | hp
      · exact (not_lt_of_ge (smallBound p hp) hY).elim
      · exact Or.inr ⟨hp, hY⟩
    · exact Or.inl hp
  · rintro (rfl | ⟨hp, hY⟩)
    · exact ⟨Or.inr rfl, hLarge⟩
    · exact ⟨Or.inl (Or.inr hp), hY⟩

private theorem two_target_primes_bound {support : Finset ℕ} {c t s : ℕ}
    (cPos : 0 < c) (cSupport : c.primeFactors = support)
    (tPrime : t.Prime) (sPrime : s.Prime) (ht : t ∈ support) (hs : s ∈ support) (hne : t ≠ s) :
    2*t ≤ c := by
  have tc : t ∣ c := Nat.dvd_of_mem_primeFactors (cSupport ▸ ht)
  have sc : s ∣ c := Nat.dvd_of_mem_primeFactors (cSupport ▸ hs)
  have both := ((Nat.coprime_primes tPrime sPrime).mpr hne).mul_dvd_of_dvd_of_dvd tc sc
  calc
    2*t ≤ s*t := Nat.mul_le_mul_right t sPrime.two_le
    _ = t*s := Nat.mul_comm _ _
    _ ≤ c := Nat.le_of_dvd cPos both

/-- An exchange preserves the number of large prime divisors and leaves one target prime. -/
theorem exchange_preserves_large_count {support : Finset ℕ} {Y c d r t s ell : ℕ}
    (cPos : 0 < c) (dPos : 0 < d) (cSupport : c.primeFactors = support)
    (small : ∀ p ∈ support, p ≤ Y) (freePart : Disjoint support d.primeFactors)
    (rPrime : r.Prime) (tPrime : t.Prime) (sPrime : s.Prime) (ellPrime : ell.Prime)
    (ht : t ∈ support) (hs : s ∈ support) (hne : t ≠ s)
    (rLarge : Y < r) (rAbsent : ¬ r ∣ d) (ellAbsent : ¬ ell ∣ d)
    (low : 3*(c*r) < 4*(t*ell)) (high : t*ell < c*r) :
    r < ell ∧ 3*(c*d*r) < 4*(t*d*ell) ∧ t*d*ell < c*d*r ∧
      (t*d*ell).primeFactors ∩ support = {t} ∧
      (largeFactors Y (t*d*ell)).card = (largeFactors Y (c*d*r)).card := by
  have ct := two_target_primes_bound cPos cSupport tPrime sPrime ht hs hne
  have increased : r < ell := by
    by_contra! h
    have left := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right r ct)
    have right := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left t h)
    exact (not_le_of_gt low) (right.trans (by
      calc
        4*(t*r) ≤ 6*(t*r) := Nat.mul_le_mul_right _ (by decide)
        _ = 3*(2*t*r) := by ring
        _ ≤ 3*(c*r) := left))
  have ellLarge := rLarge.trans increased
  have fFactors : (c*d*r).primeFactors = support ∪ d.primeFactors ∪ {r} := by
    rw [Nat.primeFactors_mul (Nat.mul_ne_zero cPos.ne' dPos.ne') rPrime.ne_zero,
      Nat.primeFactors_mul cPos.ne' dPos.ne', cSupport, rPrime.primeFactors]
  have wFactors : (t*d*ell).primeFactors = {t} ∪ d.primeFactors ∪ {ell} := by
    rw [Nat.primeFactors_mul (Nat.mul_ne_zero tPrime.ne_zero dPos.ne') ellPrime.ne_zero,
      Nat.primeFactors_mul tPrime.ne_zero dPos.ne', tPrime.primeFactors, ellPrime.primeFactors]
  have lowW : 3*(c*d*r) < 4*(t*d*ell) := by
    calc
      3*(c*d*r) = (3*(c*r))*d := by ring
      _ < (4*(t*ell))*d := Nat.mul_lt_mul_of_pos_right low dPos
      _ = 4*(t*d*ell) := by ring
  have highW : t*d*ell < c*d*r := by
    calc
      t*d*ell = (t*ell)*d := by ring
      _ < (c*r)*d := Nat.mul_lt_mul_of_pos_right high dPos
      _ = c*d*r := by ring
  refine ⟨increased, lowW, highW, ?_, ?_⟩
  · rw [wFactors]
    ext a
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro ⟨((h | h) | h), hm⟩
      · exact h
      · exact (Finset.disjoint_left.mp freePart hm h).elim
      · subst a
        exact (not_lt_of_ge (small ell hm) ellLarge).elim
    · rintro rfl
      exact ⟨Or.inl (Or.inl rfl), ht⟩
  · have tSmall : ∀ a ∈ ({t} : Finset ℕ), a ≤ Y := by
      intro a ha
      rw [Finset.mem_singleton.mp ha]
      exact small t ht
    have rFresh : r ∉ d.primeFactors.filter (fun p => Y < p) :=
      fun hm => rAbsent (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hm).1)
    have ellFresh : ell ∉ d.primeFactors.filter (fun p => Y < p) :=
      fun hm => ellAbsent (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hm).1)
    unfold largeFactors
    rw [wFactors, fFactors, insert_large_factor tSmall ellLarge, insert_large_factor small rLarge,
      Finset.card_insert_of_notMem ellFresh, Finset.card_insert_of_notMem rFresh]

/-- A destination and the inserted, target-part, and removed data determine the source. -/
theorem incoming_exchange_unique {support : Finset ℕ} {w c r ell t₁ t₂ d₁ d₂ f₁ f₂ : ℕ}
    (tPos : 0 < t₁) (ellPos : 0 < ell)
    (target₁ : w.primeFactors ∩ support = {t₁}) (target₂ : w.primeFactors ∩ support = {t₂})
    (value₁ : w = t₁*d₁*ell) (value₂ : w = t₂*d₂*ell)
    (source₁ : f₁ = c*d₁*r) (source₂ : f₂ = c*d₂*r) :
    t₁ = t₂ ∧ d₁ = d₂ ∧ f₁ = f₂ := by
  have target : t₁ = t₂ := by
    have h : t₁ ∈ ({t₂} : Finset ℕ) := by rw [← target₂, target₁]; simp
    exact Finset.mem_singleton.mp h
  subst t₂
  have coeff : t₁*d₁ = t₁*d₂ := Nat.eq_of_mul_eq_mul_right ellPos (value₁.symm.trans value₂)
  have same : d₁ = d₂ := Nat.eq_of_mul_eq_mul_left tPos coeff
  exact ⟨rfl, same, by rw [source₁, source₂, same]⟩


open scoped BigOperators

/-- The entire part of a value supported on the target primes. -/
def targetPart (support : Finset ℕ) (n : ℕ) : ℕ :=
  ∏ p ∈ support, p^n.factorization p

private theorem primeFactors_of_selected_powers {n : ℕ} (hn : n ≠ 0)
    {support : Finset ℕ} (hsub : support ⊆ n.primeFactors) :
    (∏ p ∈ support, p^n.factorization p).primeFactors = support := by
  induction support using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hmem : p ∈ n.primeFactors := hsub (Finset.mem_insert_self p s)
    have hp := Nat.prime_of_mem_primeFactors hmem
    have ex := hp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hmem)
    have sub : s ⊆ n.primeFactors := fun r hr => hsub (Finset.mem_insert_of_mem hr)
    have spos : 0 < ∏ r ∈ s, r^n.factorization r :=
      Finset.prod_pos fun r hr => pow_pos (Nat.prime_of_mem_primeFactors (sub hr)).pos _
    rw [Finset.prod_insert hps, Nat.primeFactors_mul (pow_pos hp.pos _).ne' spos.ne',
      Nat.primeFactors_prime_pow ex.ne' hp, ih sub]
    ext r
    simp

/-- Split a full value into its target part and an outside part. -/
theorem target_part_factorization {n : ℕ} {support : Finset ℕ}
    (hn : 0 < n) (full : support ⊆ n.primeFactors) :
    0 < targetPart support n ∧ (targetPart support n).primeFactors = support ∧
      ∃ d : ℕ, 0 < d ∧ n = targetPart support n*d ∧ Disjoint support d.primeFactors := by
  let d := ∏ p ∈ n.primeFactors \ support, p^n.factorization p
  have tPos : 0 < targetPart support n :=
    Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (full hp)).pos _
  have dPos : 0 < d := Finset.prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).pos _
  have dFactors : d.primeFactors = n.primeFactors \ support :=
    primeFactors_of_selected_powers hn.ne' (fun _ hp => (Finset.mem_sdiff.mp hp).1)
  refine ⟨tPos, primeFactors_of_selected_powers hn.ne' full, d, dPos, ?_, ?_⟩
  · unfold targetPart d
    rw [mul_comm, Finset.prod_sdiff full]
    exact Nat.prod_primeFactors_pow_factorization hn.ne'
  · rw [dFactors]
    exact Finset.disjoint_left.mpr fun p hT hF => (Finset.mem_sdiff.mp hF).2 hT

/-- Removing an eligible large prime keeps the protected outside prime in the residual factor. -/
theorem remove_outside_prime {support : Finset ℕ} {n r h : ℕ}
    (hn : 0 < n) (full : support ⊆ n.primeFactors)
    (rPrime : r.Prime) (hPrime : h.Prime)
    (rOutside : r ∉ support) (hOutside : h ∉ support) (different : h ≠ r)
    (rDiv : r ∣ n) (hDiv : h ∣ n) (noSquare : ¬ r^2 ∣ n) :
    ∃ d : ℕ, 0 < d ∧ n = targetPart support n*d*r ∧
      Disjoint support d.primeFactors ∧ (¬ r ∣ d) ∧ h ∣ d := by
  obtain ⟨cPos, tc, e, ePos, eq, disj⟩ := target_part_factorization hn full
  let c := targetPart support n
  have notR : ¬ r ∣ c := fun hd =>
    rOutside (tc ▸ Nat.mem_primeFactors.mpr ⟨rPrime, hd, cPos.ne'⟩)
  have notH : ¬ h ∣ c := fun hd =>
    hOutside (tc ▸ Nat.mem_primeFactors.mpr ⟨hPrime, hd, cPos.ne'⟩)
  have rd : r ∣ e := (rPrime.dvd_mul.mp (eq ▸ rDiv)).resolve_left notR
  have hd : h ∣ e := (hPrime.dvd_mul.mp (eq ▸ hDiv)).resolve_left notH
  obtain ⟨d, decomp⟩ := rd
  have dPos : 0 < d := by
    by_contra! nonpos
    have hz : d = 0 := by omega
    exact ePos.ne' (by simp [decomp, hz])
  have eq' : n = c*d*r := by
    calc
      n = c*e := eq
      _ = c*d*r := by rw [decomp]; ring
  have hnotR : ¬ h ∣ r := fun h =>
    different ((rPrime.eq_one_or_self_of_dvd _ h).resolve_left hPrime.ne_one)
  have hd' : h ∣ d := (hPrime.dvd_mul.mp (decomp ▸ hd)).resolve_left hnotR
  refine ⟨d, dPos, eq', ?_, ?_, hd'⟩
  · apply Finset.disjoint_left.mpr
    intro p pT pd
    have dp := dvd_trans (Nat.dvd_of_mem_primeFactors pd) (decomp ▸ dvd_mul_left d r)
    exact Finset.disjoint_left.mp disj pT
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors pd, dp, ePos.ne'⟩)
  · intro rd'
    obtain ⟨k, hk⟩ := rd'
    exact noSquare ⟨c*k, by rw [eq', hk]; ring⟩


/-- Keeping at most one large prime fixed leaves at least three quarters of the choices. -/
theorem eligible_removed_count {n Y h : ℕ} (enough : 4 ≤ (largeFactors Y n).card) :
    3*(largeFactors Y n).card ≤ 4*((largeFactors Y n).erase h).card := by
  have lower := Finset.pred_card_le_card_erase (s := largeFactors Y n) (a := h)
  omega

/-- The possible removed primes lie in the interval recovered from the destination. -/
theorem incoming_removed_interval {c r t ell : ℕ} (hc : 0 < c)
    (low : 3*(c*r) < 4*(t*ell)) (high : t*ell < c*r) :
    ((t:ℝ)*(ell:ℝ))/(c:ℝ) < (r:ℝ) ∧
      (r:ℝ) < (4*(t:ℝ)*(ell:ℝ))/(3*(c:ℝ)) := by
  have cPos : 0 < (c:ℝ) := by exact_mod_cast hc
  have lo : 3*((c:ℝ)*(r:ℝ)) < 4*((t:ℝ)*(ell:ℝ)) := by exact_mod_cast low
  have hi : (t:ℝ)*(ell:ℝ) < (c:ℝ)*(r:ℝ) := by exact_mod_cast high
  constructor
  · apply (div_lt_iff₀ cPos).mpr
    simpa only [mul_comm (r:ℝ) (c:ℝ)] using hi
  · apply (lt_div_iff₀ (by positivity : 0 < 3*(c:ℝ))).mpr
    linarith [lo, show (r:ℝ)*(3*(c:ℝ)) = 3*((c:ℝ)*(r:ℝ)) by ring,
      show (4:ℝ)*(t:ℝ)*(ell:ℝ) = 4*((t:ℝ)*(ell:ℝ)) by ring]
end EnotsWolleyExchange

#print axioms EnotsWolleyExchange.exchange_preserves_large_count
#print axioms EnotsWolleyExchange.incoming_exchange_unique


#print axioms EnotsWolleyExchange.remove_outside_prime
#print axioms EnotsWolleyExchange.eligible_removed_count
#print axioms EnotsWolleyExchange.incoming_removed_interval
