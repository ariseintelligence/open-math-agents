import Mathlib

namespace EnotsWolleyCofactors

open scoped BigOperators

private theorem div_le_floor_add_one (n p : ℕ) (hp : 0 < p) :
    (n:ℝ)/(p:ℝ) ≤ ((n/p : ℕ):ℝ)+1 := by
  have pPos : 0 < (p:ℝ) := by exact_mod_cast hp
  apply (div_le_iff₀ pPos).mpr
  have eq : ((n/p : ℕ):ℝ)*(p:ℝ) + ((n%p : ℕ):ℝ) = (n:ℝ) := by
    exact_mod_cast (by simpa only [Nat.mul_comm] using Nat.div_add_mod n p)
  have rem : ((n%p : ℕ):ℝ) ≤ (p:ℝ) := by exact_mod_cast (Nat.mod_lt n hp).le
  nlinarith

private theorem floor_weighted_log_sum_le (n : ℕ) :
    (∑ p ∈ Nat.primesLE n, ((n/p : ℕ):ℝ)*Real.log (p:ℝ)) ≤ (n:ℝ)*Real.log (n:ℝ) := by
  classical
  calc
    (∑ p ∈ Nat.primesLE n, ((n/p : ℕ):ℝ)*Real.log (p:ℝ)) =
        ∑ p ∈ Nat.primesLE n, ∑ k ∈ Finset.range n,
          if p ∣ k+1 then Real.log (p:ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.card_multiples]
    _ = ∑ k ∈ Finset.range n, ∑ p ∈ Nat.primesLE n,
        if p ∣ k+1 then Real.log (p:ℝ) else 0 := Finset.sum_comm
    _ ≤ ∑ k ∈ Finset.range n, Real.log ((k+1:ℕ):ℝ) := by
      apply Finset.sum_le_sum
      intro k _
      let primes := (Nat.primesLE n).filter (fun p => p ∣ k+1)
      have subset : primes ⊆ (k+1).primeFactors := by
        intro p hp
        obtain ⟨hp, div⟩ := Finset.mem_filter.mp hp
        exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE hp, div, by omega⟩
      have divides : (primes.prod id : ℕ) ∣ k+1 :=
        (Finset.prod_dvd_prod_of_subset primes (k+1).primeFactors id subset).trans
          (Nat.prod_primeFactors_dvd (k+1))
      have prodPos : 0 < primes.prod id :=
        Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (subset hp)).pos
      have le : ((primes.prod id : ℕ):ℝ) ≤ ((k+1:ℕ):ℝ) := by
        exact_mod_cast (Nat.le_of_dvd (by omega) divides)
      have formula : (∑ p ∈ primes, Real.log (p:ℝ)) = Real.log ((primes.prod id : ℕ):ℝ) := by
        have ne (p : ℕ) (hp : p ∈ primes) : (p:ℝ) ≠ 0 := by
          exact_mod_cast (Nat.prime_of_mem_primeFactors (subset hp)).ne_zero
        simpa only [Nat.cast_prod, id_eq] using (Real.log_prod ne).symm
      rw [← Finset.sum_filter]
      change (∑ p ∈ primes, Real.log (p:ℝ)) ≤ _
      rw [formula]
      exact Real.log_le_log (by exact_mod_cast prodPos) le
    _ ≤ ∑ _ ∈ Finset.range n, Real.log (n:ℝ) := by
      apply Finset.sum_le_sum
      intro k hk
      apply Real.log_le_log (by positivity)
      exact_mod_cast (Nat.succ_le_of_lt (Finset.mem_range.mp hk))
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

/-- The log-weighted reciprocal prime sum is at most log n plus the Chebyshev constant. -/
theorem sum_prime_log_div_le {n : ℕ} (hn : 0 < n) :
    (∑ p ∈ Nat.primesLE n, Real.log (p:ℝ)/(p:ℝ)) ≤ Real.log (n:ℝ)+Real.log 4 := by
  have nPos : 0 < (n:ℝ) := by exact_mod_cast hn
  have weighted : (n:ℝ)*(∑ p ∈ Nat.primesLE n, Real.log (p:ℝ)/(p:ℝ)) ≤
      (n:ℝ)*(Real.log (n:ℝ)+Real.log 4) := by
    calc
      _ = ∑ p ∈ Nat.primesLE n, ((n:ℝ)/(p:ℝ))*Real.log (p:ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        ring
      _ ≤ ∑ p ∈ Nat.primesLE n, (((n/p : ℕ):ℝ)+1)*Real.log (p:ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        have prime := Nat.prime_of_mem_primesLE hp
        have hp1 : (1:ℝ) ≤ (p:ℝ) := by exact_mod_cast prime.one_lt.le
        exact mul_le_mul_of_nonneg_right (div_le_floor_add_one n p prime.pos) (Real.log_nonneg hp1)
      _ = (∑ p ∈ Nat.primesLE n, ((n/p : ℕ):ℝ)*Real.log (p:ℝ)) + Chebyshev.theta (n:ℝ) := by
        rw [Chebyshev.theta_eq_sum_primesLE_log, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro p _
        ring
      _ ≤ (n:ℝ)*Real.log (n:ℝ)+Real.log 4*(n:ℝ) :=
        add_le_add (floor_weighted_log_sum_le n) (Chebyshev.theta_le_log4_mul_x nPos.le)
      _ = _ := by ring
  by_contra! wrong
  exact (not_lt_of_ge weighted) (mul_lt_mul_of_pos_left wrong nPos)

private noncomputable def weightedPrimeSum (n : ℕ) : ℝ :=
  ∑ p ∈ Nat.primesLE n, Real.log (p:ℝ)/(p:ℝ)

private noncomputable def primeReciprocalSum (n : ℕ) : ℝ :=
  ∑ p ∈ Nat.primesLE n, (1:ℝ)/(p:ℝ)

private noncomputable def summationByPartsDifference (n : ℕ) : ℝ :=
  primeReciprocalSum n - weightedPrimeSum n / Real.log (n:ℝ)

private theorem sum_primesLE_next (f : ℕ → ℝ) (n : ℕ) :
    (∑ p ∈ Nat.primesLE (n+1), f p) =
      (∑ p ∈ Nat.primesLE n, f p) + if (n+1).Prime then f (n+1) else 0 := by
  have outside : n+1 ∉ Nat.primesLE n := fun h => by have := Nat.le_of_mem_primesLE h; omega
  by_cases hp : (n+1).Prime
  · rw [Nat.primesLE_succ, if_pos hp, if_pos hp, Finset.sum_insert outside, add_comm]
  · rw [Nat.primesLE_succ, if_neg hp, if_neg hp, add_zero]

private theorem summation_step {n : ℕ} (hn : 2 ≤ n) :
    summationByPartsDifference (n+1) ≤ summationByPartsDifference n +
      (Real.log (Real.log ((n+1:ℕ):ℝ)) - Real.log (Real.log (n:ℝ))) +
      Real.log 4 * (1/Real.log (n:ℝ) - 1/Real.log ((n+1:ℕ):ℝ)) := by
  let a := Real.log (n:ℝ)
  let b := Real.log ((n+1:ℕ):ℝ)
  have nPos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have succPos : 0 < ((n+1:ℕ):ℝ) := by positivity
  have aPos : 0 < a := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have bPos : 0 < b := Real.log_pos (by exact_mod_cast (show 1 < n+1 by omega))
  have ab : a ≤ b := Real.log_le_log nPos (by exact_mod_cast Nat.le_succ n)
  have diff : summationByPartsDifference (n+1) =
      summationByPartsDifference n + weightedPrimeSum n*(1/a-1/b) := by
    unfold summationByPartsDifference weightedPrimeSum primeReciprocalSum
    simp only [sum_primesLE_next]
    have aNe : Real.log (n:ℝ) ≠ 0 := aPos.ne'
    have bNe : Real.log ((n+1:ℕ):ℝ) ≠ 0 := bPos.ne'
    by_cases hp : (n+1).Prime
    · simp only [if_pos hp]
      dsimp [a,b]
      field_simp [aNe, bNe, succPos.ne']
      ring
    · simp only [if_neg hp, add_zero]
      dsimp [a,b]
      ring
  have coef : 0 ≤ 1/a-1/b :=
    sub_nonneg.mpr (div_le_div_of_nonneg_left (by norm_num) aPos ab)
  have formalBound : weightedPrimeSum n ≤ a+Real.log 4 :=
    sum_prime_log_div_le (show 0 < n by omega)
  have compared := mul_le_mul_of_nonneg_right formalBound coef
  have logarithm : 1-a/b ≤ Real.log b-Real.log a := by
    have h := Real.log_le_sub_one_of_pos (div_pos aPos bPos)
    rw [Real.log_div aPos.ne' bPos.ne'] at h
    linarith
  have linearized : a*(1/a-1/b) = 1-a/b := by field_simp [aPos.ne', bPos.ne']
  have bound : weightedPrimeSum n*(1/a-1/b) ≤
      (Real.log b-Real.log a)+Real.log 4*(1/a-1/b) := by
    calc
      _ ≤ (a+Real.log 4)*(1/a-1/b) := compared
      _ = (1-a/b)+Real.log 4*(1/a-1/b) := by rw [add_mul, linearized]
      _ ≤ _ := add_le_add logarithm le_rfl
  change summationByPartsDifference (n+1) ≤ summationByPartsDifference n +
    (Real.log b-Real.log a)+Real.log 4*(1/a-1/b)
  rw [diff]
  linarith

private theorem summation_by_parts_bound {n : ℕ} (hn : 2 ≤ n) :
    summationByPartsDifference n ≤ Real.log (Real.log (n:ℝ)) - Real.log (Real.log 2) +
      Real.log 4 * (1/Real.log 2 - 1/Real.log (n:ℝ)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have two : Nat.primesLE 2 = {2} := by decide
    unfold summationByPartsDifference primeReciprocalSum weightedPrimeSum
    rw [two]
    simp only [Finset.sum_singleton, Nat.cast_ofNat, sub_self, mul_zero, add_zero]
    have logPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    field_simp [logPos.ne']
    ring_nf
    norm_num
  | succ n hn ih =>
    have step := summation_step hn
    linarith [ih, step]

/-- An elementary Mertens upper bound for the reciprocal prime sum. -/
theorem sum_prime_reciprocal_le {n : ℕ} (hn : 2 ≤ n) :
    (∑ p ∈ Nat.primesLE n, (1:ℝ)/(p:ℝ)) ≤
      Real.log (Real.log (n:ℝ)) + (1 - Real.log (Real.log 2) + Real.log 4 / Real.log 2) := by
  have logPos : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have weighted : weightedPrimeSum n ≤ Real.log (n:ℝ)+Real.log 4 :=
    sum_prime_log_div_le (show 0 < n by omega)
  have normalized := div_le_div_of_nonneg_right weighted logPos.le
  rw [add_div, div_self logPos.ne'] at normalized
  have step := summation_by_parts_bound hn
  unfold summationByPartsDifference primeReciprocalSum at step
  have h2 : Real.log 4 * (1/Real.log 2 - 1/Real.log (n:ℝ)) =
      Real.log 4/Real.log 2 - Real.log 4/Real.log (n:ℝ) := by ring
  rw [h2] at step
  linarith


private theorem sum_prime_reciprocal_sq_le {n : ℕ} (hn : 1 ≤ n) :
    (∑ p ∈ Nat.primesLE n, (1:ℝ)/(p:ℝ)^2) ≤ 1-1/(n:ℝ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h : Nat.primesLE 1 = ∅ := by decide
    rw [h]
    norm_num
  | succ n hn ih =>
    have nPos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have sPos : 0 < ((n+1:ℕ):ℝ) := by positivity
    have le : (n:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast Nat.le_succ n
    have delta : (1:ℝ)/(((n+1:ℕ):ℝ)^2) ≤ 1/(n:ℝ)-1/((n+1:ℕ):ℝ) := by
      calc
        _ ≤ 1/((n:ℝ)*((n+1:ℕ):ℝ)) :=
          div_le_div_of_nonneg_left (by norm_num) (mul_pos nPos sPos)
            (by rw [pow_two]; exact mul_le_mul_of_nonneg_right le sPos.le)
        _ = _ := by field_simp [nPos.ne', sPos.ne']; push_cast; ring
    have addBound :
        (if (n+1).Prime then (1:ℝ)/(((n+1:ℕ):ℝ)^2) else 0) ≤
          (1:ℝ)/(((n+1:ℕ):ℝ)^2) := by
      by_cases hp : (n+1).Prime
      · simp [hp]
      · rw [if_neg hp]
        positivity
    rw [sum_primesLE_next]
    linarith

private theorem neg_log_density_factor_le {p : ℕ} (hp : p.Prime) :
    - Real.log (1-(1:ℝ)/(p:ℝ)) ≤ 1/(p:ℝ)+2/(p:ℝ)^2 := by
  let x := (1:ℝ)/(p:ℝ)
  have pTwo : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  have xLe : x ≤ (1:ℝ)/2 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) pTwo
  have xPos : 0 < 1-x := by linarith
  have invBound : (1-x)⁻¹ ≤ 2 := by
    rw [← one_div]
    exact (div_le_iff₀ xPos).mpr (by linarith)
  have estimate := Real.log_le_sub_one_of_pos (inv_pos.mpr xPos)
  rw [Real.log_inv] at estimate
  have equal : (1-x)⁻¹-1 = x+x^2*(1-x)⁻¹ := by
    field_simp [xPos.ne']
    ring
  have rem : x^2*(1-x)⁻¹ ≤ x^2*2 := mul_le_mul_of_nonneg_left invBound (sq_nonneg _)
  rw [equal] at estimate
  have b : -Real.log (1-x) ≤ x+2*x^2 := by linarith
  simpa only [x, div_pow, one_pow, mul_one_div] using b

/-- The small-prime Euler product is bounded below by a positive multiple of the inverse log. -/
theorem small_prime_density_lower :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      C/Real.log (n:ℝ) ≤ ∏ p ∈ Nat.primesLE n, ((1:ℝ)-1/(p:ℝ)) := by
  let B := 1 - Real.log (Real.log 2) + Real.log 4 / Real.log 2
  refine ⟨Real.exp (-(B+2)), Real.exp_pos _, ?_⟩
  intro n hn
  have hPrime (p : ℕ) (hp : p ∈ Nat.primesLE n) : p.Prime := Nat.prime_of_mem_primesLE hp
  have factorPos (p : ℕ) (hp : p ∈ Nat.primesLE n) : 0 < (1:ℝ)-1/(p:ℝ) := by
    have pOne : (1:ℝ) < (p:ℝ) := by exact_mod_cast (hPrime p hp).one_lt
    exact sub_pos.mpr ((div_lt_iff₀ (by linarith : 0 < (p:ℝ))).mpr (by linarith))
  let product := ∏ p ∈ Nat.primesLE n, ((1:ℝ)-1/(p:ℝ))
  have productPos : 0 < product := Finset.prod_pos factorPos
  have estimate : -Real.log product ≤ Real.log (Real.log (n:ℝ)) + B+2 := by
    rw [show Real.log product = ∑ p ∈ Nat.primesLE n, Real.log (1-(1:ℝ)/(p:ℝ)) from
      Real.log_prod (fun p hp => (factorPos p hp).ne'), ← Finset.sum_neg_distrib]
    calc
      _ ≤ ∑ p ∈ Nat.primesLE n, ((1:ℝ)/(p:ℝ)+2/(p:ℝ)^2) :=
        Finset.sum_le_sum fun p hp => neg_log_density_factor_le (hPrime p hp)
      _ = (∑ p ∈ Nat.primesLE n, (1:ℝ)/(p:ℝ)) +
          2*(∑ p ∈ Nat.primesLE n, (1:ℝ)/(p:ℝ)^2) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro p _
        ring
      _ ≤ _ := by
        have a : (∑ p ∈ Nat.primesLE n, (1:ℝ)/(p:ℝ)) ≤ Real.log (Real.log (n:ℝ)) + B :=
          sum_prime_reciprocal_le hn
        have b := sum_prime_reciprocal_sq_le (show 1 ≤ n by omega)
        have invNonneg : 0 ≤ (1:ℝ)/(n:ℝ) := by positivity
        linarith
  have finalLog : -(B+2)-Real.log (Real.log (n:ℝ)) ≤ Real.log product := by linarith
  have logPos : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have final := Real.exp_le_exp.mpr finalLog
  rwa [Real.exp_sub, Real.exp_log logPos, Real.exp_log productPos] at final

end EnotsWolleyCofactors

#print axioms EnotsWolleyCofactors.sum_prime_log_div_le


#print axioms EnotsWolleyCofactors.sum_prime_reciprocal_le

#print axioms EnotsWolleyCofactors.small_prime_density_lower
