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

/-- A finite Euler product bounds reciprocal powers of integers supported on its primes. -/
theorem sum_supported_reciprocal_powers_le (X : ℕ) {support values : Finset ℕ} {α : ℝ}
    (negative : α < 0)
    (prime : ∀ p ∈ support, p.Prime)
    (valid : ∀ c ∈ values, 0 < c ∧ c ≤ X ∧ c.primeFactors ⊆ support) :
    (∑ c ∈ values, (c:ℝ)^α) ≤
      ∏ p : ↥support, (1-((p:ℕ):ℝ)^α)⁻¹ := by
  classical
  let exponents (c : ℕ) (p : ↥support) := c.factorization p
  let q (p : ↥support) : ℝ := ((p:ℕ):ℝ)^α
  change (∑ c ∈ values, (c:ℝ)^α) ≤ ∏ p : ↥support, (1-q p)⁻¹
  have product (c : ℕ) (hc : c ∈ values) :
      (∏ p : ↥support, (p:ℕ)^exponents c p) = c := by
    change (∏ p : ↥support, (p:ℕ)^c.factorization p) = c
    rw [← Finset.prod_subtype support (fun _ => Iff.rfl) (fun p => p^c.factorization p)]
    have same :
        (∏ p ∈ c.primeFactors, p^c.factorization p) =
          ∏ p ∈ support, p^c.factorization p := by
      apply Finset.prod_subset (valid c hc).2.2
      intro p _ outside
      have zero : c.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (by simpa only [Nat.support_factorization] using outside)
      simp [zero]
    exact same.symm.trans (Nat.prod_primeFactors_pow_factorization (valid c hc).1.ne').symm
  have unique : Set.InjOn exponents (↑values : Set ℕ) := by
    intro c hc d hd eq
    rw [← product c hc, ← product d hd, eq]
  have contained : values.image exponents ⊆
      Fintype.piFinset (fun _ : ↥support => Finset.range (X+1)) := by
    intro a ha
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ha
    apply Fintype.mem_piFinset.mpr
    intro p
    apply Finset.mem_range.mpr
    exact (Nat.factorization_lt p (valid c hc).1.ne').trans_le
      (Nat.le_succ_of_le (valid c hc).2.1)
  have factors (c : ℕ) (hc : c ∈ values) :
      (∏ p : ↥support, (q p)^exponents c p) = (c:ℝ)^α := by
    have term (p : ↥support) :
        (q p)^exponents c p = (((p:ℕ)^exponents c p:ℕ):ℝ)^α := by
      rw [Nat.cast_pow]
      have nonneg : 0 ≤ ((p:ℕ):ℝ) := by positivity
      change (((p:ℕ):ℝ)^α)^exponents c p = _
      calc
        _ = ((p:ℕ):ℝ)^(α*(exponents c p:ℝ)) := by
          rw [Real.rpow_mul nonneg, Real.rpow_natCast]
        _ = ((p:ℕ):ℝ)^((exponents c p:ℝ)*α) := by rw [mul_comm]
        _ = _ := by rw [Real.rpow_mul nonneg, Real.rpow_natCast]
    simp_rw [term]
    rw [Real.finsetProd_rpow _ _ (fun p _ => by positivity), ← Nat.cast_prod, product c hc]
  calc
    _ = ∑ a ∈ values.image exponents, ∏ p : ↥support, (q p)^a p := by
      rw [Finset.sum_image unique]
      exact Finset.sum_congr rfl fun c hc => (factors c hc).symm
    _ ≤ ∑ a ∈ Fintype.piFinset (fun _ : ↥support => Finset.range (X+1)),
        ∏ p : ↥support, (q p)^a p :=
      Finset.sum_le_sum_of_subset_of_nonneg contained (fun _ _ _ => by positivity)
    _ = ∏ p : ↥support, ∑ i ∈ Finset.range (X+1), (q p)^i := by
      rw [← Finset.prod_univ_sum]
    _ ≤ _ := by
      refine Finset.prod_le_prod (fun _ _ => by positivity) ?_
      intro p _
      have greater : 1 < ((p:ℕ):ℝ) := by exact_mod_cast (prime p p.property).one_lt
      have qLt : q p < 1 := Real.rpow_lt_one_of_one_lt_of_neg greater negative
      rw [← one_div]
      apply (le_div_iff₀ (sub_pos.mpr qLt)).mpr
      rw [geom_sum_mul_neg]
      have nonneg : 0 ≤ (q p)^(X+1) := by positivity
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

private theorem prime_density_factor_pos {p : ℕ} (hp : p.Prime) : 0 < (1:ℝ)-1/(p:ℝ) := by
  have pOne : (1:ℝ) < (p:ℝ) := by exact_mod_cast hp.one_lt
  exact sub_pos.mpr ((div_lt_iff₀ (by linarith : 0 < (p:ℝ))).mpr (by linarith))

private theorem neg_log_prime_density_le {n : ℕ} (hn : 1 ≤ n) :
    -Real.log (∏ p ∈ Nat.primesLE n, ((1:ℝ)-1/(p:ℝ))) ≤
      (∑ p ∈ Nat.primesLE n, (1:ℝ)/(p:ℝ))+2 := by
  have prime (p : ℕ) (hp : p ∈ Nat.primesLE n) : p.Prime := Nat.prime_of_mem_primesLE hp
  rw [Real.log_prod (fun p hp => (prime_density_factor_pos (prime p hp)).ne'), ← Finset.sum_neg_distrib]
  calc
    _ ≤ ∑ p ∈ Nat.primesLE n, ((1:ℝ)/(p:ℝ)+2/(p:ℝ)^2) :=
      Finset.sum_le_sum fun p hp => neg_log_density_factor_le (prime p hp)
    _ = (∑ p ∈ Nat.primesLE n, (1:ℝ)/(p:ℝ)) +
        2*(∑ p ∈ Nat.primesLE n, (1:ℝ)/(p:ℝ)^2) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro p _
      ring
    _ ≤ _ := by
      have squares := sum_prime_reciprocal_sq_le hn
      have invNonneg : 0 ≤ (1:ℝ)/(n:ℝ) := by positivity
      linarith

/-- The small-prime Euler product is bounded below by a positive multiple of the inverse log. -/
theorem small_prime_density_lower :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      C/Real.log (n:ℝ) ≤ ∏ p ∈ Nat.primesLE n, ((1:ℝ)-1/(p:ℝ)) := by
  let B := 1 - Real.log (Real.log 2) + Real.log 4 / Real.log 2
  refine ⟨Real.exp (-(B+2)), Real.exp_pos _, ?_⟩
  intro n hn
  let product := ∏ p ∈ Nat.primesLE n, ((1:ℝ)-1/(p:ℝ))
  have productPos : 0 < product := Finset.prod_pos fun _ hp =>
    prime_density_factor_pos (Nat.prime_of_mem_primesLE hp)
  have estimate : -Real.log product ≤ Real.log (Real.log (n:ℝ)) + B+2 :=
    (neg_log_prime_density_le (by omega)).trans
      (add_le_add (sum_prime_reciprocal_le hn) le_rfl)
  have finalLog : -(B+2)-Real.log (Real.log (n:ℝ)) ≤ Real.log product := by linarith
  have logPos : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have final := Real.exp_le_exp.mpr finalLog
  rwa [Real.exp_sub, Real.exp_log logPos, Real.exp_log productPos] at final

/-- The harmonic sum supplies the lower bound for the reciprocal sum over primes. -/
theorem sum_prime_reciprocal_ge {n : ℕ} (hn : 2 ≤ n) :
    Real.log (Real.log (n:ℝ))-2 ≤ ∑ p ∈ Nat.primesLE n, (1:ℝ)/(p:ℝ) := by
  let support := Nat.primesLE n
  let product := ∏ p ∈ support, ((1:ℝ)-1/(p:ℝ))
  have valid (c : ℕ) (hc : c ∈ Finset.Icc 1 n) :
      0 < c ∧ c ≤ n ∧ c.primeFactors ⊆ support := by
    obtain ⟨pos, le⟩ := Finset.mem_Icc.mp hc
    refine ⟨pos, le, ?_⟩
    intro p hp
    exact Nat.mem_primesLE.mpr
      ⟨(Nat.le_of_dvd pos (Nat.dvd_of_mem_primeFactors hp)).trans le, Nat.prime_of_mem_primeFactors hp⟩
  have euler : (∑ c ∈ Finset.Icc 1 n, (1:ℝ)/(c:ℝ)) ≤ product⁻¹ := by
    have bound := sum_supported_reciprocal_powers_le n (α := -1) (by norm_num)
      (fun _ => Nat.prime_of_mem_primesLE) valid
    have expInv (x : ℕ) : (x:ℝ)^(-1:ℝ) = 1/(x:ℝ) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_one, one_div]
    simp_rw [expInv] at bound
    rw [Finset.prod_inv_distrib] at bound
    have productEq : product = (∏ p : ↥support, ((1:ℝ)-1/((p:ℕ):ℝ))) :=
      Finset.prod_subtype support (fun _ => Iff.rfl) (fun p => (1:ℝ)-1/(p:ℝ))
    rw [productEq]
    exact bound
  have nOne : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have lower : Real.log (n:ℝ) ≤ ∑ c ∈ Finset.Icc 1 n, (1:ℝ)/(c:ℝ) := by
    calc
      _ ≤ Real.log ((n+1:ℕ):ℝ) := Real.log_le_log (by linarith) (by exact_mod_cast Nat.le_succ n)
      _ ≤ (harmonic n:ℝ) := log_add_one_le_harmonic n
      _ = _ := by simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
  have lg : Real.log (Real.log (n:ℝ)) ≤ Real.log product⁻¹ :=
    Real.log_le_log (Real.log_pos nOne) (lower.trans euler)
  rw [Real.log_inv] at lg
  have estimate : -Real.log product ≤ (∑ p ∈ Nat.primesLE n, (1:ℝ)/(p:ℝ))+2 :=
    neg_log_prime_density_le (by omega)
  linarith

/-- The reciprocal sum over a prime interval differs from its log-log difference by a uniform constant. -/
theorem prime_interval_reciprocal_error_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ y z : ℕ, 2 ≤ y → y ≤ z →
      |(∑ p ∈ (Finset.Ioc y z).filter Nat.Prime, (1:ℝ)/(p:ℝ)) -
        (Real.log (Real.log (z:ℝ))-Real.log (Real.log (y:ℝ)))| ≤ C := by
  let B := 1 - Real.log (Real.log 2) + Real.log 4 / Real.log 2
  refine ⟨|B|+2, by positivity, ?_⟩
  intro y z yTwo yz
  have zTwo : 2 ≤ z := yTwo.trans yz
  have included : Nat.primesLE y ⊆ Nat.primesLE z := by
    intro p hp
    obtain ⟨le, prime⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨le.trans yz, prime⟩
  have interval : (Finset.Ioc y z).filter Nat.Prime = Nat.primesLE z \ Nat.primesLE y := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_sdiff, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨hy, hz⟩, pp⟩
      exact ⟨⟨hz, pp⟩, fun h => (not_le_of_gt hy) h.1⟩
    · rintro ⟨⟨hz, pp⟩, h⟩
      exact ⟨⟨lt_of_not_ge (fun hy => h ⟨hy, pp⟩), hz⟩, pp⟩
  have split :
      (∑ p ∈ Nat.primesLE z, (1:ℝ)/(p:ℝ)) =
        (∑ p ∈ (Finset.Ioc y z).filter Nat.Prime, (1:ℝ)/(p:ℝ)) +
          ∑ p ∈ Nat.primesLE y, (1:ℝ)/(p:ℝ) := by
    rw [interval, Finset.sum_sdiff included]
  have yLower := sum_prime_reciprocal_ge yTwo
  have zLower := sum_prime_reciprocal_ge zTwo
  have yUpper : (∑ p ∈ Nat.primesLE y, (1:ℝ)/(p:ℝ)) ≤ Real.log (Real.log (y:ℝ))+B :=
    sum_prime_reciprocal_le yTwo
  have zUpper : (∑ p ∈ Nat.primesLE z, (1:ℝ)/(p:ℝ)) ≤ Real.log (Real.log (z:ℝ))+B :=
    sum_prime_reciprocal_le zTwo
  exact abs_le.mpr ⟨by linarith [le_abs_self B], by linarith [le_abs_self B]⟩

end EnotsWolleyCofactors

#print axioms EnotsWolleyCofactors.sum_prime_log_div_le


#print axioms EnotsWolleyCofactors.sum_prime_reciprocal_le

#print axioms EnotsWolleyCofactors.small_prime_density_lower
#print axioms EnotsWolleyCofactors.sum_prime_reciprocal_ge
#print axioms EnotsWolleyCofactors.prime_interval_reciprocal_error_bound
#print axioms EnotsWolleyCofactors.sum_supported_reciprocal_powers_le
