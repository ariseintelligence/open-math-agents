import Mathlib

namespace EnotsWolleyExchange

open scoped BigOperators

private theorem log_four_thirds_lt : Real.log (4/3) < (5/16 : ℝ) := by
  have a := Real.log_le_sub_one_of_pos (x := (8/7 : ℝ)) (by norm_num)
  have b := Real.log_le_sub_one_of_pos (x := (7/6 : ℝ)) (by norm_num)
  rw [show (4/3 : ℝ) = (8/7)*(7/6) by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  linarith

private theorem outgoing_bound {p q : ℝ} (hp : 2 ≤ p) (hq : 3 ≤ q) :
    (5/16 : ℝ) ≤ (3/16)*(1/p+1/q)*((p-1)*(q-1)) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have pinv : 1/p ≤ (1/2 : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp
  have qinv : 1/q ≤ (1/3 : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq
  have lp : (1 : ℝ) ≤ (1-1/p)*(q-1) := by
    calc
      (1 : ℝ) = (1/2)*2 := by norm_num
      _ ≤ _ := mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  have lq : (2/3 : ℝ) ≤ (1-1/q)*(p-1) := by
    calc
      (2/3 : ℝ) = (2/3)*1 := by norm_num
      _ ≤ _ := mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  have eq : (3/16)*(1/p+1/q)*((p-1)*(q-1)) =
      (3/16)*((1-1/p)*(q-1) + (1-1/q)*(p-1)) := by
    field_simp
  rw [eq]
  linarith

private theorem prime_weight_le_pair {support : Finset ℕ}
    (primes : ∀ r ∈ support, r.Prime) {p q : ℕ} (hp : p ∈ support) (hq : q ∈ support)
    (hpq : p ≠ q) :
    (∏ r ∈ support, (1:ℝ)/((r:ℝ)-1)) ≤ 1/(((p:ℝ)-1)*((q:ℝ)-1)) := by
  have den {r : ℕ} (hr : r ∈ support) : (1:ℝ) ≤ (r:ℝ)-1 := by
    have e : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast (primes r hr).two_le
    linarith
  have subset : ({p,q} : Finset ℕ) ⊆ support := by
    intro r hr
    rcases (show r = p ∨ r = q by simpa using hr) with rfl | rfl
    · exact hp
    · exact hq
  calc
    (∏ r ∈ support, (1:ℝ)/((r:ℝ)-1)) ≤ (∏ r ∈ ({p,q} : Finset ℕ), (1:ℝ)/((r:ℝ)-1)) :=
      Finset.prod_le_prod_of_subset_of_le_one subset
        (fun r hr => div_nonneg (by norm_num) (by have := den hr; linarith))
        (fun r hr _ => (div_le_one (by have := den hr; linarith)).mpr (den hr))
    _ = _ := by simp [hpq]

/-- The explicit outward weight bound exceeds the inward bound in Nichols, Lemma 8.4. -/
theorem outgoing_constant_gt_incoming {support : Finset ℕ}
    (primes : ∀ r ∈ support, r.Prime) {p q : ℕ}
    (hp : p ∈ support) (hq : q ∈ support) (horder : p < q) :
    (∏ r ∈ support, (1:ℝ)/((r:ℝ)-1))*Real.log (4/3) <
      (3/16)*((1:ℝ)/(p:ℝ) + (1:ℝ)/(q:ℝ)) := by
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast (primes p hp).two_le
  have hq3 : (3:ℝ) ≤ (q:ℝ) := by
    have hn : 3 ≤ q := by have := (primes p hp).two_le; omega
    exact_mod_cast hn
  let d := ((p:ℝ)-1)*((q:ℝ)-1)
  have hd : 0 < d := mul_pos (by linarith) (by linarith)
  calc
    _ ≤ (1/d)*Real.log (4/3) :=
      mul_le_mul_of_nonneg_right (prime_weight_le_pair primes hp hq horder.ne)
        (Real.log_nonneg (by norm_num))
    _ < (1/d)*(5/16) := mul_lt_mul_of_pos_left log_four_thirds_lt (div_pos (by norm_num) hd)
    _ = (5/16)/d := by ring
    _ ≤ _ := (div_le_iff₀ hd).mpr (outgoing_bound hp2 hq3)


/-- The outgoing and incoming weight estimates contradict an unbounded full-term count. -/
theorem weighted_count_gap_impossible {outConstant inConstant : ℝ}
    (inNonneg : 0 ≤ inConstant) (gap : inConstant < outConstant)
    (offset : ℝ)
    (witnesses : ∀ weightError sourceError : ℝ, 0 < weightError → 0 < sourceError →
      ∀ cutoff : ℝ, ∃ full good proper total : ℝ,
        cutoff < full ∧ (1-sourceError)*full ≤ good ∧
        (outConstant-weightError)*good ≤ total ∧
        total ≤ (inConstant+weightError)*proper ∧ proper ≤ full+offset) :
    False := by
  let δ := (outConstant-inConstant)/4
  have δpos : 0 < δ := by dsimp [δ]; linarith
  let a := outConstant-δ
  let b := inConstant+δ
  have apos : 0 < a := by dsimp [a, δ]; linarith
  have bpos : 0 < b := by dsimp [b]; linarith
  obtain ⟨full, good, proper, total, large, goodLower, outLower, inUpper, properUpper⟩ :=
    witnesses δ (δ/a) δpos (div_pos δpos apos) (b*offset/δ)
  have ha : a*(1-δ/a) = outConstant-2*δ := by
    have eq : a*(δ/a) = δ := by field_simp
    rw [mul_sub, mul_one, eq]
    dsimp [a]
    ring
  have lower : (outConstant-2*δ)*full ≤ total := by
    rw [← ha, mul_assoc]
    exact (mul_le_mul_of_nonneg_left goodLower apos.le).trans outLower
  have upper : total ≤ b*(full+offset) :=
    inUpper.trans (mul_le_mul_of_nonneg_left properUpper bpos.le)
  have balance : δ*full ≤ b*offset := by
    have diff : outConstant-2*δ = b+δ := by dsimp [δ,b]; ring
    rw [diff] at lower
    nlinarith [lower.trans upper]
  have exceeds : b*offset < full*δ := (div_lt_iff₀ δpos).mp large
  exact (not_lt_of_ge balance) (by simpa [mul_comm] using exceeds)


private theorem powers_above {p u : ℕ} (hp : p.Prime) (hu : 0 < u) (X : ℕ) :
    ∃ j : ℕ, X < u*p^j := by
  have big : X < p^X := Nat.lt_pow_self hp.one_lt
  have le : p^X ≤ u*p^X := by simpa using Nat.mul_le_mul_right (p^X) hu
  exact ⟨X, big.trans_le le⟩

/-- Rescaling by the least power of a prime that crosses a height. -/
theorem rescale_above {p u X : ℕ} (hp : p.Prime) (hu : 0 < u) (hX : u ≤ X) :
    ∃ j : ℕ, 0 < j ∧ X < u*p^j ∧ u*p^j ≤ p*X ∧
      (∀ k < j, u*p^k ≤ X) ∧ (u*p^j).primeFactors = u.primeFactors ∪ {p} := by
  let existsAbove := powers_above hp hu X
  let j := Nat.find existsAbove
  have above : X < u*p^j := Nat.find_spec existsAbove
  have positive : 0 < j := by
    by_contra! h
    have e : j = 0 := by omega
    rw [e, pow_zero, mul_one] at above
    omega
  have minimal : ∀ k < j, u*p^k ≤ X := by
    intro k hk
    exact not_lt.mp (Nat.find_min existsAbove hk)
  have previous := minimal (j-1) (by omega)
  have next : u*p^j = p*(u*p^(j-1)) := by
    calc
      u*p^j = u*p^((j-1)+1) := congrArg (fun k : ℕ => u*p^k) (by omega)
      _ = p*(u*p^(j-1)) := by rw [pow_succ]; ac_rfl
  refine ⟨j, positive, above, ?_, minimal, ?_⟩
  · rw [next]
    exact Nat.mul_le_mul_left p previous
  · rw [Nat.primeFactors_mul hu.ne' (pow_ne_zero _ hp.ne_zero),
      Nat.primeFactors_prime_pow positive.ne' hp]

/-- Rescaling by the greatest power of a prime that remains strictly below a height. -/
theorem rescale_below {p u X : ℕ} (hp : p.Prime) (hu : 0 < u) (hX : u*p < X) :
    ∃ j : ℕ, 0 < j ∧ u*p^j < X ∧ X ≤ p*(u*p^j) ∧
      (∀ k, j < k → X ≤ u*p^k) ∧ (u*p^j).primeFactors = u.primeFactors ∪ {p} := by
  have existsAtLeast : ∃ k : ℕ, X ≤ u*p^k := by
    obtain ⟨k, h⟩ := powers_above hp hu X
    exact ⟨k, h.le⟩
  let k := Nat.find existsAtLeast
  have atLeast : X ≤ u*p^k := Nat.find_spec existsAtLeast
  have kTwo : 2 ≤ k := by
    by_contra! h
    have kSmall : k = 0 ∨ k = 1 := by omega
    rcases kSmall with eq | eq
    · rw [eq, pow_zero, mul_one] at atLeast
      have hUp : u ≤ u*p := by simpa using Nat.mul_le_mul_left u hp.pos
      omega
    · rw [eq, pow_one] at atLeast
      omega
  let j := k-1
  have jPos : 0 < j := by dsimp [j]; omega
  have jk : j+1 = k := by dsimp [j]; omega
  have below : u*p^j < X := by
    have h := Nat.find_min existsAtLeast (show j < k by omega)
    exact not_le.mp h
  have next : u*p^k = p*(u*p^j) := by rw [← jk, pow_succ]; ac_rfl
  refine ⟨j, jPos, below, by simpa only [next] using atLeast, ?_, ?_⟩
  · intro m hm
    exact atLeast.trans (Nat.mul_le_mul_left u (pow_le_pow_right' hp.one_lt.le (by omega)))
  · rw [Nat.primeFactors_mul hu.ne' (pow_ne_zero _ hp.ne_zero),
      Nat.primeFactors_prime_pow jPos.ne' hp]


end EnotsWolleyExchange

#print axioms EnotsWolleyExchange.outgoing_constant_gt_incoming
#print axioms EnotsWolleyExchange.weighted_count_gap_impossible


#print axioms EnotsWolleyExchange.rescale_above
#print axioms EnotsWolleyExchange.rescale_below
