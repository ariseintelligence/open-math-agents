import WeightedExchangeGraph

namespace EnotsWolleyPrimeRuns

open OMA.S_oeis_a338059 EnotsWolleyExchange EnotsWolleyCofactors EnotsWolleyExceptions
open scoped BigOperators

namespace ExchangeGraph

noncomputable def ofRecord (support : Finset ℕ) (p q anchor i : ℕ) : ExchangeGraph :=
  ⟨support, p, q, anchor, i+2, p*W (i+3)⟩

noncomputable def fullIndices (g : ExchangeGraph) : Finset ℕ :=
  (Finset.Icc 1 g.last).filter fun j => g.support ⊆ (W j).primeFactors

theorem source_value_le_record_scale {support : Finset ℕ} {p q cutoff anchor i : ℕ}
    (primes : ∀ r ∈ support, r.Prime) (pMem : p ∈ support) (qMem : q ∈ support) (hne : q ≠ p)
    (blocked : ∀ n, cutoff < n → ¬ SupportAllowed support n)
    (anchorLate : cutoff+1 < anchor) (free : ¬ CoversAt support anchor)
    (record : ∀ j : ℕ, 0 < j → j < i+3 → ProperAt support j → W j < W (i+3))
    {j : ℕ} (hj : j ∈ (ofRecord support p q anchor i).sources) :
    W j ≤ (ofRecord support p q anchor i).scale := by
  obtain ⟨after, before, full, _⟩ := mem_sources.mp hj
  change anchor < j at after
  change j ≤ i+2 at before
  change support ⊆ (W j).primeFactors at full
  have shift : j-3+3 = j := by omega
  obtain ⟨m, mp, mLe, mProper, valueBound⟩ :=
    full_value_bound_after_free (i := j-3) primes pMem qMem hne blocked anchorLate free
      (by omega) (by rwa [shift])
  rw [shift] at valueBound
  exact valueBound.le.trans (Nat.mul_le_mul_left p (record m mp (by omega) mProper).le)

theorem proper_card_le_full_add_anchor {g : ExchangeGraph} {cutoff : ℕ}
    (primes : ∀ r ∈ g.support, r.Prime)
    (blocked : ∀ n, cutoff < n → ¬ SupportAllowed g.support n)
    (anchorLate : cutoff+1 < g.anchor) (free : ¬ CoversAt g.support g.anchor) :
    g.properValues.card ≤ g.fullIndices.card+g.anchor := by
  classical
  let proper := (Finset.Icc 1 g.last).filter (ProperAt g.support)
  let early := Finset.Icc 1 g.anchor
  let late := (Finset.Ioc g.anchor g.last).filter fun j =>
    CoversAt g.support j ∧ ¬ g.support ⊆ (W j).primeFactors
  let lateFull := (Finset.Icc g.anchor g.last).filter fun j => g.support ⊆ (W j).primeFactors
  have included : proper ⊆ late ∪ early := by
    intro j hj
    obtain ⟨within, hProper⟩ := Finset.mem_filter.mp hj
    obtain ⟨first, last⟩ := Finset.mem_Icc.mp within
    by_cases earlyAt : j ≤ g.anchor
    · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨first, earlyAt⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_Ioc.mpr ⟨lt_of_not_ge earlyAt, last⟩, hProper⟩)
  have lateSubset : lateFull ⊆ g.fullIndices := by
    intro j hj
    obtain ⟨within, full⟩ := Finset.mem_filter.mp hj
    obtain ⟨first, last⟩ := Finset.mem_Icc.mp within
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, last⟩, full⟩
  have lateBound : late.card ≤ lateFull.card :=
    count_proper_le_full_after_free primes blocked anchorLate free g.last
  calc
    _ ≤ proper.card := Finset.card_image_le
    _ ≤ late.card+early.card := (Finset.card_le_card included).trans (Finset.card_union_le _ _)
    _ ≤ _ := Nat.add_le_add (lateBound.trans (Finset.card_le_card lateSubset)) (by simp [early])

private theorem selected_residual_pos {g : ExchangeGraph}
    {j r : ℕ} (jPos : 0 < j) (full : g.support ⊆ (W j).primeFactors)
    (rPrime : r.Prime) (rOutside : r ∉ g.support) (rDiv : r ∣ W j) :
    0 < g.residual j r := by
  obtain ⟨cPos, partSupport, d, _, factor, _⟩ := target_part_factorization (W_pos jPos) full
  change 0 < g.part j at cPos
  change (g.part j).primeFactors = g.support at partSupport
  change W j = g.part j*d at factor
  have noPart : ¬ r ∣ g.part j := fun h =>
    rOutside (partSupport ▸ Nat.mem_primeFactors.mpr ⟨rPrime, h, cPos.ne'⟩)
  have rDivD := (rPrime.dvd_mul.mp (factor ▸ rDiv)).resolve_left noPart
  have div : g.part j*r ∣ W j := by
    refine ⟨d/r, ?_⟩
    calc
      W j = g.part j*d := factor
      _ = g.part j*((d/r)*r) := congrArg (g.part j*·) (Nat.div_mul_cancel rDivD).symm
      _ = (g.part j*r)*(d/r) := by ring
  exact Nat.div_pos (Nat.le_of_dvd (W_pos jPos) div) (Nat.mul_pos cPos rPrime.pos)

/-- The source masks have at most a uniform logarithmic number of prime divisors. -/
theorem masks_at_proper_records {support : Finset ℕ} {p q cutoff anchor : ℕ}
    (primes : ∀ r ∈ support, r.Prime) (pMem : p ∈ support) (qMem : q ∈ support) (hne : q ≠ p)
    (blocked : ∀ n, cutoff < n → ¬ SupportAllowed support n)
    (anchorLate : cutoff+1 < anchor) (free : ¬ CoversAt support anchor) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ i : ℕ, (wtab anchor).sum ≤ W (i+3) →
      (∀ j : ℕ, 0 < j → j < i+3 → ProperAt support j → W j < W (i+3)) →
      let g := ofRecord support p q anchor i
      (∀ r ∈ support, r ≤ g.threshold) → 1 ≤ Real.log (g.scale:ℝ) →
      ∀ j ∈ g.sources, ∀ r ∈ g.removals j,
        0 < g.mask j r ∧ ((g.mask j r).primeFactors.card:ℝ) ≤ D*Real.log (g.scale:ℝ) := by
  let A : ℕ := (16*(p+7)^2)^2
  have aPos : 0 < A := by dsimp [A]; positivity
  have aReal : 0 < (A:ℝ) := by exact_mod_cast aPos
  have logA : 0 ≤ Real.log (A:ℝ) := Real.log_natCast_nonneg A
  let D := (Real.log (A:ℝ)+5)/Real.log 2
  have logTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨D, div_nonneg (by linarith) logTwo.le, ?_⟩
  intro i high record g small logScale j hj r hr
  have Xpos : 0 < g.scale := Nat.mul_pos (primes p pMem).pos (W_pos (by omega))
  have Xreal : 0 < (g.scale:ℝ) := by exact_mod_cast Xpos
  obtain ⟨after, before, full, _⟩ := mem_sources.mp hj
  change anchor < j at after
  change j ≤ i+2 at before
  have jPos : 0 < j := by omega
  obtain ⟨_, rLargeMem⟩ := Finset.mem_erase.mp hr
  obtain ⟨rFactors, rLarge⟩ := Finset.mem_filter.mp rLargeMem
  have rPrime := Nat.prime_of_mem_primeFactors rFactors
  have rOutside : r ∉ g.support := fun h => (not_lt_of_ge (small r h)) rLarge
  have dPos := selected_residual_pos jPos full rPrime rOutside (Nat.dvd_of_mem_primeFactors rFactors)
  have maskPos : 0 < g.mask j r := Nat.mul_pos (W_pos (by omega)) dPos
  have lagBound : W (j-2) < (16*((p+1)*g.scale+6)^2)^2 :=
    prefix_polynomial_at_proper_record primes pMem qMem hne blocked anchorLate free high record
      (by omega) (by omega)
  have scaleUp : (p+1)*g.scale+6 ≤ (p+7)*g.scale := by
    calc
      _ ≤ (p+1)*g.scale+6*g.scale :=
        Nat.add_le_add_left (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left 6 Xpos) _
      _ = _ := by ring
  have prefixBound : W (j-2) ≤ A*g.scale^4 := by
    calc
      _ ≤ (16*((p+1)*g.scale+6)^2)^2 := lagBound.le
      _ ≤ (16*((p+7)*g.scale)^2)^2 :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left scaleUp 2)) 2
      _ = _ := by unfold A; ring
  have sourceBound : W j ≤ g.scale :=
    source_value_le_record_scale primes pMem qMem hne blocked anchorLate free record hj
  have residualBound : g.residual j r ≤ g.scale := (Nat.div_le_self _ _).trans sourceBound
  have maskBound : g.mask j r ≤ A*g.scale^5 := by
    calc
      _ ≤ (A*g.scale^4)*g.scale := Nat.mul_le_mul prefixBound residualBound
      _ = _ := by ring
  have maskReal : 0 < (g.mask j r:ℝ) := by exact_mod_cast maskPos
  have logMask : Real.log (g.mask j r:ℝ) ≤ Real.log (A:ℝ)+5*Real.log (g.scale:ℝ) := by
    calc
      _ ≤ Real.log ((A:ℝ)*(g.scale:ℝ)^5) := Real.log_le_log maskReal (by exact_mod_cast maskBound)
      _ = _ := by rw [Real.log_mul aReal.ne' (pow_pos Xreal 5).ne', Real.log_pow]; norm_num
  refine ⟨maskPos, ?_⟩
  have count := (prime_divisor_card_mul_log_two maskPos).trans logMask
  have compare := mul_le_mul_of_nonneg_left logScale logA
  have countBound : ((g.mask j r).primeFactors.card:ℝ)*Real.log 2 ≤
      (Real.log (A:ℝ)+5)*Real.log (g.scale:ℝ) := by nlinarith only [count, compare]
  have final := (le_div_iff₀ logTwo).mpr countBound
  have eq : (Real.log (A:ℝ)+5)*Real.log (g.scale:ℝ)/Real.log 2 =
      D*Real.log (g.scale:ℝ) := by unfold D; ring
  rwa [eq] at final

end ExchangeGraph
end EnotsWolleyPrimeRuns

#print axioms EnotsWolleyPrimeRuns.ExchangeGraph.source_value_le_record_scale
#print axioms EnotsWolleyPrimeRuns.ExchangeGraph.proper_card_le_full_add_anchor
#print axioms EnotsWolleyPrimeRuns.ExchangeGraph.masks_at_proper_records
