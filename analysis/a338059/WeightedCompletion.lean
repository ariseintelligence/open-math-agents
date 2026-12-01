import RecordExchange
import EnotsInjectivity

namespace EnotsWolleyPrimeRuns

open OMA.S_oeis_a338059 EnotsWolleyExchange EnotsWolleyExceptions Filter
open scoped BigOperators Topology

private theorem eventually_record_scale (support : Finset ℕ) :
    ∀ᶠ X : ℕ in atTop, (∀ r ∈ support, r ≤ largePrimeThreshold X) ∧
      1 ≤ Real.log (X:ℝ) := by
  have tNat : Tendsto (fun X : ℕ => (X:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have tLog := Real.tendsto_log_atTop.comp tNat
  filter_upwards [tendsto_atTop.1 tLog (((support.sup id:ℕ):ℝ)+2)] with X logBig
  let u := Real.log (X:ℝ)
  change ((support.sup id:ℕ):ℝ)+2 ≤ u at logBig
  have uTwo : 2 ≤ u := by linarith [show 0 ≤ ((support.sup id:ℕ):ℝ) from Nat.cast_nonneg _]
  have uPos : 0 < u := by linarith
  have sq : 1 ≤ u^2 := by nlinarith [sq_nonneg (u-2)]
  have cube : u ≤ u^3 := by nlinarith only [mul_le_mul_of_nonneg_right sq uPos.le]
  refine ⟨?_, by linarith⟩
  intro r hr
  have upper : r ≤ support.sup id := Finset.le_sup (f := id) hr
  have cast : (r:ℝ) ≤ ((support.sup id:ℕ):ℝ) := by exact_mod_cast upper
  apply Nat.le_floor
  exact (cast.trans (by linarith : ((support.sup id:ℕ):ℝ) ≤ u)).trans cube

private theorem eventually_full_population_exceeds {c : ℝ} (cPos : 0 < c) (target : ℝ) :
    ∀ᶠ H : ℕ in atTop, target < c*(H:ℝ)/Real.log (Real.log (H:ℝ)) := by
  have tNat : Tendsto (fun H : ℕ => (H:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have tLog := Real.tendsto_log_atTop.comp tNat
  have tDouble := Real.tendsto_log_atTop.comp tLog
  filter_upwards [eventually_ge_atTop (2:ℕ), tendsto_atTop.1 tLog (2:ℝ),
    tendsto_atTop.1 tDouble (max 1 (4*(|target|+1)/c))] with H high logBig doubleBig
  let x : ℝ := H
  let L := Real.log (Real.log x)
  have xPos : 0 < x := by dsimp [x]; exact_mod_cast (show 0 < H by omega)
  have lOne : 1 ≤ L := (le_max_left _ _).trans doubleBig
  have lPos : 0 < L := by linarith
  have logTwo : 2 ≤ Real.log x := logBig
  have logPos : 0 < Real.log x := by linarith
  have sq : L^2 ≤ 4*x := by
    have estimate := Real.log_le_sub_one_of_pos (Real.sqrt_pos_of_pos xPos)
    rw [Real.log_sqrt xPos.le] at estimate
    have logEstimate := Real.log_le_sub_one_of_pos logPos
    change L ≤ Real.log x-1 at logEstimate
    have upper : L ≤ 2*Real.sqrt x := by linarith
    calc
      _ ≤ (2*Real.sqrt x)^2 := pow_le_pow_left₀ lPos.le upper 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt xPos.le]; norm_num
  have large : 4*(|target|+1) ≤ L*c := (div_le_iff₀ cPos).mp
    ((le_max_right _ _).trans doubleBig)
  have lower : c*L/4 ≤ c*x/L := by
    apply (le_div_iff₀ lPos).mpr
    nlinarith only [mul_le_mul_of_nonneg_left sq cPos.le]
  have strict : target < c*L/4 := by linarith [le_abs_self target]
  exact strict.trans_le lower

/-- The weighted comparison excludes infinitely many covered episodes after a cutoff. -/
theorem finite_entries_after_cutoff
    (pnt : Tendsto (fun x : ℝ => Chebyshev.theta x/x) atTop (𝓝 1))
    {support : Finset ℕ} {p q cutoff : ℕ}
    (primes : ∀ r ∈ support, r.Prime) (pMem : p ∈ support) (qMem : q ∈ support)
    (order : p < q) (blocked : ∀ n, cutoff < n → ¬ SupportAllowed support n) :
    ∃ cutoff' : ℕ, ∀ i : ℕ, cutoff' < i → CoversAt support (i+1) → CoversAt support i := by
  classical
  by_contra noFinite
  have late (n : ℕ) : ∃ j : ℕ, n < j ∧ CoversAt support (j+1) ∧ ¬ CoversAt support j := by
    by_contra! none
    exact noFinite ⟨n, none⟩
  have starts (n : ℕ) : ∃ j : ℕ, n < j ∧ ¬ CoversAt support (j+1) ∧ CoversAt support (j+2) := by
    obtain ⟨k, kn, covered, free⟩ := late (n+1)
    refine ⟨k-1, by omega, ?_, ?_⟩
    · rwa [show k-1+1 = k by omega]
    · rwa [show k-1+2 = k+1 by omega]
  obtain ⟨start, startLe, free, _⟩ := starts (cutoff+1)
  let anchor := start+1
  have anchorLate : cutoff+1 < anchor := by dsimp [anchor]; omega
  have anchorFree : ¬ CoversAt support anchor := free
  have distinct : q ≠ p := order.ne.symm
  have unbounded := proper_values_unbounded_of_late_entries primes pMem qMem distinct blocked starts
  obtain ⟨C, CPos, populationHeight, population⟩ :=
    full_population_lower_at_proper_records primes pMem qMem distinct blocked anchorLate anchorFree
  obtain ⟨D, DNonneg, masks⟩ :=
    ExchangeGraph.masks_at_proper_records primes pMem qMem distinct blocked anchorLate anchorFree
  let S := ∏ t ∈ support, (1:ℝ)/((t:ℝ)-1)
  let α : ℝ := (3/16)*((1:ℝ)/(p:ℝ)+1/(q:ℝ))
  let β := S*Real.log (4/3)
  have SPos : 0 < S := Finset.prod_pos fun t ht => by
    have h : 1 < (t:ℝ) := by exact_mod_cast (primes t ht).one_lt
    exact div_pos (by norm_num) (by linarith)
  have βNonneg : 0 ≤ β := mul_nonneg SPos.le (Real.log_nonneg (by norm_num))
  have gap : β < α := outgoing_constant_gt_incoming primes pMem qMem order
  apply weighted_count_gap_impossible βNonneg gap (anchor:ℝ)
  intro δ η δPos ηPos threshold
  obtain ⟨goodHeight, goodCount⟩ :=
    good_source_population_at_proper_records primes pMem qMem distinct blocked anchorLate anchorFree ηPos
  obtain ⟨fullHeight, fullLarge⟩ := eventually_atTop.1 (eventually_full_population_exceeds CPos threshold)
  obtain ⟨outHeight, outAt⟩ := eventually_atTop.1
    (outgoing_window_weight_eventually_ge pnt DNonneg (div_pos δPos (by norm_num : (0:ℝ) < 2)))
  let ε := δ/S
  have εPos : 0 < ε := div_pos δPos SPos
  obtain ⟨inHeight, inAt⟩ := eventually_atTop.1 (reverse_window_weight_eventually_le pnt εPos)
  obtain ⟨smallHeight, scaleAt⟩ := eventually_atTop.1 (eventually_record_scale support)
  let minimum := (wtab anchor).sum+populationHeight+goodHeight+fullHeight+outHeight+inHeight+smallHeight
  obtain ⟨N, nLate, high, proper, record⟩ :=
    proper_records_arbitrarily_late unbounded (max anchor 2) minimum
  let i := N-3
  have nThree : 3 ≤ N := by have h := (Nat.le_max_right anchor 2).trans_lt nLate; omega
  have nAnchor : anchor < N := (Nat.le_max_left anchor 2).trans_lt nLate
  have index : i+3 = N := by dsimp [i]; omega
  have after : anchor < i+3 := by rwa [index]
  have properHere : ProperAt support (i+3) := by rwa [index]
  have atRecord : ∀ j : ℕ, 0 < j → j < i+3 → ProperAt support j → W j < W (i+3) := by
    simpa only [index] using record
  have height : minimum ≤ W (i+3) := by rw [index]; exact high.le
  dsimp only [minimum] at height
  let g := ExchangeGraph.ofRecord support p q anchor i
  have heightScale : W (i+3) ≤ g.scale := by
    have pOne : 1 ≤ p := (primes p pMem).pos
    change W (i+3) ≤ p*W (i+3)
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (W (i+3)) pOne
  obtain ⟨small, logScale⟩ := scaleAt g.scale ((show smallHeight ≤ W (i+3) by omega).trans heightScale)
  have sourceBound (j : ℕ) (hj : j ∈ g.sources) : W j ≤ g.scale :=
    ExchangeGraph.source_value_le_record_scale primes pMem qMem distinct blocked anchorLate anchorFree atRecord hj
  have facts : ∀ e ∈ g.edges, ExchangeGraph.EdgeFacts g e :=
    fun e he => ExchangeGraph.facts_of_edge primes pMem qMem order small blocked anchorLate anchorFree he
  have supplies := outAt g.scale ((show outHeight ≤ W (i+3) by omega).trans heightScale)
  have windows (j : ℕ) (hj : j ∈ g.sources) (r : ℕ) (hr : r ∈ g.removals j)
      (t : ℕ) (ht : t ∈ g.targets) :
      1/(4*(t:ℝ))-δ/2 ≤ ((admissibleInserted (g.mask j r) (g.part j) r t).card:ℝ)*
        (Real.log (r:ℝ)/((g.part j:ℝ)*(r:ℝ))) := by
    obtain ⟨jAfter, _, full, good⟩ := ExchangeGraph.mem_sources.mp hj
    have jPos : 0 < j := Nat.zero_lt_of_lt jAfter
    have partFacts := target_part_factorization (W_pos jPos) full
    obtain ⟨tMem, tPrime, s, sMem, sPrime, tDiff⟩ :=
      ExchangeGraph.target_or_other primes pMem qMem order ht
    have two : 2*t ≤ g.part j :=
      two_target_primes_bound partFacts.1 partFacts.2.1 tPrime sPrime tMem sMem tDiff
    obtain ⟨rFactors, rLarge⟩ := Finset.mem_filter.mp (Finset.mem_erase.mp hr).2
    have rSmall := (Nat.le_of_dvd (W_pos jPos) (Nat.dvd_of_mem_primeFactors rFactors)).trans (sourceBound j hj)
    obtain ⟨maskPos, maskCount⟩ := masks i (by omega) atRecord small logScale j hj r hr
    exact supplies _ _ _ _ tPrime.pos two maskPos rLarge rSmall good.1 maskCount
  let total := ∑ e ∈ g.edges, g.weight e
  have outLower : (α-δ)*(g.sources.card:ℝ) ≤ total := by
    unfold total
    rw [ExchangeGraph.total_weight_by_sources]
    calc
      _ = ∑ _ ∈ g.sources, (α-δ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum (fun j hj =>
        ExchangeGraph.outgoing_weight_ge g primes pMem qMem order δPos.le windows hj)
  have reverse := inAt g.scale ((show inHeight ≤ W (i+3) by omega).trans heightScale)
  have inUpper : total ≤ (β+δ)*(g.properValues.card:ℝ) := by
    unfold total
    rw [ExchangeGraph.total_weight_by_destinations g facts]
    calc
      _ ≤ ∑ _ ∈ g.properValues, S*(Real.log (4/3)+ε) :=
        Finset.sum_le_sum (fun w _ =>
          ExchangeGraph.incoming_weight_le g primes facts sourceBound εPos reverse w)
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        dsimp [ε,β]
        field_simp [SPos.ne']
  have manyFull := (fullLarge (W (i+3)) (by omega)).trans_le
    (population i after properHere (by omega) atRecord)
  have manyGood := goodCount i after properHere (by omega) atRecord
  have properUpper := ExchangeGraph.proper_card_le_full_add_anchor (g := g)
    primes blocked anchorLate anchorFree
  exact ⟨(g.fullIndices.card:ℝ), (g.sources.card:ℝ), (g.properValues.card:ℝ), total,
    manyFull, manyGood, outLower, inUpper, by exact_mod_cast properUpper⟩

/-- A missing value whose support has at least two primes has only finitely many late entries. -/
theorem finite_entries_of_missing
    (pnt : Tendsto (fun x : ℝ => Chebyshev.theta x/x) atTop (𝓝 1))
    (v : ℕ) (card : 2 ≤ v.primeFactors.card)
    (missing : ¬ ∃ i : ℕ, 0 < i ∧ W i = v) :
    ∃ cutoff : ℕ, ∀ i : ℕ, cutoff < i →
      CoversAt v.primeFactors (i+1) → CoversAt v.primeFactors i := by
  have vPos : 0 < v := Nat.pos_of_ne_zero (fun h => by subst v; simp at card)
  obtain ⟨cutoff, blocked⟩ := omitted_support_eventually_blocked vPos missing
  obtain ⟨p, pMem, q, qMem, different⟩ := Finset.one_lt_card.mp (show 1 < v.primeFactors.card from card)
  have primes (r : ℕ) (hr : r ∈ v.primeFactors) := Nat.prime_of_mem_primeFactors hr
  rcases lt_or_gt_of_ne different with ordered | ordered
  · exact finite_entries_after_cutoff pnt primes pMem qMem ordered blocked
  · exact finite_entries_after_cutoff pnt primes qMem pMem ordered blocked

/-- The weighted estimates complete the Enots–Wolley permutation theorem. -/
theorem full_A338059_of_prime_number_theorem
    (pnt : Tendsto (fun x : ℝ => Chebyshev.theta x/x) atTop (𝓝 1)) :
    type_of% @OMA.S_oeis_a338059.main :=
  OMA.R_oeis_a338059_R1.main EnotsWolley.sequence_injective
    (OMA.R_oeis_a338059_R1_H2_R1.main
      (base_coverage_of_finite_entries (finite_entries_of_missing pnt))
      run_starts)

end EnotsWolleyPrimeRuns

#print axioms EnotsWolleyPrimeRuns.finite_entries_after_cutoff
#print axioms EnotsWolleyPrimeRuns.full_A338059_of_prime_number_theorem
