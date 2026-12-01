import CoverageBridge
import ExchangeWeightArithmetic

namespace EnotsWolleyPrimeRuns

open OMA.S_oeis_a338059 EnotsWolleyExchange EnotsWolleyExceptions
open scoped BigOperators

/-- Record parameters determining a finite exchange graph. -/
structure ExchangeGraph where
  support : Finset ℕ
  firstTarget : ℕ
  secondTarget : ℕ
  anchor : ℕ
  last : ℕ
  scale : ℕ

namespace ExchangeGraph

abbrev Choice := Σ _ : ℕ, Σ _ : ℕ, ℕ
abbrev Edge := Σ _ : ℕ, Choice

noncomputable def threshold (g : ExchangeGraph) : ℕ := largePrimeThreshold g.scale

def targets (g : ExchangeGraph) : Finset ℕ := {g.firstTarget, g.secondTarget}

open Classical in
noncomputable def sources (g : ExchangeGraph) : Finset ℕ :=
  (Finset.Ioc g.anchor g.last).filter fun j =>
    g.support ⊆ (W j).primeFactors ∧ GoodSource g.support g.scale (W j)

open Classical in
noncomputable def properValues (g : ExchangeGraph) : Finset ℕ :=
  ((Finset.Icc 1 g.last).filter (ProperAt g.support)).image W

noncomputable def protectedPrime (g : ExchangeGraph) (j : ℕ) : ℕ :=
  sInf {p : ℕ | ProtectedAt g.support (j-3) p}

noncomputable def part (g : ExchangeGraph) (j : ℕ) : ℕ := targetPart g.support (W j)

noncomputable def residual (g : ExchangeGraph) (j r : ℕ) : ℕ := W j/(g.part j*r)

noncomputable def mask (g : ExchangeGraph) (j r : ℕ) : ℕ := W (j-2)*g.residual j r

noncomputable def removals (g : ExchangeGraph) (j : ℕ) : Finset ℕ :=
  (largeFactors g.threshold (W j)).erase (g.protectedPrime j)

noncomputable def choices (g : ExchangeGraph) (j : ℕ) : Finset Choice :=
  (g.removals j).sigma fun r => g.targets.sigma fun t =>
    admissibleInserted (g.mask j r) (g.part j) r t

noncomputable def edges (g : ExchangeGraph) : Finset Edge := g.sources.sigma g.choices

noncomputable def destination (g : ExchangeGraph) (e : Edge) : ℕ :=
  e.2.2.1 * g.residual e.1 e.2.1 * e.2.2.2

noncomputable def weight (g : ExchangeGraph) (e : Edge) : ℝ :=
  Real.log (e.2.1:ℝ)/((g.part e.1:ℝ)*(e.2.1:ℝ)*((largeFactors g.threshold (W e.1)).card:ℝ))

open Classical in
noncomputable def parts (g : ExchangeGraph) : Finset ℕ :=
  (Finset.Icc 1 g.scale).filter fun c =>
    c.primeFactors = g.support ∧ (c:ℝ) ≤ (Real.log (Real.log (g.scale:ℝ)))^4

theorem mem_sources {g : ExchangeGraph} {j : ℕ} :
    j ∈ g.sources ↔ g.anchor < j ∧ j ≤ g.last ∧
      g.support ⊆ (W j).primeFactors ∧ GoodSource g.support g.scale (W j) := by
  simp only [sources, Finset.mem_filter, Finset.mem_Ioc, and_assoc]

theorem mem_choices {g : ExchangeGraph} {j : ℕ} {a : Choice} :
    a ∈ g.choices j ↔ a.1 ∈ g.removals j ∧ a.2.1 ∈ g.targets ∧
      a.2.2 ∈ admissibleInserted (g.mask j a.1) (g.part j) a.1 a.2.1 := by
  rw [choices, Finset.mem_sigma, Finset.mem_sigma]

theorem target_or_other {g : ExchangeGraph} (prime : ∀ p ∈ g.support, p.Prime)
    (pIn : g.firstTarget ∈ g.support) (qIn : g.secondTarget ∈ g.support)
    (order : g.firstTarget < g.secondTarget) {t : ℕ} (ht : t ∈ g.targets) :
    t ∈ g.support ∧ t.Prime ∧ ∃ s : ℕ, s ∈ g.support ∧ s.Prime ∧ t ≠ s := by
  rcases Finset.mem_insert.mp ht with eq | h
  · subst t
    exact ⟨pIn, prime _ pIn, g.secondTarget, qIn, prime _ qIn, order.ne⟩
  · have eq := Finset.mem_singleton.mp h
    subst t
    exact ⟨qIn, prime _ qIn, g.firstTarget, pIn, prime _ pIn, order.ne.symm⟩

theorem protected_of_after_anchor {g : ExchangeGraph} (primes : ∀ p ∈ g.support, p.Prime)
    (pIn : g.firstTarget ∈ g.support) {cutoff : ℕ}
    (blocked : ∀ n, cutoff < n → ¬ SupportAllowed g.support n)
    (anchorLate : cutoff+1 < g.anchor) (free : ¬ CoversAt g.support g.anchor)
    {j : ℕ} (hj : j ∈ g.sources) : ProtectedAt g.support (j-3) (g.protectedPrime j) := by
  obtain ⟨after, _, full, _⟩ := mem_sources.mp hj
  have shift : j-3+3 = j := by omega
  have prev := full_predecessor_free_or_full (i := j-3) primes pIn blocked anchorLate free
    (by omega) (by rwa [shift])
  obtain ⟨p, h⟩ := protected_prime_exists prev
  exact Nat.sInf_mem (show Set.Nonempty {x : ℕ | ProtectedAt g.support (j-3) x} from ⟨p, h⟩)

/-- The numerical data of an edge and the historical proper value it reaches. -/
structure EdgeFacts (g : ExchangeGraph) (e : Edge) : Prop where
  targetPrime : e.2.2.1.Prime
  sourcePartPositive : 0 < g.part e.1
  sourcePartSupport : (g.part e.1).primeFactors = g.support
  sourceFactorization : W e.1 = g.part e.1 * g.residual e.1 e.2.1 * e.2.1
  destinationProper : g.destination e ∈ g.properValues
  destinationSupport : (g.destination e).primeFactors ∩ g.support = {e.2.2.1}
  sameLargeCount :
    (largeFactors g.threshold (g.destination e)).card = (largeFactors g.threshold (W e.1)).card
  incomingInserted : e.2.2.2 ∈ largeFactors g.threshold (g.destination e)
  incomingRemoved : e.2.1 ∈ incomingPrimes (g.part e.1) e.2.2.1 e.2.2.2

theorem facts_of_edge {g : ExchangeGraph} {cutoff : ℕ} (primes : ∀ p ∈ g.support, p.Prime)
    (pIn : g.firstTarget ∈ g.support) (qIn : g.secondTarget ∈ g.support)
    (order : g.firstTarget < g.secondTarget) (small : ∀ p ∈ g.support, p ≤ g.threshold)
    (blocked : ∀ n, cutoff < n → ¬ SupportAllowed g.support n)
    (anchorLate : cutoff+1 < g.anchor) (free : ¬ CoversAt g.support g.anchor)
    {e : Edge} (he : e ∈ g.edges) : EdgeFacts g e := by
  classical
  rcases e with ⟨j, r, t, ell⟩
  obtain ⟨hj, chosen⟩ := Finset.mem_sigma.mp he
  change j ∈ g.sources at hj
  change (⟨r,t,ell⟩ : Choice) ∈ g.choices j at chosen
  obtain ⟨after, before, full, good⟩ := mem_sources.mp hj
  obtain ⟨hr, ht, hell⟩ := mem_choices.mp chosen
  change r ∈ g.removals j at hr
  change t ∈ g.targets at ht
  change ell ∈ admissibleInserted (g.mask j r) (g.part j) r t at hell
  obtain ⟨different, rl⟩ := Finset.mem_erase.mp hr
  obtain ⟨rFactors, rLarge⟩ := Finset.mem_filter.mp rl
  obtain ⟨tIn, tPrime, s, sIn, sPrime, diffTarget⟩ := target_or_other primes pIn qIn order ht
  obtain ⟨ellPrime, low, high, exclude⟩ := (mem_admissibleInserted tPrime.pos).mp hell
  have backwards : g.protectedPrime j ≠ r := different.symm
  have jp : 0 < j := by omega
  have shift : j-3+3 = j := by omega
  have shiftMask : j-3+1 = j-2 := by omega
  have keep := protected_of_after_anchor primes pIn blocked anchorLate free hj
  have rPrime := Nat.prime_of_mem_primeFactors rFactors
  have rOutside : r ∉ g.support := fun h => (not_lt_of_ge (small r h)) rLarge
  have hDiv : g.protectedPrime j ∣ W j := by
    have h := keep.2.2.1
    rwa [shift] at h
  have cData := target_part_factorization (W_pos jp) full
  obtain ⟨d, dPos, dec, freePart, noR, protectedDiv⟩ :=
    remove_outside_prime (W_pos jp) full rPrime keep.1 rOutside keep.2.1 backwards
      (Nat.dvd_of_mem_primeFactors rFactors) hDiv (good.2.1 r rPrime rLarge)
  have cPos : 0 < g.part j := cData.1
  have cSupport : (g.part j).primeFactors = g.support := cData.2.1
  have factor : W j = g.part j*d*r := dec
  have dEq : g.residual j r = d := by
    calc
      _ = (g.part j*d*r)/(g.part j*r) := congrArg (fun n : ℕ => n/(g.part j*r)) factor
      _ = (d*(g.part j*r))/(g.part j*r) := by congr 1; ring
      _ = d := Nat.mul_div_cancel d (Nat.mul_pos cPos rPrime.pos)
  have safe : ¬ ell ∣ W (j-3+1)*d := by
    rw [shiftMask, ← dEq]
    exact exclude
  have none : ¬ ell ∣ d := fun hd => safe (dvd_trans hd (dvd_mul_left _ _))
  have factorAt : W (j-3+3) = g.part j*d*r := by rwa [shift]
  obtain ⟨i, ip, iLe, iEq, proper, _, _, intersect, count⟩ :=
    prime_exchange_is_historical cPos dPos cSupport factorAt small freePart
      rPrime tPrime sPrime ellPrime tIn sIn diffTarget rLarge noR keep protectedDiv safe low high
  have dest : g.destination ⟨j,r,t,ell⟩ = t*d*ell := by
    change t*g.residual j r*ell = _
    rw [dEq]
  have destIn : g.destination ⟨j,r,t,ell⟩ ∈ g.properValues := by
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨ip, by omega⟩, proper⟩, iEq.trans dest.symm⟩
  have increased := (exchange_preserves_large_count cPos dPos cSupport small freePart
      rPrime tPrime sPrime ellPrime tIn sIn diffTarget rLarge noR none low high).1
  have ellIn : ell ∈ largeFactors g.threshold (g.destination ⟨j,r,t,ell⟩) := by
    rw [dest]
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨ellPrime, dvd_mul_left _ _, (Nat.mul_pos (Nat.mul_pos tPrime.pos dPos) ellPrime.pos).ne'⟩,
      rLarge.trans increased⟩
  refine ⟨tPrime, cPos, cSupport, ?_, destIn, ?_, ?_, ellIn,
    mem_incomingPrimes_of_exchange cPos rPrime low high⟩
  · change W j = g.part j*g.residual j r*r
    rwa [dEq]
  · rwa [dest, ← iEq]
  · rw [shift] at count
    rwa [dest, ← iEq]

noncomputable def incomingEdges (g : ExchangeGraph) (w : ℕ) : Finset Edge :=
  g.edges.filter fun e => g.destination e = w

theorem total_weight_by_sources (g : ExchangeGraph) :
    (∑ e ∈ g.edges, g.weight e) =
      ∑ j ∈ g.sources, ∑ a ∈ g.choices j, g.weight ⟨j,a⟩ := by
  rw [edges, Finset.sum_sigma]

theorem total_weight_by_destinations (g : ExchangeGraph)
    (facts : ∀ e ∈ g.edges, EdgeFacts g e) :
    (∑ e ∈ g.edges, g.weight e) =
      ∑ w ∈ g.properValues, ∑ e ∈ g.incomingEdges w, g.weight e :=
  (Finset.sum_fiberwise_of_maps_to (g := g.destination)
    (fun e he => (facts e he).destinationProper) g.weight).symm

private abbrev ReverseKey := Σ _ : ℕ, Σ _ : ℕ, ℕ

private noncomputable def incomingKey (g : ExchangeGraph) (e : Edge) : ReverseKey :=
  ⟨e.2.2.2, g.part e.1, e.2.1⟩

theorem source_mem_of_edge {g : ExchangeGraph} {e : Edge} (he : e ∈ g.edges) :
    e.1 ∈ g.sources := (Finset.mem_sigma.mp he).1

private theorem incomingKey_injective {g : ExchangeGraph} {w : ℕ}
    (facts : ∀ e ∈ g.edges, EdgeFacts g e) :
    Set.InjOn g.incomingKey (↑(g.incomingEdges w) : Set Edge) := by
  rintro ⟨j,r,t,ell⟩ hj ⟨i,r',t',ell'⟩ hi equal
  have ellEq : ell = ell' := congrArg (fun x : ReverseKey => x.1) equal
  have partEq : g.part j = g.part i := congrArg (fun x : ReverseKey => x.2.1) equal
  have rEq : r = r' := congrArg (fun x : ReverseKey => x.2.2) equal
  subst ell'
  subst r'
  have hj' : (⟨j,r,t,ell⟩ : Edge) ∈ g.incomingEdges w := hj
  have hi' : (⟨i,r,t',ell⟩ : Edge) ∈ g.incomingEdges w := hi
  obtain ⟨ej, dj⟩ := Finset.mem_filter.mp hj'
  obtain ⟨ei, di⟩ := Finset.mem_filter.mp hi'
  have fj := facts _ ej
  have fi := facts _ ei
  have tj : w.primeFactors ∩ g.support = {t} := by rw [← dj]; exact fj.destinationSupport
  have ti : w.primeFactors ∩ g.support = {t'} := by rw [← di]; exact fi.destinationSupport
  have ellPos : 0 < ell := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp
    (show ell ∈ largeFactors g.threshold (g.destination ⟨j,r,t,ell⟩) from fj.incomingInserted)).1).pos
  have fEq : W i = g.part j*g.residual i r*r := by rw [partEq]; exact fi.sourceFactorization
  obtain ⟨targetEq, _, valueEq⟩ := incoming_exchange_unique fj.targetPrime.pos ellPos tj ti
    dj.symm di.symm fj.sourceFactorization fEq
  have jPos : 0 < j := Nat.zero_lt_of_lt (mem_sources.mp (source_mem_of_edge ej)).1
  have iPos : 0 < i := Nat.zero_lt_of_lt (mem_sources.mp (source_mem_of_edge ei)).1
  have indexEq : j = i := W_injOn jPos iPos valueEq
  subst i
  subst t'
  rfl

/-- An individual proper value receives at most the target reciprocal mass times the
uniform upper bound on its weighted prime intervals. -/
theorem incoming_weight_le (g : ExchangeGraph) (primes : ∀ p ∈ g.support, p.Prime)
    (facts : ∀ e ∈ g.edges, EdgeFacts g e) (sourceBound : ∀ j ∈ g.sources, W j ≤ g.scale)
    {ε : ℝ} (εPos : 0 < ε)
    (reverse : ∀ c t ell : ℕ, 0 < c → 0 < t →
      (c:ℝ) ≤ (Real.log (Real.log (g.scale:ℝ)))^4 → g.threshold < ell →
      (∑ r ∈ incomingPrimes c t ell, Real.log (r:ℝ)/(r:ℝ)) ≤ Real.log (4/3)+ε)
    (w : ℕ) :
    (∑ e ∈ g.incomingEdges w, g.weight e) ≤
      (∏ t ∈ g.support, (1:ℝ)/((t:ℝ)-1))*(Real.log (4/3)+ε) := by
  classical
  let S := ∏ t ∈ g.support, (1:ℝ)/((t:ℝ)-1)
  let U := Real.log (4/3)+ε
  have uNonneg : 0 ≤ U := add_nonneg (Real.log_nonneg (by norm_num)) εPos.le
  have sNonneg : 0 ≤ S := Finset.prod_nonneg fun p hp => by
    have lt : 1 < (p:ℝ) := by exact_mod_cast (primes p hp).one_lt
    exact div_nonneg (by norm_num) (by linarith)
  change (∑ e ∈ g.incomingEdges w, g.weight e) ≤ S*U
  by_cases h : (g.incomingEdges w).Nonempty
  · obtain ⟨e₀, he₀⟩ := h
    have f₀ := facts e₀ (Finset.mem_filter.mp he₀).1
    let t := e₀.2.2.1
    let large := largeFactors g.threshold w
    let κ := large.card
    have dest₀ := (Finset.mem_filter.mp he₀).2
    have tPos : 0 < t := f₀.targetPrime.pos
    have ell₀ : e₀.2.2.2 ∈ large := by
      change e₀.2.2.2 ∈ largeFactors g.threshold w
      rw [← dest₀]
      exact f₀.incomingInserted
    have κPos : 0 < (κ:ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨_, ell₀⟩
    have fixed : w.primeFactors ∩ g.support = {t} := by
      rw [← dest₀]
      exact f₀.destinationSupport
    have atTarget (e : Edge) (he : e ∈ g.incomingEdges w) : e.2.2.1 = t := by
      have same := (facts e (Finset.mem_filter.mp he).1).destinationSupport
      rw [(Finset.mem_filter.mp he).2, fixed] at same
      exact Finset.singleton_injective same.symm
    have allowed (c : ℕ) (hc : c ∈ g.parts) :
        0 < c ∧ c ≤ g.scale ∧ c.primeFactors = g.support := by
      obtain ⟨h, shape, _⟩ := Finset.mem_filter.mp hc
      exact ⟨(Finset.mem_Icc.mp h).1, (Finset.mem_Icc.mp h).2, shape⟩
    have mass : (∑ c ∈ g.parts, (1:ℝ)/(c:ℝ)) ≤ S :=
      target_parts_reciprocal_sum_le g.scale primes allowed
    let possible := large.sigma fun ell => g.parts.sigma fun c => incomingPrimes c t ell
    let score (k : ReverseKey) : ℝ :=
      (1/(κ:ℝ))*((1/(k.2.1:ℝ))*(Real.log (k.2.2:ℝ)/(k.2.2:ℝ)))
    have image : (g.incomingEdges w).image g.incomingKey ⊆ possible := by
      intro k hk
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨edge, dest⟩ := Finset.mem_filter.mp he
      have f := facts e edge
      have source := source_mem_of_edge edge
      have pos := Nat.zero_lt_of_lt (mem_sources.mp source).1
      have div : g.part e.1 ∣ W e.1 := ⟨g.residual e.1 e.2.1*e.2.1, by
        rw [f.sourceFactorization]
        ring⟩
      have partLe := (Nat.le_of_dvd (W_pos pos) div).trans (sourceBound _ source)
      have partIn : g.part e.1 ∈ g.parts :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨f.sourcePartPositive, partLe⟩,
          f.sourcePartSupport, (mem_sources.mp source).2.2.2.1⟩
      have ellIn : e.2.2.2 ∈ large := by
        change e.2.2.2 ∈ largeFactors g.threshold w
        rw [← dest]
        exact f.incomingInserted
      have removed : e.2.1 ∈ incomingPrimes (g.part e.1) t e.2.2.2 := by
        rw [← atTarget e he]
        exact f.incomingRemoved
      exact Finset.mem_sigma.mpr ⟨ellIn, Finset.mem_sigma.mpr ⟨partIn, removed⟩⟩
    have usingScore (e : Edge) (he : e ∈ g.incomingEdges w) :
        g.weight e = score (g.incomingKey e) := by
      obtain ⟨edge, dest⟩ := Finset.mem_filter.mp he
      have f := facts e edge
      have eq : κ = (largeFactors g.threshold (W e.1)).card := by
        change (largeFactors g.threshold w).card = _
        rw [← dest]
        exact f.sameLargeCount
      have cPos : 0 < (g.part e.1:ℝ) := by exact_mod_cast f.sourcePartPositive
      have rPrime := (Finset.mem_filter.mp f.incomingRemoved).2.1
      have rPos : 0 < (e.2.1:ℝ) := by exact_mod_cast rPrime.pos
      unfold weight
      rw [← eq]
      dsimp [score, incomingKey]
      field_simp [κPos.ne', cPos.ne', rPos.ne']
    have perInserted (ell : ℕ) (hℓ : ell ∈ large) :
        (∑ c ∈ g.parts, ∑ r ∈ incomingPrimes c t ell, score ⟨ell,c,r⟩) ≤ (1/(κ:ℝ))*(S*U) := by
      have ellLarge := (Finset.mem_filter.mp hℓ).2
      calc
        _ = (1/(κ:ℝ))*(∑ c ∈ g.parts, (1/(c:ℝ))*
            (∑ r ∈ incomingPrimes c t ell, Real.log (r:ℝ)/(r:ℝ))) := by
          simp only [score, Finset.mul_sum]
        _ ≤ (1/(κ:ℝ))*(∑ c ∈ g.parts, (1/(c:ℝ))*U) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Finset.sum_le_sum
          intro c hc
          exact mul_le_mul_of_nonneg_left
            (reverse c t ell (allowed c hc).1 tPos (Finset.mem_filter.mp hc).2.2 ellLarge) (by positivity)
        _ = (1/(κ:ℝ))*((∑ c ∈ g.parts, (1/(c:ℝ)))*U) := by rw [Finset.sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right mass uNonneg) (by positivity)
    calc
      _ = ∑ k ∈ (g.incomingEdges w).image g.incomingKey, score k := by
        rw [Finset.sum_image (incomingKey_injective facts)]
        exact Finset.sum_congr rfl usingScore
      _ ≤ ∑ k ∈ possible, score k :=
        Finset.sum_le_sum_of_subset_of_nonneg image (fun k _ _ => by
          dsimp [score]
          have := Real.log_natCast_nonneg k.2.2
          positivity)
      _ = ∑ ell ∈ large, ∑ c ∈ g.parts, ∑ r ∈ incomingPrimes c t ell, score ⟨ell,c,r⟩ := by
        simp only [possible, Finset.sum_sigma]
      _ ≤ ∑ _ ∈ large, (1/(κ:ℝ))*(S*U) := Finset.sum_le_sum perInserted
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        change (κ:ℝ)*((1/(κ:ℝ))*(S*U)) = _
        field_simp [κPos.ne']
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty]
    exact mul_nonneg sNonneg uNonneg

/-- A good source sends the required weight after accounting for one protected prime. -/
theorem outgoing_weight_ge (g : ExchangeGraph)
    (primes : ∀ p ∈ g.support, p.Prime) (pIn : g.firstTarget ∈ g.support)
    (qIn : g.secondTarget ∈ g.support) (order : g.firstTarget < g.secondTarget)
    {ε : ℝ} (εNonneg : 0 ≤ ε)
    (window : ∀ j ∈ g.sources, ∀ r ∈ g.removals j, ∀ t ∈ g.targets,
      1/(4*(t:ℝ))-ε/2 ≤ ((admissibleInserted (g.mask j r) (g.part j) r t).card:ℝ)*
        (Real.log (r:ℝ)/((g.part j:ℝ)*(r:ℝ))))
    {j : ℕ} (hj : j ∈ g.sources) :
    (3/16)*((1:ℝ)/(g.firstTarget:ℝ)+1/(g.secondTarget:ℝ))-ε ≤
      ∑ a ∈ g.choices j, g.weight ⟨j,a⟩ := by
  classical
  let κ := (largeFactors g.threshold (W j)).card
  let m := (g.removals j).card
  let A : ℝ := (1/4)*((1:ℝ)/(g.firstTarget:ℝ)+1/(g.secondTarget:ℝ))
  let ratio : ℝ := (m:ℝ)/(κ:ℝ)
  have APos : 0 ≤ A := by unfold A; positivity
  obtain ⟨after, _, full, good⟩ := mem_sources.mp hj
  have enough : 4 ≤ κ := good.2.2
  have κPos : 0 < (κ:ℝ) := by exact_mod_cast (show 0 < κ by omega)
  have cPos : 0 < (g.part j:ℝ) := by
    exact_mod_cast (target_part_factorization (W_pos (Nat.zero_lt_of_lt after)) full).1
  have pPos : 0 < (g.firstTarget:ℝ) := by exact_mod_cast (primes _ pIn).pos
  have qPos : 0 < (g.secondTarget:ℝ) := by exact_mod_cast (primes _ qIn).pos
  have ratioLower : (3/4:ℝ) ≤ ratio := by
    have le : 3*κ ≤ 4*m := eligible_removed_count enough
    have real : 3*(κ:ℝ) ≤ 4*(m:ℝ) := by exact_mod_cast le
    exact (le_div_iff₀ κPos).mpr (by linarith)
  have ratioUpper : ratio ≤ 1 := by
    have le : m ≤ κ := Finset.card_le_card (Finset.erase_subset _ _)
    exact (div_le_iff₀ κPos).mpr (by simpa using (show (m:ℝ) ≤ (κ:ℝ) by exact_mod_cast le))
  have perTarget (r : ℕ) (hr : r ∈ g.removals j) (t : ℕ) (ht : t ∈ g.targets) :
      (1/(κ:ℝ))*(1/(4*(t:ℝ))-ε/2) ≤
        ∑ ell ∈ admissibleInserted (g.mask j r) (g.part j) r t, g.weight ⟨j,r,t,ell⟩ := by
    let inserted := admissibleInserted (g.mask j r) (g.part j) r t
    have prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_erase.mp hr).2).1
    have rPos : 0 < (r:ℝ) := by exact_mod_cast prime.pos
    calc
      _ ≤ (1/(κ:ℝ))*((inserted.card:ℝ)*(Real.log (r:ℝ)/((g.part j:ℝ)*(r:ℝ)))) :=
        mul_le_mul_of_nonneg_left (window j hj r hr t ht) (by positivity)
      _ = _ := by
        change _ = ∑ _ ∈ inserted, Real.log (r:ℝ)/((g.part j:ℝ)*(r:ℝ)*(κ:ℝ))
        rw [Finset.sum_const, nsmul_eq_mul]
        field_simp [κPos.ne', cPos.ne', rPos.ne']
  have perRemoved (r : ℕ) (hr : r ∈ g.removals j) :
      (1/(κ:ℝ))*(A-ε) ≤
        ∑ t ∈ g.targets, ∑ ell ∈ admissibleInserted (g.mask j r) (g.part j) r t,
          g.weight ⟨j,r,t,ell⟩ := by
    have first : g.firstTarget ∈ g.targets := Finset.mem_insert_self _ _
    have second : g.secondTarget ∈ g.targets := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have outside : g.firstTarget ∉ ({g.secondTarget} : Finset ℕ) :=
      fun h => order.ne (Finset.mem_singleton.mp h)
    rw [targets, Finset.sum_insert outside, Finset.sum_singleton]
    have both := add_le_add (perTarget r hr _ first) (perTarget r hr _ second)
    refine le_trans ?_ both
    apply le_of_eq
    dsimp [A]
    field_simp [κPos.ne', pPos.ne', qPos.ne']
    ring
  have lowerSum : ratio*(A-ε) ≤ ∑ a ∈ g.choices j, g.weight ⟨j,a⟩ := by
    rw [choices, Finset.sum_sigma]
    simp only [Finset.sum_sigma]
    calc
      _ = ∑ _ ∈ g.removals j, (1/(κ:ℝ))*(A-ε) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        change (m:ℝ)/(κ:ℝ)*(A-ε) = (m:ℝ)*((1/(κ:ℝ))*(A-ε))
        ring
      _ ≤ _ := Finset.sum_le_sum perRemoved
  calc
    _ = (3/4)*A-ε := by dsimp [A]; ring
    _ ≤ ratio*A-ratio*ε := sub_le_sub (mul_le_mul_of_nonneg_right ratioLower APos)
      (by simpa using mul_le_mul_of_nonneg_right ratioUpper εNonneg)
    _ = ratio*(A-ε) := by ring
    _ ≤ _ := lowerSum

end ExchangeGraph
end EnotsWolleyPrimeRuns

#print axioms EnotsWolleyPrimeRuns.ExchangeGraph.protected_of_after_anchor
#print axioms EnotsWolleyPrimeRuns.ExchangeGraph.facts_of_edge
#print axioms EnotsWolleyPrimeRuns.ExchangeGraph.total_weight_by_destinations
#print axioms EnotsWolleyPrimeRuns.ExchangeGraph.incoming_weight_le
#print axioms EnotsWolleyPrimeRuns.ExchangeGraph.outgoing_weight_ge
