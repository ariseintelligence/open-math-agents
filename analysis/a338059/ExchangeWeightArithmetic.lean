import PrimeWindowEstimates
import ExceptionAsymptotics

namespace EnotsWolleyExchange

open Filter Asymptotics
open scoped BigOperators Topology

/-- Reciprocal sum of values with exact target support. -/
theorem target_parts_reciprocal_sum_le (X : ℕ) {support values : Finset ℕ}
    (primes : ∀ t ∈ support, t.Prime)
    (valid : ∀ c ∈ values, 0 < c ∧ c ≤ X ∧ c.primeFactors = support) :
    (∑ c ∈ values, (1:ℝ)/(c:ℝ)) ≤ ∏ t ∈ support, (1:ℝ)/((t:ℝ)-1) := by
  classical
  let d := support.prod id
  let reduced := values.image (fun c => c/d)
  have dPos : 0 < d := Finset.prod_pos fun t ht => (primes t ht).pos
  have dPosReal : 0 < (d:ℝ) := by exact_mod_cast dPos
  have factor (c : ℕ) (hc : c ∈ values) : d*(c/d) = c := by
    have dvd : d ∣ c := by
      unfold d
      rw [← (valid c hc).2.2]
      exact Nat.prod_primeFactors_dvd c
    simpa only [Nat.mul_comm] using Nat.div_mul_cancel dvd
  have positive (c : ℕ) (hc : c ∈ values) : 0 < c/d :=
    Nat.pos_of_ne_zero (fun eq => (valid c hc).1.ne' (by simpa [eq] using (factor c hc).symm))
  have injective : Set.InjOn (fun c : ℕ => c/d) (↑values : Set ℕ) := by
    intro c hc e he eq
    exact (factor c hc).symm.trans ((congrArg (d*·) eq).trans (factor e he))
  have inside (v : ℕ) (hv : v ∈ reduced) : 0 < v ∧ v ≤ X ∧ v.primeFactors ⊆ support := by
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hv
    have eq := Nat.primeFactors_mul dPos.ne' (positive c hc).ne'
    rw [factor c hc, (valid c hc).2.2] at eq
    refine ⟨positive c hc, (Nat.div_le_self _ _).trans (valid c hc).2.1, ?_⟩
    intro t ht
    rw [eq]
    exact Finset.mem_union_right _ ht
  have euler : (∑ v ∈ reduced, (1:ℝ)/(v:ℝ)) ≤
      ∏ t : ↥support, (1-1/((t:ℕ):ℝ))⁻¹ := by
    have bound := EnotsWolleyCofactors.sum_supported_reciprocal_powers_le X
      (α := -1) (by norm_num) primes inside
    have expInv (x : ℕ) : (x:ℝ)^(-1:ℝ) = 1/(x:ℝ) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_one, one_div]
    simpa only [expInv] using bound
  have scaled :
      (1/(d:ℝ))*(∏ t : ↥support, (1-1/((t:ℕ):ℝ))⁻¹) =
        ∏ t ∈ support, (1:ℝ)/((t:ℝ)-1) := by
    have rewrite :
        (∏ t : ↥support, (1-1/((t:ℕ):ℝ))⁻¹) =
          ∏ t ∈ support, (1-1/(t:ℝ))⁻¹ :=
      (Finset.prod_subtype support (fun _ => Iff.rfl) (fun t => (1-1/(t:ℝ))⁻¹)).symm
    rw [rewrite, show (d:ℝ) = ∏ t ∈ support, (t:ℝ) by simp [d, Nat.cast_prod]]
    simp only [one_div]
    rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro t ht
    have tOne : 1 < (t:ℝ) := by exact_mod_cast (primes t ht).one_lt
    have tPos : 0 < (t:ℝ) := by linarith
    have other : 0 < (t:ℝ)-1 := by linarith
    field_simp [tPos.ne', other.ne']
  calc
    _ = (1/(d:ℝ))*(∑ v ∈ reduced, (1:ℝ)/(v:ℝ)) := by
      dsimp only [reduced]
      rw [Finset.mul_sum, Finset.sum_image injective]
      apply Finset.sum_congr rfl
      intro c hc
      have eq : (c:ℝ) = (d:ℝ)*((c/d:ℕ):ℝ) := by exact_mod_cast (factor c hc).symm
      rw [eq]
      ring
    _ ≤ (1/(d:ℝ))*(∏ t : ↥support, (1-1/((t:ℕ):ℝ))⁻¹) :=
      mul_le_mul_of_nonneg_left euler (by positivity)
    _ = _ := scaled

/-- The upper endpoint of an exchange interval before excluding the mask. -/
noncomputable def exchangeCeiling (c r t : ℕ) : ℝ := (c:ℝ)*(r:ℝ)/(t:ℝ)

/-- The prime choices for one removed prime and one target. -/
noncomputable def admissibleInserted (E c r t : ℕ) : Finset ℕ :=
  (primesInOpenInterval (3*exchangeCeiling c r t/4) (exchangeCeiling c r t)).filter
    (fun ell => ¬ ell ∣ E)

/-- The window for the removed prime reconstructed from an incoming exchange. -/
noncomputable def incomingPrimes (c t ell : ℕ) : Finset ℕ :=
  let a := (t:ℝ)*(ell:ℝ)/(c:ℝ)
  primesInOpenInterval a (4*a/3)

/-- The weighted reverse interval is uniformly bounded at large record scales. -/
theorem reverse_window_weight_eventually_le
    (pnt : Tendsto (fun x : ℝ => Chebyshev.theta x/x) atTop (𝓝 1))
    {ε : ℝ} (εPos : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ c t ell : ℕ, 0 < c → 0 < t →
      (c:ℝ) ≤ (Real.log (Real.log (X:ℝ)))^4 →
      EnotsWolleyExceptions.largePrimeThreshold X < ell →
      (∑ r ∈ incomingPrimes c t ell, Real.log (r:ℝ)/(r:ℝ)) ≤ Real.log (4/3)+ε := by
  obtain ⟨M, MPos, bound⟩ := incoming_prime_interval_weight pnt εPos
  have tNat : Tendsto (fun X : ℕ => (X:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have tLog := Real.tendsto_log_atTop.comp tNat
  have tDouble := Real.tendsto_log_atTop.comp tLog
  filter_upwards [tendsto_atTop.1 tLog (max 2 (16*M)), tendsto_atTop.1 tDouble (1:ℝ)]
    with X big loglogBig
  intro c t ell cPos tPos cLe ellBig
  let u := Real.log (X:ℝ)
  let L := Real.log u
  have uPos : 0 < u := by have h : 2 ≤ u := (le_max_left _ _).trans big; linarith
  have lPos : 0 < L := by change 1 ≤ L at loglogBig; linarith
  have upper : L ≤ 2*Real.sqrt u := by
    have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos_of_pos uPos)
    rw [Real.log_sqrt uPos.le] at h
    change L/2 ≤ Real.sqrt u - 1 at h
    linarith
  have cBound : (c:ℝ) ≤ 16*u^2 := by
    calc
      _ ≤ L^4 := cLe
      _ ≤ (2*Real.sqrt u)^4 := pow_le_pow_left₀ lPos.le upper 4
      _ = _ := by rw [mul_pow, show (Real.sqrt u)^4 = ((Real.sqrt u)^2)^2 by ring,
        Real.sq_sqrt uPos.le]
                  norm_num
  have ellBound : u^3 < (ell:ℝ) := by
    have h := Nat.lt_floor_add_one (u^3)
    exact h.trans_le (by exact_mod_cast ellBig)
  have scale : 16*M ≤ u := (le_max_right _ _).trans big
  have base : M ≤ (t:ℝ)*(ell:ℝ)/(c:ℝ) := by
    apply (le_div_iff₀ (by exact_mod_cast cPos)).mpr
    calc
      _ ≤ M*(16*u^2) := mul_le_mul_of_nonneg_left cBound MPos.le
      _ ≤ u^3 := by
        have h := mul_le_mul_of_nonneg_right scale (sq_nonneg u)
        nlinarith only [h]
      _ ≤ (ell:ℝ) := ellBound.le
      _ ≤ _ := by
        have tOne : 1 ≤ (t:ℝ) := by exact_mod_cast tPos
        simpa only [one_mul] using mul_le_mul_of_nonneg_right tOne (Nat.cast_nonneg ell)
  exact bound _ base

/-- After removing the mask primes, each choice of target and removed prime still supplies
its required share of outgoing weight. -/
theorem outgoing_window_weight_eventually_ge
    (pnt : Tendsto (fun x : ℝ => Chebyshev.theta x/x) atTop (𝓝 1))
    {D ε : ℝ} (DNonneg : 0 ≤ D) (εPos : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ c r t E : ℕ, 0 < t → 2*t ≤ c → 0 < E →
      EnotsWolleyExceptions.largePrimeThreshold X < r → r ≤ X →
      (c:ℝ) ≤ (Real.log (Real.log (X:ℝ)))^4 →
      (E.primeFactors.card:ℝ) ≤ D*Real.log (X:ℝ) →
      1/(4*(t:ℝ))-ε ≤
        ((admissibleInserted E c r t).card:ℝ)*(Real.log (r:ℝ)/((c:ℝ)*(r:ℝ))) := by
  classical
  let δ := min (1/8:ℝ) (ε/8)
  have δPos : 0 < δ := lt_min (by norm_num) (by positivity)
  have δSmall : δ ≤ 1/8 := min_le_left _ _
  have δErr : δ ≤ ε/8 := min_le_right _ _
  obtain ⟨M, _, supply⟩ := outgoing_prime_interval_supply pnt δPos
  have little : ∀ᶠ L : ℝ in atTop, |Real.log L| ≤ (3*δ/4)*|L| :=
    ((isLittleO_iff.mp Real.isLittleO_log_id_atTop) (show 0 < 3*δ/4 by positivity)).mono (fun L h =>
      by simpa only [Real.norm_eq_abs, id_eq] using h)
  have tNat : Tendsto (fun X : ℕ => (X:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have tLog := Real.tendsto_log_atTop.comp tNat
  have tDouble := Real.tendsto_log_atTop.comp tLog
  filter_upwards [tendsto_atTop.1 tLog (max 2 (max M (2*D/ε))),
    tendsto_atTop.1 tDouble (1:ℝ), tDouble.eventually little] with X logBig doubleBig logGrowth
  intro c r t E tPos doubleTarget ePos rLarge rLe cLe mask
  let u := Real.log (X:ℝ)
  let L := Real.log u
  let b := exchangeCeiling c r t
  let w := Real.log (r:ℝ)/((c:ℝ)*(r:ℝ))
  let candidates := primesInOpenInterval (3*b/4) b
  let allowed := admissibleInserted E c r t
  let forbidden := candidates.filter (fun ell => ell ∣ E)
  have uTwo : 2 ≤ u := (le_max_left _ _).trans logBig
  have uPos : 0 < u := by linarith
  have LPos : 0 < L := by change 1 ≤ L at doubleBig; linarith
  have tReal : 0 < (t:ℝ) := by exact_mod_cast tPos
  have tOne : 1 ≤ (t:ℝ) := by exact_mod_cast tPos
  have cTwo : 2*(t:ℝ) ≤ (c:ℝ) := by exact_mod_cast doubleTarget
  have cOne : 1 ≤ (c:ℝ) := by linarith
  have cPos : 0 < (c:ℝ) := by linarith
  have rCube : u^3 < (r:ℝ) := (Nat.lt_floor_add_one (u^3)).trans_le (by exact_mod_cast rLarge)
  have rPos : 0 < (r:ℝ) := (by positivity : 0 < u^3).trans rCube
  have crPos : 0 < (c:ℝ)*(r:ℝ) := mul_pos cPos rPos
  have rLog : 3*L ≤ Real.log (r:ℝ) := by
    have h := Real.log_le_log (pow_pos uPos 3) rCube.le
    rw [Real.log_pow] at h
    norm_num at h
    exact h
  have rLogPos : 0 < Real.log (r:ℝ) := by linarith
  have bLarge : M ≤ b := by
    have umax : M ≤ u := (le_max_left _ _).trans ((le_max_right _ _).trans logBig)
    have uCubed : u ≤ u^3 := by
      have square : 1 ≤ u^2 := by nlinarith [sq_nonneg (u-2)]
      nlinarith only [mul_le_mul_of_nonneg_right square uPos.le]
    have twoR : 2*(r:ℝ) ≤ b := by
      apply (le_div_iff₀ tReal).mpr
      nlinarith only [mul_le_mul_of_nonneg_right cTwo rPos.le]
    exact umax.trans (uCubed.trans (rCube.le.trans (by linarith)))
  have logB : Real.log b ≤ (1+δ)*Real.log (r:ℝ) := by
    have cShare : (c:ℝ)/(t:ℝ) ≤ (c:ℝ) := by
      apply (div_le_iff₀ tReal).mpr
      simpa only [mul_one] using mul_le_mul_of_nonneg_left tOne cPos.le
    have sharePos : 0 < (c:ℝ)/(t:ℝ) := div_pos cPos tReal
    have logShare : Real.log ((c:ℝ)/(t:ℝ)) ≤ 4*Real.log L := by
      calc
        _ ≤ Real.log (c:ℝ) := Real.log_le_log sharePos cShare
        _ ≤ Real.log (L^4) := Real.log_le_log cPos cLe
        _ = _ := by rw [Real.log_pow]; norm_num
    change |Real.log L| ≤ (3*δ/4)*|L| at logGrowth
    rw [abs_of_pos LPos] at logGrowth
    have small : 4*Real.log L ≤ 3*δ*L := by linarith [le_abs_self (Real.log L)]
    have eq : b = ((c:ℝ)/(t:ℝ))*(r:ℝ) := by dsimp [b, exchangeCeiling]; ring
    rw [eq, Real.log_mul sharePos.ne' rPos.ne']
    nlinarith only [logShare, small, mul_le_mul_of_nonneg_left rLog δPos.le]
  have raw : (1/4-δ)*b ≤ (candidates.card:ℝ)*((1+δ)*Real.log (r:ℝ)) :=
    (supply b bLarge).trans (mul_le_mul_of_nonneg_left logB (by positivity))
  have scaled : (1/4-δ)/((t:ℝ)*(1+δ)) ≤ (candidates.card:ℝ)*w := by
    apply (div_le_iff₀ (by positivity : 0 < (t:ℝ)*(1+δ))).mpr
    apply (mul_le_mul_iff_left₀ crPos).mp
    have bEq : b*(t:ℝ) = (c:ℝ)*(r:ℝ) := div_mul_cancel₀ _ tReal.ne'
    have step := mul_le_mul_of_nonneg_right raw tReal.le
    rw [mul_assoc (1/4-δ) b (t:ℝ), bEq] at step
    have eq : (candidates.card:ℝ)*w*((t:ℝ)*(1+δ))*((c:ℝ)*(r:ℝ)) =
        (candidates.card:ℝ)*((1+δ)*Real.log (r:ℝ))*(t:ℝ) := by
      dsimp [w]
      field_simp [cPos.ne', rPos.ne']

    rw [eq]
    exact step
  have supplyWeighted : 1/(4*(t:ℝ))-ε/2 ≤ (candidates.card:ℝ)*w := by
    have first :
        1/(4*(t:ℝ))-ε/2 ≤ (1/4-2*δ)/(t:ℝ) := by
      apply (le_div_iff₀ tReal).mpr
      have four : (1/(4*(t:ℝ)))*(t:ℝ) = 1/4 := by field_simp [tReal.ne']
      rw [sub_mul, four]
      have mono := mul_le_mul_of_nonneg_left tOne (show 0 ≤ ε/2 by positivity)
      nlinarith only [δErr, εPos, mono]
    have next : 1/4-2*δ ≤ (1/4-δ)/(1+δ) := by
      apply (le_div_iff₀ (by positivity : 0 < 1+δ)).mpr
      nlinarith only [δPos, sq_nonneg δ]
    calc
      _ ≤ (1/4-2*δ)/(t:ℝ) := first
      _ ≤ ((1/4-δ)/(1+δ))/(t:ℝ) := div_le_div_of_nonneg_right next tReal.le
      _ = (1/4-δ)/((t:ℝ)*(1+δ)) := by
        have pos : 0 < 1+δ := by positivity
        field_simp [tReal.ne', pos.ne']
      _ ≤ _ := scaled
  have maskCount : forbidden.card ≤ E.primeFactors.card := by
    apply Finset.card_le_card
    intro ell hel
    obtain ⟨h, divides⟩ := Finset.mem_filter.mp hel
    have prime := (Finset.mem_filter.mp h).2.1
    exact Nat.mem_primeFactors.mpr ⟨prime, divides, ePos.ne'⟩
  have losses : (forbidden.card:ℝ)*w ≤ ε/2 := by
    have maskReal : (forbidden.card:ℝ) ≤ D*u :=
      (show (forbidden.card:ℝ) ≤ (E.primeFactors.card:ℝ) by exact_mod_cast maskCount).trans mask
    have rLogLe : Real.log (r:ℝ) ≤ u := Real.log_le_log rPos (by exact_mod_cast rLe)
    have den : u^3 ≤ (c:ℝ)*(r:ℝ) := rCube.le.trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right cOne rPos.le)
    have weightLe : w ≤ u/u^3 := by
      exact (div_le_div_of_nonneg_right rLogLe crPos.le).trans
        (div_le_div_of_nonneg_left uPos.le (by positivity) den)
    calc
      _ ≤ (D*u)*(u/u^3) := mul_le_mul maskReal weightLe (by dsimp [w]; positivity) (by positivity)
      _ = D/u := by field_simp [uPos.ne']
      _ ≤ ε/2 := by
        apply (div_le_iff₀ uPos).mpr
        have limit : 2*D/ε ≤ u := (le_max_right _ _).trans ((le_max_right _ _).trans logBig)
        have balanced := (div_le_iff₀ εPos).mp limit
        nlinarith only [balanced]
  have count : (forbidden.card:ℝ)+(allowed.card:ℝ) = (candidates.card:ℝ) := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := candidates) (fun ell => ell ∣ E))
  have split := congrArg (fun x : ℝ => x*w) count
  rw [add_mul] at split
  change 1/(4*(t:ℝ))-ε ≤ (allowed.card:ℝ)*w
  linarith only [supplyWeighted, losses, split]

theorem mem_admissibleInserted {E c r t ell : ℕ} (tPos : 0 < t) :
    ell ∈ admissibleInserted E c r t ↔
      ell.Prime ∧ 3*(c*r) < 4*(t*ell) ∧ t*ell < c*r ∧ ¬ ell ∣ E := by
  let b := exchangeCeiling c r t
  have bNonneg : 0 ≤ b := by dsimp [b, exchangeCeiling]; positivity
  have lowNonneg : 0 ≤ 3*b/4 := by positivity
  have tReal : 0 < (t:ℝ) := by exact_mod_cast tPos
  have scale : 0 < 4*(t:ℝ) := by positivity
  have left : (3*b/4)*(4*(t:ℝ)) = 3*((c:ℝ)*(r:ℝ)) := by
    dsimp [b, exchangeCeiling]
    field_simp [tReal.ne']
  have right : (ell:ℝ)*(4*(t:ℝ)) = 4*((t:ℝ)*(ell:ℝ)) := by ring
  have low : 3*b/4 < (ell:ℝ) ↔ 3*(c*r) < 4*(t*ell) := by
    rw [← mul_lt_mul_iff_left₀ scale, left, right]
    norm_cast
  have high : (ell:ℝ) < b ↔ t*ell < c*r := by
    change (ell:ℝ) < (c:ℝ)*(r:ℝ)/(t:ℝ) ↔ _
    rw [lt_div_iff₀ tReal, mul_comm (ell:ℝ) (t:ℝ)]
    norm_cast
  rw [admissibleInserted, Finset.mem_filter, mem_primesInOpenInterval lowNonneg bNonneg, low, high]
  tauto

theorem mem_incomingPrimes_of_exchange {c r t ell : ℕ} (cPos : 0 < c) (rPrime : r.Prime)
    (low : 3*(c*r) < 4*(t*ell)) (high : t*ell < c*r) :
    r ∈ incomingPrimes c t ell := by
  let a := (t:ℝ)*(ell:ℝ)/(c:ℝ)
  have aNonneg : 0 ≤ a := by positivity
  obtain ⟨lo, hi⟩ := incoming_removed_interval cPos low high
  have eq : 4*a/3 = (4*(t:ℝ)*(ell:ℝ))/(3*(c:ℝ)) := by
    have pos : 0 < (c:ℝ) := by exact_mod_cast cPos
    dsimp [a]
    field_simp [pos.ne']
  change r ∈ primesInOpenInterval a (4*a/3)
  exact (mem_primesInOpenInterval aNonneg (by positivity)).mpr ⟨rPrime, lo, by rwa [eq]⟩

end EnotsWolleyExchange

#print axioms EnotsWolleyExchange.target_parts_reciprocal_sum_le
#print axioms EnotsWolleyExchange.reverse_window_weight_eventually_le
#print axioms EnotsWolleyExchange.outgoing_window_weight_eventually_ge
#print axioms EnotsWolleyExchange.mem_admissibleInserted
#print axioms EnotsWolleyExchange.mem_incomingPrimes_of_exchange
