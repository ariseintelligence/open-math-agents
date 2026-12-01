import PrimeExceptions

namespace EnotsWolleyExceptions

open Filter
open scoped BigOperators

/-- The cutoff used for large prime factors in the exceptional-count estimate. -/
noncomputable def largePrimeThreshold (X : ℕ) : ℕ := ⌊(Real.log (X:ℝ))^3⌋₊

open Classical in
/-- The fourth-moment estimate makes values with at most three large prime factors negligible. -/
theorem few_large_prime_factors_eventually_le :
    ∀ᶠ X : ℕ in atTop,
      (((Finset.range X).filter fun k =>
        (EnotsWolleyExchange.largeFactors (largePrimeThreshold X) (k+1)).card ≤ 3).card:ℝ) ≤
      7680*(X:ℝ)/(Real.log (Real.log (X:ℝ)))^2 := by
  obtain ⟨C, hC, interval⟩ := EnotsWolleyCofactors.prime_interval_reciprocal_error_bound
  let A := C+|Real.log 16|+|Real.log 12|+|Real.log (Real.log 2)|+1
  have tNat : Tendsto (fun X : ℕ => (X:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have tLog : Tendsto (fun X : ℕ => Real.log (X:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tNat
  have tDouble : Tendsto (fun X : ℕ => Real.log (Real.log (X:ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp tLog
  have tRoot : Tendsto (fun X : ℕ => (X:ℝ)^(1/16:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (show 0 < (1/16:ℝ) by norm_num)).comp tNat
  filter_upwards [eventually_ge_atTop (2:ℕ), tendsto_atTop.1 tLog (2:ℝ),
    tendsto_atTop.1 tDouble (max 12 (4*A)), tendsto_atTop.1 tRoot (2:ℝ)]
    with X big logBig doubleBig rootBig
  let x : ℝ := X
  let L := Real.log (Real.log x)
  let q := x^(1/16:ℝ)
  let y := largePrimeThreshold X
  let z := ⌊x^(1/8:ℝ)⌋₊
  let test := (Finset.Ioc y z).filter Nat.Prime
  let μ := ∑ p ∈ test, 1/(p:ℝ)
  have xOne : 1 ≤ x := by dsimp [x]; exact_mod_cast (show 1 ≤ X by omega)
  have xPos : 0 < x := by linarith
  have logPos : 0 < Real.log x := by change 0 < Real.log (X:ℝ); linarith
  have LBig : 12 ≤ L := (le_max_left _ _).trans doubleBig
  have LPos : 0 < L := by linarith
  have largeA : 4*A ≤ L := (le_max_right _ _).trans doubleBig
  have constLower : C+Real.log 16+Real.log 12 ≤ L/4 := by
    dsimp [A] at largeA
    linarith [le_abs_self (Real.log 16), le_abs_self (Real.log 12),
      abs_nonneg (Real.log (Real.log 2))]
  have constUpper : C-Real.log (Real.log 2) ≤ L := by
    dsimp [A] at largeA
    linarith [neg_abs_le (Real.log (Real.log 2)), abs_nonneg (Real.log 16),
      abs_nonneg (Real.log 12)]
  have yTwo : 2 ≤ y := by
    apply Nat.le_floor
    exact (by norm_num : (2:ℝ) ≤ 2^3).trans
      (pow_le_pow_left₀ (by norm_num : 0 ≤ (2:ℝ)) logBig 3)
  have yTwoReal : 2 ≤ (y:ℝ) := by exact_mod_cast yTwo
  have yOne : 1 < (y:ℝ) := by linarith
  have yPos : 0 < (y:ℝ) := by linarith
  have yUpper : Real.log (Real.log (y:ℝ)) ≤ L/4+Real.log 12 := by
    have logY : Real.log (y:ℝ) ≤ 3*L := by
      calc
        _ ≤ Real.log ((Real.log x)^3) :=
          Real.log_le_log yPos (Nat.floor_le (by positivity))
        _ = _ := by rw [Real.log_pow]; norm_num [L]
    have scaledPos : 0 < L/4 := by positivity
    calc
      _ ≤ Real.log (3*L) := Real.log_le_log (Real.log_pos yOne) logY
      _ = Real.log 12+Real.log (L/4) := by
        rw [show 3*L = 12*(L/4) by ring, Real.log_mul (by norm_num) scaledPos.ne']
      _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos scaledPos]
  have qBig : 2 ≤ q := rootBig
  have qSq : q^2 = x^(1/8:ℝ) := by
    change (x^(1/16:ℝ))^2 = _
    rw [← Real.rpow_natCast, ← Real.rpow_mul xPos.le]
    norm_num
  have qLe : q ≤ (z:ℝ) := by
    have floorGap := Nat.lt_floor_add_one (x^(1/8:ℝ))
    change x^(1/8:ℝ) < (z:ℝ)+1 at floorGap
    rw [← qSq] at floorGap
    nlinarith [sq_nonneg (q-2)]
  have zOne : 1 < (z:ℝ) := by linarith
  have zPos : 0 < (z:ℝ) := by linarith
  have zLower : L-Real.log 16 ≤ Real.log (Real.log (z:ℝ)) := by
    have logZ : (Real.log x)/16 ≤ Real.log (z:ℝ) := by
      calc
        _ = Real.log q := by dsimp [q]; rw [Real.log_rpow xPos]; ring
        _ ≤ _ := Real.log_le_log (by linarith) qLe
    calc
      _ = Real.log (Real.log x/16) := (Real.log_div logPos.ne' (by norm_num)).symm
      _ ≤ _ := Real.log_le_log (by positivity) logZ
  have yz : y ≤ z := by
    by_contra! reverse
    have ry : (z:ℝ) ≤ (y:ℝ) := by exact_mod_cast reverse.le
    have logs := Real.log_le_log (Real.log_pos zOne) (Real.log_le_log zPos ry)
    linarith
  have zLe : (z:ℝ) ≤ x^(1/8:ℝ) := Nat.floor_le (by positivity)
  have zNoBigger : (z:ℝ) ≤ x := zLe.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le xOne
      (show (1/8:ℝ) ≤ 1 by norm_num))
  have zUpper : Real.log (Real.log (z:ℝ)) ≤ L :=
    Real.log_le_log (Real.log_pos zOne) (Real.log_le_log zPos zNoBigger)
  have yLower : Real.log (Real.log 2) ≤ Real.log (Real.log (y:ℝ)) :=
    Real.log_le_log (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) yTwoReal)
  have ⟨lo, hi⟩ := abs_le.mp (interval y z yTwo yz)
  change -C ≤ μ-(Real.log (Real.log (z:ℝ))-Real.log (Real.log (y:ℝ))) at lo
  change μ-(Real.log (Real.log (z:ℝ))-Real.log (Real.log (y:ℝ))) ≤ C at hi
  have μLower : L/2 ≤ μ := by linarith
  have μUpper : μ ≤ 2*L := by linarith
  have μNonneg : 0 ≤ μ := by linarith
  have μThree : (3:ℝ) ≤ μ := by linarith
  have testPrimes (p : ℕ) (hp : p ∈ test) : p.Prime ∧ y < p :=
    ⟨(Finset.mem_filter.mp hp).2, (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1⟩
  have cardLe : test.card ≤ z := by
    have sub : test ⊆ Finset.Icc 1 z := by
      intro p hp
      obtain ⟨below, above⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
      exact Finset.mem_Icc.mpr ⟨by omega, above⟩
    exact (Finset.card_le_card sub).trans (by simp)
  have cardPow : (test.card:ℝ)^4 ≤ x := by
    have cardLeReal : (test.card:ℝ) ≤ (z:ℝ) := by exact_mod_cast cardLe
    calc
      _ ≤ (x^(1/8:ℝ))^4 := pow_le_pow_left₀ (by positivity) (cardLeReal.trans zLe) 4
      _ = x^(1/2:ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul xPos.le]; norm_num
      _ ≤ x := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le xOne
          (show (1/2:ℝ) ≤ 1 by norm_num)
  let few := (Finset.range X).filter fun k => (EnotsWolleyExchange.largeFactors y (k+1)).card ≤ 3
  have bound : (few.card:ℝ)*(μ-3)^4 ≤ x*(μ+3*μ^2)+16*(test.card:ℝ)^4 :=
    few_large_factors_count_le X test testPrimes μThree
  have μMoment : μ+3*μ^2 ≤ 14*L^2 := by
    have squares := pow_le_pow_left₀ μNonneg μUpper 2
    have lSq : L ≤ L^2 := by
      nlinarith [mul_nonneg LPos.le (show 0 ≤ L-1 by linarith)]
    nlinarith only [μUpper, squares, lSq]
  have LsqOne : 1 ≤ L^2 := by
    nlinarith [mul_nonneg LPos.le (show 0 ≤ L-1 by linarith)]
  have scale : (few.card:ℝ)*(L/4)^4 ≤ 30*x*L^2 := by
    calc
      _ ≤ (few.card:ℝ)*(μ-3)^4 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (show L/4 ≤ μ-3 by linarith) 4) (by positivity)
      _ ≤ x*(μ+3*μ^2)+16*(test.card:ℝ)^4 := bound
      _ ≤ x*(14*L^2)+16*x := add_le_add (mul_le_mul_of_nonneg_left μMoment xPos.le)
        (mul_le_mul_of_nonneg_left cardPow (by norm_num))
      _ ≤ x*(14*L^2)+(16*x)*L^2 := add_le_add le_rfl (by
        simpa using mul_le_mul_of_nonneg_left LsqOne (show 0 ≤ 16*x by positivity))
      _ = _ := by ring
  change (few.card:ℝ) ≤ 7680*x/L^2
  have divisor : 0 < L^2 := by positivity
  apply (le_div_iff₀ divisor).mpr
  apply (mul_le_mul_iff_right₀ divisor).mp
  nlinarith only [scale]

/-- The three arithmetic conditions on a full value used in the prime exchange argument. -/
def GoodSource (support : Finset ℕ) (X n : ℕ) : Prop :=
  (EnotsWolleyExchange.targetPart support n:ℝ) ≤ (Real.log (Real.log (X:ℝ)))^4 ∧
    (∀ r : ℕ, r.Prime → largePrimeThreshold X < r → ¬ r^2 ∣ n) ∧
    4 ≤ (EnotsWolleyExchange.largeFactors (largePrimeThreshold X) n).card

open Classical in
/-- The integers with full target support that fail any source condition have density of order
at most the inverse square of log log X. -/
theorem exceptional_full_values_eventually_le (support : Finset ℕ)
    (primes : ∀ p ∈ support, p.Prime) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      (((Finset.range X).filter fun k => support ⊆ (k+1).primeFactors ∧
        ¬ GoodSource support X (k+1)).card:ℝ) ≤
      C*(X:ℝ)/(Real.log (Real.log (X:ℝ)))^2 := by
  let B : ℝ := ∏ p : ↥support, (1-((p:ℕ):ℝ)^(-(1/4):ℝ))⁻¹
  have BPos : 0 < B := Finset.prod_pos fun p _ => by
    have pOne : 1 < ((p:ℕ):ℝ) := by exact_mod_cast (primes p p.property).one_lt
    exact inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg pOne (by norm_num)))
  refine ⟨B+7681, by linarith, ?_⟩
  have tNat : Tendsto (fun X : ℕ => (X:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have tLog : Tendsto (fun X : ℕ => Real.log (X:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tNat
  have tDouble : Tendsto (fun X : ℕ => Real.log (Real.log (X:ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp tLog
  filter_upwards [tendsto_atTop.1 tLog (2:ℝ), tendsto_atTop.1 tDouble (1:ℝ),
    few_large_prime_factors_eventually_le] with X logBig doubleBig fewBound
  let x : ℝ := X
  let L := Real.log (Real.log x)
  let y := largePrimeThreshold X
  let huge := (Finset.range X).filter fun k => support ⊆ (k+1).primeFactors ∧
    L^4 < (EnotsWolleyExchange.targetPart support (k+1):ℝ)
  let square := (Finset.range X).filter fun k => ∃ r : ℕ, y < r ∧ r^2 ∣ k+1
  let few := (Finset.range X).filter fun k => (EnotsWolleyExchange.largeFactors y (k+1)).card ≤ 3
  let bad := (Finset.range X).filter fun k => support ⊆ (k+1).primeFactors ∧
    ¬ GoodSource support X (k+1)
  have LOne : 1 ≤ L := doubleBig
  have LPos : 0 < L := by linarith
  have included : bad ⊆ (huge ∪ square) ∪ few := by
    intro k hk
    obtain ⟨kMem, covered, notGood⟩ := Finset.mem_filter.mp hk
    by_cases partOk : (EnotsWolleyExchange.targetPart support (k+1):ℝ) ≤ L^4
    · by_cases repeated : ∃ r : ℕ, y < r ∧ r^2 ∣ k+1
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨kMem, repeated⟩))
      · have tooFew : (EnotsWolleyExchange.largeFactors y (k+1)).card ≤ 3 := by
          by_contra! enough
          refine notGood ⟨partOk, fun r _ high div => repeated ⟨r, high, div⟩, ?_⟩
          change 4 ≤ (EnotsWolleyExchange.largeFactors y (k+1)).card
          omega
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨kMem, tooFew⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨kMem, covered, lt_of_not_ge partOk⟩))
  have count : bad.card ≤ huge.card+square.card+few.card :=
    (Finset.card_le_card included).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hugeBound : (huge.card:ℝ) ≤ B*x/L^2 := by
    have first : (huge.card:ℝ) ≤ x*(L^4)^(-(3/4):ℝ)*B :=
      large_target_part_count_le X (pow_pos LPos 4) primes
    have power : (L^4)^(-(3/4):ℝ) = 1/L^3 := by
      calc
        _ = L^((4:ℝ)*(-(3/4):ℝ)) := by rw [Real.rpow_mul LPos.le]; norm_num
        _ = L^(-((3:ℕ):ℝ)) := by norm_num
        _ = _ := by rw [Real.rpow_neg LPos.le, Real.rpow_natCast, one_div]
    have cube : L^2 ≤ L^3 := by
      calc
        _ = L^2*1 := by ring
        _ ≤ L^2*L := mul_le_mul_of_nonneg_left LOne (sq_nonneg L)
        _ = _ := by ring
    calc
      _ ≤ x*(L^4)^(-(3/4):ℝ)*B := first
      _ = B*x/L^3 := by rw [power]; ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) cube
  have sqBound : (square.card:ℝ) ≤ x/L^2 := by
    have logTwo : 2 ≤ Real.log x := logBig
    have logXPos : 0 < Real.log x := by linarith
    have floorGap := Nat.lt_floor_add_one ((Real.log x)^3)
    change (Real.log x)^3 < (y:ℝ)+1 at floorGap
    have sqFour : (4:ℝ) ≤ (Real.log x)^2 := by
      have h := pow_le_pow_left₀ (by norm_num : 0 ≤ (2:ℝ)) logTwo 2
      norm_num at h
      exact h
    have cubeLarge := mul_le_mul_of_nonneg_left logTwo (sq_nonneg (Real.log x))
    have sqFloor : (Real.log x)^2 ≤ (y:ℝ) := by nlinarith only [floorGap, sqFour, cubeLarge]
    have LLeLog : L ≤ Real.log x := by
      have upper := Real.log_le_sub_one_of_pos logXPos
      change L ≤ Real.log x - 1 at upper
      linarith
    have floorLarge : L^2 ≤ (y:ℝ) := (pow_le_pow_left₀ LPos.le LLeLog 2).trans sqFloor
    have yPos : 0 < y := by exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < L^2) floorLarge)
    exact (repeated_large_square_count_le X yPos).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) floorLarge)
  change (bad.card:ℝ) ≤ (B+7681)*x/L^2
  calc
    _ ≤ (huge.card:ℝ)+(square.card:ℝ)+(few.card:ℝ) := by exact_mod_cast count
    _ ≤ B*x/L^2+x/L^2+7680*x/L^2 := add_le_add (add_le_add hugeBound sqBound) fewBound
    _ = _ := by ring

end EnotsWolleyExceptions

#print axioms EnotsWolleyExceptions.few_large_prime_factors_eventually_le
#print axioms EnotsWolleyExceptions.exceptional_full_values_eventually_le
