import PrimeReciprocalBound

namespace EnotsWolleyCofactors

open scoped BigOperators

/-- For every positive exponent, the number of subsets of prime factors is bounded by that power
of the modulus up to a constant. -/
theorem prime_divisor_subsets_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → (2:ℝ)^n.primeFactors.card ≤ C*(n:ℝ)^ε := by
  let M := ⌈(2:ℝ)^ε⁻¹⌉₊
  refine ⟨(2:ℝ)^(M+1), by positivity, ?_⟩
  intro n hn
  let small := n.primeFactors.filter fun p => p ≤ M
  let large := n.primeFactors.filter fun p => ¬ p ≤ M
  have count : small.card+large.card = n.primeFactors.card :=
    Finset.card_filter_add_card_filter_not (s := n.primeFactors) (fun p => p ≤ M)
  have smallBound : small.card ≤ M+1 := by
    have sub : small ⊆ Finset.range (M+1) := fun p hp =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hp).2)
    simpa using Finset.card_le_card sub
  have smallPow : (2:ℝ)^small.card ≤ (2:ℝ)^(M+1) :=
    pow_le_pow_right₀ (by norm_num) smallBound
  have largePow : (2:ℝ)^large.card ≤ ∏ p ∈ large, (p:ℝ)^ε := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod
    · intro p hp
      norm_num
    · intro p hp
      have above : M ≤ p := (Nat.lt_of_not_ge (Finset.mem_filter.mp hp).2).le
      have realAbove : (2:ℝ)^ε⁻¹ ≤ (p:ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast above)
      have lower := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) realAbove hε.le
      rwa [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ hε.ne', Real.rpow_one] at lower
  have hprod : (large.prod id : ℕ) ∣ n :=
    (Finset.prod_dvd_prod_of_subset large n.primeFactors id (Finset.filter_subset _ _)).trans
      (Nat.prod_primeFactors_dvd n)
  have productBound : ((large.prod id : ℕ) : ℝ) ≤ (n:ℝ) := by
    exact_mod_cast (Nat.le_of_dvd hn hprod)
  have prodCast : (∏ p ∈ large, (p:ℝ)^ε) = ((large.prod id : ℕ) : ℝ)^ε := by
    rw [Real.finsetProd_rpow]
    · simp only [Nat.cast_prod, id_eq]
    · intro p hp
      positivity
  have largeBound := largePow.trans (prodCast ▸
    Real.rpow_le_rpow (by positivity) productBound hε.le)
  rw [← count, pow_add]
  exact mul_le_mul smallPow largeBound (by positivity) (by positivity)


/-- Logarithmic bound for the number of excluded primes of a positive modulus. -/
theorem prime_divisor_card_mul_log_two {n : ℕ} (hn : 0 < n) :
    (n.primeFactors.card:ℝ)*Real.log 2 ≤ Real.log (n:ℝ) := by
  have natBound : 2^n.primeFactors.card ≤ n := by
    calc
      2^n.primeFactors.card = ∏ p ∈ n.primeFactors, (2:ℕ) := by rw [Finset.prod_const]
      _ ≤ n.primeFactors.prod id := Finset.prod_le_prod' fun p hp =>
        (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  have realBound : (2:ℝ)^n.primeFactors.card ≤ (n:ℝ) := by exact_mod_cast natBound
  simpa only [Real.log_pow] using Real.log_le_log (by positivity) realBound

/-- A polynomial modulus contributes a subpower inclusion-exclusion error, uniformly in the modulus. -/
theorem polynomial_modulus_subsets_le_rpow {δ A : ℝ} (hδ : 0 < δ) (hA : 0 < A) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ) (D : ℕ), 1 ≤ X → 0 < D → (D:ℝ) ≤ A*X^k →
      (2:ℝ)^D.primeFactors.card ≤ C*X^δ := by
  let ε := δ/((k:ℝ)+1)
  have kpos : 0 < (k:ℝ)+1 := by positivity
  have epos : 0 < ε := div_pos hδ kpos
  have exponent : (k:ℝ)*ε ≤ δ := by
    have he : ((k:ℝ)+1)*ε = δ := by unfold ε; field_simp
    nlinarith
  obtain ⟨B, hB, hbound⟩ := prime_divisor_subsets_le_rpow epos
  refine ⟨B*A^ε, mul_pos hB (Real.rpow_pos_of_pos hA _), ?_⟩
  intro X D hX hD size
  have xNonneg : 0 ≤ X := (by norm_num : (0:ℝ) ≤ 1).trans hX
  calc
    (2:ℝ)^D.primeFactors.card ≤ B*(D:ℝ)^ε := hbound D hD
    _ ≤ B*(A*X^k)^ε :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) size epos.le) hB.le
    _ = (B*A^ε)*X^((k:ℝ)*ε) := by
      rw [Real.mul_rpow hA.le (by positivity), Real.rpow_mul xNonneg, Real.rpow_natCast]
      ring
    _ ≤ (B*A^ε)*X^δ :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX exponent) (by positivity)


private theorem one_sub_sum_le_product {s : Finset ℕ} {f : ℕ → ℝ}
    (nonnegative : ∀ r ∈ s, 0 ≤ f r) (bounded : ∀ r ∈ s, f r ≤ 1) :
    1 - ∑ r ∈ s, f r ≤ ∏ r ∈ s, (1-f r) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have aMem := Finset.mem_insert_self a s
    have hnon : ∀ r ∈ s, 0 ≤ f r := fun r hr => nonnegative r (Finset.mem_insert_of_mem hr)
    have hle : ∀ r ∈ s, f r ≤ 1 := fun r hr => bounded r (Finset.mem_insert_of_mem hr)
    have sumPos : 0 ≤ ∑ r ∈ s, f r := Finset.sum_nonneg hnon
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have first :
        1-(f a+∑ r ∈ s, f r) ≤ (1-f a)*(1-∑ r ∈ s, f r) := by
      nlinarith [mul_nonneg (nonnegative a aMem) sumPos]
    exact first.trans (mul_le_mul_of_nonneg_left (ih hnon hle) (sub_nonneg.mpr (bounded a aMem)))

private theorem prime_density_factor_nonneg {p : ℕ} (hp : p.Prime) :
    0 ≤ (1:ℝ)-1/(p:ℝ) := by
  have pPos : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have pOne : 1 ≤ (p:ℝ) := by exact_mod_cast hp.one_lt.le
  exact sub_nonneg.mpr ((div_le_iff₀ pPos).mpr (by simpa using pOne))

/-- Under a logarithmic size bound, primes beyond the cutoff reduce the density by at most half. -/
theorem modulus_density_ge_half_cutoff {D Y : ℕ} (dPos : 0 < D) (yGe : 2 ≤ Y)
    (height : 2*Real.log (D:ℝ) ≤ (Y:ℝ)*Real.log (Y:ℝ)) :
    (∏ p ∈ Nat.primesLE Y, ((1:ℝ)-1/(p:ℝ)))/2 ≤
      ∏ p ∈ D.primeFactors, ((1:ℝ)-1/(p:ℝ)) := by
  let small := D.primeFactors.filter (fun p => p ≤ Y)
  let large := D.primeFactors.filter (fun p => ¬ p ≤ Y)
  have smallSubset : small ⊆ Nat.primesLE Y := by
    intro p hp
    exact Nat.mem_primesLE.mpr
      ⟨(Finset.mem_filter.mp hp).2, Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1⟩
  have smallBound :
      (∏ p ∈ Nat.primesLE Y, ((1:ℝ)-1/(p:ℝ))) ≤
        ∏ p ∈ small, ((1:ℝ)-1/(p:ℝ)) := by
    apply Finset.prod_le_prod_of_subset_of_le_one smallSubset
    · intro p hp
      exact prime_density_factor_nonneg (Nat.prime_of_mem_primesLE hp)
    · intro p hp _
      have nonnegative : 0 ≤ (1:ℝ)/(p:ℝ) := by positivity
      linarith
  have bigPrime (p : ℕ) (hp : p ∈ large) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have beyond (p : ℕ) (hp : p ∈ large) : (Y:ℝ) ≤ (p:ℝ) := by
    exact_mod_cast (Nat.lt_of_not_ge (Finset.mem_filter.mp hp).2).le
  have realY : 0 < (Y:ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have logY : 0 < Real.log (Y:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  have prodPos : 0 < large.prod id := Finset.prod_pos fun p hp => (bigPrime p hp).pos
  have div : (large.prod id : ℕ) ∣ D :=
    (Finset.prod_dvd_prod_of_subset large D.primeFactors id (Finset.filter_subset _ _)).trans
      (Nat.prod_primeFactors_dvd D)
  have prodLe : ((large.prod id : ℕ):ℝ) ≤ (D:ℝ) := by
    exact_mod_cast Nat.le_of_dvd dPos div
  have logShape :
      Real.log ((large.prod id : ℕ):ℝ) = ∑ p ∈ large, Real.log (p:ℝ) := by
    have hne (p : ℕ) (hp : p ∈ large) : (p:ℝ) ≠ 0 := by
      exact_mod_cast (bigPrime p hp).ne_zero
    simpa only [Nat.cast_prod, id_eq] using (Real.log_prod hne)
  have logCount : (large.card:ℝ)*Real.log (Y:ℝ) ≤ Real.log (D:ℝ) := by
    calc
      _ = ∑ _ ∈ large, Real.log (Y:ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ large, Real.log (p:ℝ) :=
        Finset.sum_le_sum fun p hp => Real.log_le_log realY (beyond p hp)
      _ = Real.log ((large.prod id : ℕ):ℝ) := logShape.symm
      _ ≤ _ := Real.log_le_log (by exact_mod_cast prodPos) prodLe
  have scaled : (large.card:ℝ)*Real.log (Y:ℝ) ≤ ((Y:ℝ)/2)*Real.log (Y:ℝ) := by
    nlinarith [logCount, height]
  have half : (large.card:ℝ) ≤ (Y:ℝ)/2 := by
    by_contra! wrong
    exact (not_lt_of_ge scaled) (mul_lt_mul_of_pos_right wrong logY)
  have tailsum : (∑ p ∈ large, (1:ℝ)/(p:ℝ)) ≤ (1:ℝ)/2 := by
    calc
      _ ≤ ∑ _ ∈ large, (1:ℝ)/(Y:ℝ) :=
        Finset.sum_le_sum fun p hp => div_le_div_of_nonneg_left (by norm_num) realY (beyond p hp)
      _ = (large.card:ℝ)/(Y:ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      _ ≤ _ := (div_le_iff₀ realY).mpr (by linarith)
  have tailProduct : (1/2:ℝ) ≤ ∏ p ∈ large, ((1:ℝ)-1/(p:ℝ)) := by
    have h := one_sub_sum_le_product (s := large) (f := fun p => (1:ℝ)/(p:ℝ))
      (fun _ _ => by positivity)
      (fun p hp => sub_nonneg.mp (prime_density_factor_nonneg (bigPrime p hp)))
    linarith
  have allPos : 0 ≤ ∏ p ∈ Nat.primesLE Y, ((1:ℝ)-1/(p:ℝ)) :=
    Finset.prod_nonneg fun p hp => prime_density_factor_nonneg (Nat.prime_of_mem_primesLE hp)
  have smallNonneg : 0 ≤ ∏ p ∈ small, ((1:ℝ)-1/(p:ℝ)) := allPos.trans smallBound
  calc
    _ = (∏ p ∈ Nat.primesLE Y, ((1:ℝ)-1/(p:ℝ)))*(1/2) := by ring
    _ ≤ (∏ p ∈ small, ((1:ℝ)-1/(p:ℝ))) * ∏ p ∈ large, ((1:ℝ)-1/(p:ℝ)) :=
      mul_le_mul smallBound tailProduct (by norm_num) smallNonneg
    _ = _ := Finset.prod_filter_mul_prod_filter_not _ _ _


/-- The coprime density of a polynomially bounded modulus is at least a constant over log log X. -/
theorem polynomial_modulus_density_lower {A : ℝ} (hA : 0 < A) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ) (D : ℕ), 1 ≤ X →
      2 ≤ Real.log X → 2*(max 0 (Real.log A)+(k:ℝ)) ≤ Real.log (Real.log X) →
      0 < D → (D:ℝ) ≤ A*X^k →
      C / Real.log (Real.log X) ≤ ∏ p ∈ D.primeFactors, ((1:ℝ)-1/(p:ℝ)) := by
  obtain ⟨B, hB, smallBound⟩ := small_prime_density_lower
  refine ⟨B/4, by positivity, ?_⟩
  intro X D xOne xLarge xHuge dPos size
  let L := Real.log X
  let Y := ⌈L⌉₊
  let M := max 0 (Real.log A)+(k:ℝ)
  have xPos : 0 < X := (by norm_num : (0:ℝ)<1).trans_le xOne
  have lPos : 0 < L := by dsimp [L]; linarith
  have yLower : L ≤ (Y:ℝ) := Nat.le_ceil _
  have yTwo : 2 ≤ Y := by exact_mod_cast (xLarge.trans yLower)
  have yPos : 0 < (Y:ℝ) := lPos.trans_le yLower
  have logLPos : 0 < Real.log L := Real.log_pos (by dsimp [L]; linarith)
  have logYlower : Real.log L ≤ Real.log (Y:ℝ) := Real.log_le_log lPos yLower
  have logYpos : 0 < Real.log (Y:ℝ) := logLPos.trans_le logYlower
  have yUpper : (Y:ℝ) ≤ 2*L := by
    have h := Nat.ceil_lt_add_one lPos.le
    change (Y:ℝ) < L+1 at h
    change 2 ≤ L at xLarge
    linarith
  have logYupper : Real.log (Y:ℝ) ≤ 2*Real.log L := by
    have h := Real.log_le_log yPos yUpper
    rw [Real.log_mul (by norm_num : (2:ℝ)≠0) lPos.ne'] at h
    have lower := Real.log_le_log (by norm_num : (0:ℝ)<2) xLarge
    change Real.log 2 ≤ Real.log L at lower
    linarith
  have logD : Real.log (D:ℝ) ≤ Real.log A+(k:ℝ)*L := by
    have tmp := Real.log_le_log (by exact_mod_cast dPos : (0:ℝ)<(D:ℝ)) size
    rwa [Real.log_mul hA.ne' (pow_ne_zero _ xPos.ne'), Real.log_pow] at tmp
  have lowerM : Real.log A ≤ (max 0 (Real.log A))*L := by
    have cPos : 0 ≤ max 0 (Real.log A) := le_max_left _ _
    have cLe : Real.log A ≤ max 0 (Real.log A) := le_max_right _ _
    change 2 ≤ L at xLarge
    nlinarith [mul_nonneg cPos (show 0 ≤ L-1 by linarith)]
  have logDM : Real.log (D:ℝ) ≤ M*L := by dsimp [M]; nlinarith [logD, lowerM]
  have cutoff : 2*Real.log (D:ℝ) ≤ (Y:ℝ)*Real.log (Y:ℝ) := by
    calc
      _ ≤ (2*M)*L := by linarith [logDM]
      _ ≤ Real.log L*L := mul_le_mul_of_nonneg_right xHuge lPos.le
      _ ≤ Real.log (Y:ℝ)*(Y:ℝ) := mul_le_mul logYlower yLower lPos.le logYpos.le
      _ = _ := mul_comm _ _
  change (B/4)/Real.log L ≤ ∏ p ∈ D.primeFactors, ((1:ℝ)-1/(p:ℝ))
  calc
    _ = (B/(2*Real.log L))/2 := by ring
    _ ≤ (B/Real.log (Y:ℝ))/2 :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_left hB.le logYpos logYupper) (by norm_num)
    _ ≤ (∏ p ∈ Nat.primesLE Y, ((1:ℝ)-1/(p:ℝ)))/2 :=
      div_le_div_of_nonneg_right (smallBound Y yTwo) (by norm_num)
    _ ≤ _ := modulus_density_ge_half_cutoff dPos yTwo cutoff

open Filter

/-- The finite cofactor estimate yields a lower bound of order H divided by log log H. -/
theorem cofactor_estimate_yields_population {A : ℝ} (hA : 0 < A) (k : ℕ) {p : ℕ}
    (hp : 0 < p) (anchor : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ H : ℕ in atTop, ∀ (D F : ℕ),
      0 < D → (D:ℝ) ≤ A*(H:ℝ)^k →
      (((H-1)/p:ℕ):ℝ) *
          (∏ r ∈ D.primeFactors, ((1:ℝ)-1/(r:ℝ))) ≤
        (F:ℝ)+(anchor:ℝ)+1+(2:ℝ)^D.primeFactors.card →
      C*(H:ℝ)/Real.log (Real.log (H:ℝ)) ≤ (F:ℝ) := by
  obtain ⟨D₀, hD₀, density⟩ := polynomial_modulus_density_lower hA k
  obtain ⟨B, hB, subsets⟩ := polynomial_modulus_subsets_le_rpow
    (show 0 < (1/2:ℝ) by norm_num) hA k
  have pPos : 0 < (p:ℝ) := by exact_mod_cast hp
  let K := D₀/(2*(p:ℝ))
  let E := (anchor:ℝ)+1+B
  have Kpos : 0 < K := div_pos hD₀ (by positivity)
  have Epos : 0 < E := by dsimp [E]; positivity
  refine ⟨K/2, by positivity, ?_⟩
  have tNat : Tendsto (fun h : ℕ => (h:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have tLog : Tendsto (fun h : ℕ => Real.log (h:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tNat
  have tDouble : Tendsto (fun h : ℕ => Real.log (Real.log (h:ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp tLog
  have tFourth : Tendsto (fun h : ℕ => (h:ℝ)^(1/4:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (show 0 < (1/4:ℝ) by norm_num)).comp tNat
  filter_upwards [eventually_ge_atTop (2*(p+1)),
    tendsto_atTop.1 tLog (2:ℝ),
    tendsto_atTop.1 tDouble (2*(max 0 (Real.log A)+(k:ℝ))),
    tendsto_atTop.1 tFourth (8*E/K)] with H big logBig loglogBig fourthBig
  intro D F dPos size finite
  let x : ℝ := H
  let ll := Real.log (Real.log x)
  let ρ := ∏ r ∈ D.primeFactors, ((1:ℝ)-1/(r:ℝ))
  have xOne : 1 ≤ x := by dsimp [x]; exact_mod_cast (show 1 ≤ H by omega)
  have xPos : 0 < x := (by norm_num : (0:ℝ)<1).trans_le xOne
  have llPos : 0 < ll := Real.log_pos (by change 1 < Real.log (H:ℝ); linarith)
  have dLower : D₀/ll ≤ ρ := density x D xOne logBig loglogBig dPos size
  have eq : (((H-1)/p:ℕ):ℝ)*(p:ℝ)+(((H-1)%p:ℕ):ℝ) = x-1 := by
    have h : (((H-1)/p:ℕ):ℝ)*(p:ℝ)+(((H-1)%p:ℕ):ℝ) = ((H-1:ℕ):ℝ) := by
      exact_mod_cast (by simpa only [Nat.mul_comm] using Nat.div_add_mod (H-1) p)
    rwa [Nat.cast_sub (show 1 ≤ H by omega), Nat.cast_one] at h
  have rem : (((H-1)%p:ℕ):ℝ) ≤ (p:ℝ) := by exact_mod_cast (Nat.mod_lt (H-1) hp).le
  have bigReal : 2*((p:ℝ)+1) ≤ x := by dsimp [x]; exact_mod_cast big
  have qLower : x/(2*(p:ℝ)) ≤ (((H-1)/p:ℕ):ℝ) :=
    (div_le_iff₀ (by positivity : 0 < 2*(p:ℝ))).mpr (by nlinarith [eq, rem, bigReal])
  have lower : K*x/ll ≤ (((H-1)/p:ℕ):ℝ)*ρ := by
    calc
      _ = (x/(2*(p:ℝ)))*(D₀/ll) := by dsimp [K]; ring
      _ ≤ _ := mul_le_mul qLower dLower (by positivity) (by positivity)
  have lp : ll ≤ 4*x^(1/4:ℝ) := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos xPos (1/4:ℝ))
    rw [Real.log_rpow xPos] at h
    have upper := Real.log_le_sub_one_of_pos (show 0 < Real.log x by
      change 0 < Real.log (H:ℝ); linarith)
    dsimp [ll]
    linarith
  have halfPow : 1 ≤ x^(1/2:ℝ) := Real.one_le_rpow xOne (by norm_num)
  have countUpper : (2:ℝ)^D.primeFactors.card ≤ B*x^(1/2:ℝ) :=
    subsets x D xOne dPos size
  have posOffset : 0 ≤ (anchor:ℝ)+1 := by positivity
  have errorBound : (anchor:ℝ)+1+(2:ℝ)^D.primeFactors.card ≤ E*x^(1/2:ℝ) :=
    calc
      _ ≤ ((anchor:ℝ)+1)*x^(1/2:ℝ)+B*x^(1/2:ℝ) :=
        add_le_add (by simpa using mul_le_mul_of_nonneg_left halfPow posOffset) countUpper
      _ = _ := by dsimp [E]; ring
  have factorLe : 4*E ≤ (K/2)*x^(1/4:ℝ) := by
    change 8*E/K ≤ x^(1/4:ℝ) at fourthBig
    have scaled := (div_le_iff₀ Kpos).mp fourthBig
    nlinarith
  have errorScaled : ((anchor:ℝ)+1+(2:ℝ)^D.primeFactors.card)*ll ≤ (K/2)*x := by
    calc
      _ ≤ (E*x^(1/2:ℝ))*(4*x^(1/4:ℝ)) := mul_le_mul errorBound lp llPos.le (by positivity)
      _ = (4*E)*x^(3/4:ℝ) := by
        have eqPow : x^(1/2:ℝ)*x^(1/4:ℝ) = x^(3/4:ℝ) := by rw [← Real.rpow_add xPos]; norm_num
        calc
          _ = (4*E)*(x^(1/2:ℝ)*x^(1/4:ℝ)) := by ring
          _ = _ := by rw [eqPow]
      _ ≤ ((K/2)*x^(1/4:ℝ))*x^(3/4:ℝ) :=
        mul_le_mul_of_nonneg_right factorLe (Real.rpow_nonneg xPos.le _)
      _ = _ := by rw [mul_assoc, ← Real.rpow_add xPos]; norm_num
  have errorCut := (le_div_iff₀ llPos).mpr errorScaled
  change (((H-1)/p:ℕ):ℝ)*ρ ≤ (F:ℝ)+(anchor:ℝ)+1+(2:ℝ)^D.primeFactors.card at finite
  change (K/2)*x/ll ≤ (F:ℝ)
  have diff : K*x/ll-(K/2)*x/ll = (K/2)*x/ll := by ring
  linarith [lower.trans finite, errorCut, diff]

end EnotsWolleyCofactors

#print axioms EnotsWolleyCofactors.prime_divisor_subsets_le_rpow


#print axioms EnotsWolleyCofactors.prime_divisor_card_mul_log_two
#print axioms EnotsWolleyCofactors.polynomial_modulus_subsets_le_rpow

#print axioms EnotsWolleyCofactors.modulus_density_ge_half_cutoff

#print axioms EnotsWolleyCofactors.polynomial_modulus_density_lower

#print axioms EnotsWolleyCofactors.cofactor_estimate_yields_population
