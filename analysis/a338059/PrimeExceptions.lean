import PrimeExchange
import BernoulliFourthMoment

namespace EnotsWolleyExceptions

open scoped BigOperators

private theorem inverse_square_tail_le {Y X : ℕ} (Ypos : 0 < Y) :
    (∑ r ∈ Finset.Ioc Y X, (1:ℝ)/(r:ℝ)^2) ≤ 1/(Y:ℝ) := by
  by_cases bound : Y ≤ X
  · have telescopes : (∑ r ∈ Finset.Ioc Y X, (1:ℝ)/(r:ℝ)^2) ≤ 1/(Y:ℝ)-1/(X:ℝ) := by
      induction X, bound using Nat.le_induction with
      | base => simp
      | succ X hx ih =>
        have split : Finset.Ioc Y (X+1) = insert (X+1) (Finset.Ioc Y X) := by
          ext r
          simp only [Finset.mem_Ioc, Finset.mem_insert]
          omega
        have notMem : X+1 ∉ Finset.Ioc Y X := fun h => by have := (Finset.mem_Ioc.mp h).2; omega
        have xPos : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
        have sPos : 0 < ((X+1:ℕ):ℝ) := by positivity
        have order : (X:ℝ) ≤ ((X+1:ℕ):ℝ) := by exact_mod_cast Nat.le_succ X
        have gap : (1:ℝ)/(((X+1:ℕ):ℝ)^2) ≤ 1/(X:ℝ)-1/((X+1:ℕ):ℝ) := by
          calc
            _ ≤ 1/((X:ℝ)*((X+1:ℕ):ℝ)) :=
              div_le_div_of_nonneg_left (by norm_num) (mul_pos xPos sPos)
                (by rw [pow_two]; exact mul_le_mul_of_nonneg_right order sPos.le)
            _ = _ := by field_simp [xPos.ne', sPos.ne']; push_cast; ring
        rw [split, Finset.sum_insert notMem]
        linarith
    have nonneg : 0 ≤ (1:ℝ)/(X:ℝ) := by positivity
    linarith
  · have empty : Finset.Ioc Y X = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro r hr
      obtain ⟨lo, hi⟩ := Finset.mem_Ioc.mp hr
      omega
    rw [empty, Finset.sum_empty]
    positivity

open Classical in
/-- Among the first X positive integers, a square divisor with base above Y occurs at most X/Y times. -/
theorem repeated_large_square_count_le (X : ℕ) {Y : ℕ} (Ypos : 0 < Y) :
    (((Finset.range X).filter fun k => ∃ r : ℕ, Y < r ∧ r^2 ∣ k+1).card:ℝ) ≤
      (X:ℝ)/(Y:ℝ) := by
  let bad := (Finset.range X).filter fun k => ∃ r : ℕ, Y < r ∧ r^2 ∣ k+1
  let hit (r : ℕ) := (Finset.range X).filter fun k => r^2 ∣ k+1
  have included : bad ⊆ (Finset.Ioc Y X).biUnion hit := by
    intro k hk
    obtain ⟨kMem, r, rLarge, rDiv⟩ := Finset.mem_filter.mp hk
    have rPos : 0 < r := by omega
    have rSq : r ≤ r^2 := by simpa only [pow_two, Nat.mul_one] using Nat.mul_le_mul_left r rPos
    have upper := rSq.trans (Nat.le_of_dvd (show 0 < k+1 by omega) rDiv)
    have kLe := Nat.succ_le_of_lt (Finset.mem_range.mp kMem)
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_Ioc.mpr ⟨rLarge, upper.trans kLe⟩,
      Finset.mem_filter.mpr ⟨kMem, rDiv⟩⟩
  have natCount : bad.card ≤ ∑ r ∈ Finset.Ioc Y X, (hit r).card :=
    (Finset.card_le_card included).trans Finset.card_biUnion_le
  change (bad.card:ℝ) ≤ _
  calc
    _ ≤ ∑ r ∈ Finset.Ioc Y X, ((hit r).card:ℝ) := by exact_mod_cast natCount
    _ ≤ ∑ r ∈ Finset.Ioc Y X, (X:ℝ)/(r:ℝ)^2 := by
      apply Finset.sum_le_sum
      intro r hr
      have rPos : 0 < (r:ℝ) := by exact_mod_cast ((Finset.mem_Ioc.mp hr).1.pos)
      unfold hit
      rw [Nat.card_multiples]
      apply (le_div_iff₀ (by positivity : 0 < (r:ℝ)^2)).mpr
      exact_mod_cast Nat.div_mul_le_self X (r^2)
    _ = (X:ℝ)*(∑ r ∈ Finset.Ioc Y X, (1:ℝ)/(r:ℝ)^2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      ring
    _ ≤ (X:ℝ)*(1/(Y:ℝ)) := mul_le_mul_of_nonneg_left (inverse_square_tail_le Ypos) (by positivity)
    _ = _ := by ring

open Classical in
/-- A fourth-moment sum bounds the number of values below a specified cutoff. -/
theorem fourth_moment_controls_low_count {items : Finset ℕ} {f : ℕ → ℝ} {cut mean : ℝ}
    (h : cut ≤ mean) :
    (((items.filter fun k => f k ≤ cut).card:ℝ))*(mean-cut)^4 ≤
      ∑ k ∈ items, (f k-mean)^4 := by
  let low := items.filter fun k => f k ≤ cut
  have subset : low ⊆ items := Finset.filter_subset _ _
  change (low.card:ℝ)*(mean-cut)^4 ≤ _
  calc
    _ = ∑ _ ∈ low, (mean-cut)^4 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ low, (f k-mean)^4 := by
      apply Finset.sum_le_sum
      intro k hk
      have bound : f k ≤ cut := (Finset.mem_filter.mp hk).2
      have le : mean-cut ≤ mean-f k := by linarith
      calc
        _ ≤ (mean-f k)^4 := pow_le_pow_left₀ (sub_nonneg.mpr h) le _
        _ = _ := by ring
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg subset (fun _ _ _ => by positivity)

private theorem target_part_reciprocal_sum (X : ℕ) {support values : Finset ℕ}
    (prime : ∀ p ∈ support, p.Prime)
    (valid : ∀ c ∈ values, 0 < c ∧ c ≤ X ∧ c.primeFactors = support) :
    (∑ c ∈ values, (c:ℝ)^(-(1/4):ℝ)) ≤
      ∏ p : ↥support, (1-((p:ℕ):ℝ)^(-(1/4):ℝ))⁻¹ := by
  classical
  let α : ℝ := -(1/4)
  let exponents (c : ℕ) (p : ↥support) := c.factorization p
  let q (p : ↥support) : ℝ := ((p:ℕ):ℝ)^α
  change (∑ c ∈ values, (c:ℝ)^α) ≤ ∏ p : ↥support, (1-q p)⁻¹
  have product (c : ℕ) (hc : c ∈ values) :
      (∏ p : ↥support, (p:ℕ)^exponents c p) = c := by
    change (∏ p : ↥support, (p:ℕ)^c.factorization p) = c
    rw [← Finset.prod_subtype support (fun _ => Iff.rfl) (fun p => p^c.factorization p),
      ← (valid c hc).2.2]
    exact (Nat.prod_primeFactors_pow_factorization (valid c hc).1.ne').symm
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
      have qLt : q p < 1 := Real.rpow_lt_one_of_one_lt_of_neg greater (by norm_num [α])
      rw [← one_div]
      apply (le_div_iff₀ (sub_pos.mpr qLt)).mpr
      rw [geom_sum_mul_neg]
      have nonneg : 0 ≤ (q p)^(X+1) := by positivity
      linarith

open Classical in
/-- A fixed prime support has a uniform bound on the integers with a large target part. -/
theorem large_target_part_count_le (X : ℕ) {support : Finset ℕ} {K : ℝ} (Kpos : 0 < K)
    (prime : ∀ p ∈ support, p.Prime) :
    ((((Finset.range X).filter fun k => support ⊆ (k+1).primeFactors ∧
      K < (EnotsWolleyExchange.targetPart support (k+1):ℝ)).card):ℝ) ≤
      (X:ℝ)*K^(-(3/4):ℝ)*(∏ p : ↥support, (1-((p:ℕ):ℝ)^(-(1/4):ℝ))⁻¹) := by
  let bad := (Finset.range X).filter fun k => support ⊆ (k+1).primeFactors ∧
    K < (EnotsWolleyExchange.targetPart support (k+1):ℝ)
  let values : Finset ℕ := (Finset.range (X+1)).filter fun c => 0 < c ∧ c.primeFactors = support ∧ K < (c:ℝ)
  let hit (c : ℕ) := (Finset.range X).filter fun k => c ∣ k+1
  have included : bad ⊆ values.biUnion hit := by
    intro k hk
    obtain ⟨kMem, full, large⟩ := Finset.mem_filter.mp hk
    have kPos : 0 < k+1 := by omega
    let c := EnotsWolleyExchange.targetPart support (k+1)
    obtain ⟨pos, supportEq, d, _, fact, _⟩ := EnotsWolleyExchange.target_part_factorization kPos full
    have dvd : c ∣ k+1 := ⟨d, fact⟩
    have cLe : c ≤ X := (Nat.le_of_dvd kPos dvd).trans (Nat.succ_le_of_lt (Finset.mem_range.mp kMem))
    exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le cLe), pos, supportEq, large⟩,
      Finset.mem_filter.mpr ⟨kMem, dvd⟩⟩
  have valid (c : ℕ) (hc : c ∈ values) : 0 < c ∧ c ≤ X ∧ c.primeFactors = support := by
    obtain ⟨cMem, pos, supportEq, _⟩ := Finset.mem_filter.mp hc
    exact ⟨pos, Nat.le_of_lt_succ (Finset.mem_range.mp cMem), supportEq⟩
  have count : bad.card ≤ ∑ c ∈ values, (hit c).card :=
    (Finset.card_le_card included).trans Finset.card_biUnion_le
  change (bad.card:ℝ) ≤ _
  calc
    _ ≤ ∑ c ∈ values, ((hit c).card:ℝ) := by exact_mod_cast count
    _ ≤ ∑ c ∈ values, ((X:ℝ)*K^(-(3/4):ℝ))*(c:ℝ)^(-(1/4):ℝ) := by
      apply Finset.sum_le_sum
      intro c hc
      have cPos : 0 < (c:ℝ) := by exact_mod_cast (valid c hc).1
      have order : (c:ℝ)^(-(3/4):ℝ) ≤ K^(-(3/4):ℝ) :=
        Real.rpow_le_rpow_of_nonpos Kpos (Finset.mem_filter.mp hc).2.2.2.le (by norm_num)
      unfold hit
      rw [Nat.card_multiples]
      calc
        _ ≤ (X:ℝ)/(c:ℝ) := (le_div_iff₀ cPos).mpr (by exact_mod_cast Nat.div_mul_le_self X c)
        _ = ((X:ℝ)*(c:ℝ)^(-(3/4):ℝ))*(c:ℝ)^(-(1/4):ℝ) := by
          rw [mul_assoc, ← Real.rpow_add cPos, show (-(3/4):ℝ)+(-(1/4):ℝ) = -1 by norm_num,
            Real.rpow_neg cPos.le, Real.rpow_one, div_eq_mul_inv]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left order (by positivity)) (by positivity)
    _ = ((X:ℝ)*K^(-(3/4):ℝ))*(∑ c ∈ values, (c:ℝ)^(-(1/4):ℝ)) := by
      rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (target_part_reciprocal_sum X prime valid) (by positivity)

open Classical in
/-- A finite exceptional-count bound in terms of the reciprocal sum of the test primes. -/
theorem few_large_factors_count_le (X : ℕ) {Y cut : ℕ} (test : Finset ℕ)
    (largePrimes : ∀ p ∈ test, p.Prime ∧ Y < p)
    (meanLe : (cut:ℝ) ≤ ∑ p ∈ test, 1/(p:ℝ)) :
    let μ := ∑ p ∈ test, 1/(p:ℝ)
    ((((Finset.range X).filter fun k =>
      (EnotsWolleyExchange.largeFactors Y (k+1)).card ≤ cut).card):ℝ)*(μ-(cut:ℝ))^4 ≤
      (X:ℝ)*(μ+3*μ^2)+16*(test.card:ℝ)^4 := by
  let μ := ∑ p ∈ test, 1/(p:ℝ)
  let ν (k : ℕ) : ℝ := ∑ p ∈ test, (if p ∣ k+1 then (1:ℝ) else 0)
  let few := (Finset.range X).filter fun k => (EnotsWolleyExchange.largeFactors Y (k+1)).card ≤ cut
  let testFew := (Finset.range X).filter fun k => ν k ≤ (cut:ℝ)
  have included : few ⊆ testFew := by
    intro k hk
    obtain ⟨kMem, count⟩ := Finset.mem_filter.mp hk
    have contribution : test.filter (fun p => p ∣ k+1) ⊆ EnotsWolleyExchange.largeFactors Y (k+1) := by
      intro p hp
      obtain ⟨mem, dvd⟩ := Finset.mem_filter.mp hp
      obtain ⟨prime, big⟩ := largePrimes p mem
      have pos : k+1 ≠ 0 := by omega
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨prime, dvd, pos⟩, big⟩
    have countLe := (Finset.card_le_card contribution).trans count
    apply Finset.mem_filter.mpr ⟨kMem, ?_⟩
    dsimp only [ν]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast countLe
  have size : (few.card:ℝ) ≤ (testFew.card:ℝ) := by exact_mod_cast Finset.card_le_card included
  dsimp only
  change (few.card:ℝ)*(μ-(cut:ℝ))^4 ≤ _
  calc
    _ ≤ (testFew.card:ℝ)*(μ-(cut:ℝ))^4 := mul_le_mul_of_nonneg_right size (by positivity)
    _ ≤ ∑ k ∈ Finset.range X, (ν k-μ)^4 :=
      fourth_moment_controls_low_count (f := ν) meanLe
    _ ≤ _ := EnotsWolleyBernoulli.divisibility_fourth_moment_bound X test
      (fun p hp => (largePrimes p hp).1)

end EnotsWolleyExceptions

#print axioms EnotsWolleyExceptions.repeated_large_square_count_le
#print axioms EnotsWolleyExceptions.fourth_moment_controls_low_count
#print axioms EnotsWolleyExceptions.large_target_part_count_le
#print axioms EnotsWolleyExceptions.few_large_factors_count_le
