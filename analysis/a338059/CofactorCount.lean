import Mathlib

namespace EnotsWolleyCofactors

open scoped BigOperators

private def multiples (n d : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun a => d ∣ (a : ℕ)+1

/-- The values in the interval from 1 through n that avoid every prime in support. -/
noncomputable def avoids (n : ℕ) (support : Finset ℕ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun a => ∀ p ∈ support, ¬ p ∣ (a : ℕ)+1

private theorem card_multiples (n d : ℕ) : (multiples n d).card = n/d := by
  let embedding : Fin n ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  have map : (multiples n d).map embedding =
      (Finset.range n).filter (fun k => d ∣ k+1) := by
    ext k
    rw [Finset.mem_map]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr i.isLt, (Finset.mem_filter.mp hi).2⟩
    · intro hk
      obtain ⟨lt, hd⟩ := Finset.mem_filter.mp hk
      exact ⟨⟨k, Finset.mem_range.mp lt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩, rfl⟩
  rw [← Finset.card_map embedding, map, Nat.card_multiples]

private theorem mem_inf {n : ℕ} {support : Finset ℕ} {a : Fin n} {f : ℕ → Finset (Fin n)} :
    a ∈ support.inf f ↔ ∀ r ∈ support, a ∈ f r := by
  classical
  induction support using Finset.induction_on with
  | empty => simp
  | insert p t hpt ih => simp [Finset.inf_insert, ih]

private theorem prod_dvd_iff {support : Finset ℕ} (primes : ∀ p ∈ support, p.Prime) (a : ℕ) :
    support.prod id ∣ a ↔ ∀ p ∈ support, p ∣ a := by
  constructor
  · intro h p hp
    exact dvd_trans (Finset.dvd_prod_of_mem id hp) h
  · intro h
    induction support using Finset.induction_on with
    | empty => simp
    | insert p t hpt ih =>
      have pp := primes p (Finset.mem_insert_self p t)
      have tp (r : ℕ) (hr : r ∈ t) : r.Prime := primes r (Finset.mem_insert_of_mem hr)
      have cp : p.Coprime (t.prod id) := Nat.coprime_prod_right_iff.mpr (fun r hr =>
        (Nat.coprime_primes pp (tp r hr)).mpr (fun eq => hpt (eq.symm ▸ hr)))
      rw [Finset.prod_insert hpt]
      exact cp.mul_dvd_of_dvd_of_dvd (h p (Finset.mem_insert_self p t))
        (ih tp (fun r hr => h r (Finset.mem_insert_of_mem hr)))

/-- Inclusion-exclusion for coprime cofactors, with a floor at every squarefree divisor. -/
theorem card_avoids_eq_sum (n : ℕ) {support : Finset ℕ}
    (primes : ∀ r ∈ support, r.Prime) :
    ((avoids n support).card : ℤ) =
      ∑ t ∈ support.powerset, (-1 : ℤ)^t.card * ((n / t.prod id : ℕ) : ℤ) := by
  classical
  have asInf : avoids n support = support.inf (fun r => (multiples n r)ᶜ) := by
    ext a
    simp [avoids, multiples, mem_inf]
  rw [asInf, Finset.inclusion_exclusion_card_inf_compl]
  apply Finset.sum_congr rfl
  intro t ht
  have sub := Finset.mem_powerset.mp ht
  have shape : t.inf (multiples n) = multiples n (t.prod id) := by
    ext a
    rw [mem_inf]
    simp only [multiples, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (prod_dvd_iff (fun r hr => primes r (sub hr)) ((a : ℕ)+1)).symm
  rw [shape, card_multiples]

theorem mem_avoids_primeFactors_iff {n D : ℕ} (dPos : 0 < D) {a : Fin n} :
    a ∈ avoids n D.primeFactors ↔ ((a : ℕ)+1).Coprime D := by
  have aNonzero : (a : ℕ)+1 ≠ 0 := by omega
  rw [← Nat.disjoint_primeFactors aNonzero dPos.ne']
  simp only [avoids, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hf
    exact Finset.disjoint_left.mpr fun r ha hD => hf r hD (Nat.dvd_of_mem_primeFactors ha)
  · intro hd r hD rd
    exact Finset.disjoint_left.mp hd
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hD, rd, aNonzero⟩) hD

private theorem euler_product_expansion (support : Finset ℕ) :
    (∏ r ∈ support, ((1:ℝ)-1/(r:ℝ))) =
      ∑ t ∈ support.powerset, (-1:ℝ)^t.card * (1/((t.prod id : ℕ) : ℝ)) := by
  simp_rw [sub_eq_add_neg, one_div]
  rw [Finset.prod_one_add]
  apply Finset.sum_congr rfl
  intro t _
  calc
    (∏ r ∈ t, -(r:ℝ)⁻¹) = ∏ r ∈ t, (-1:ℝ) * (r:ℝ)⁻¹ :=
      Finset.prod_congr rfl fun _ _ => (neg_one_mul _).symm
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_inv_distrib]
                simp only [Nat.cast_prod, id_eq]

private theorem nat_div_error (n d : ℕ) (dPos : 0 < d) :
    |((n/d : ℕ) : ℝ) - (n:ℝ)/(d:ℝ)| ≤ 1 := by
  have dReal : (0:ℝ) < (d:ℝ) := by exact_mod_cast dPos
  have eq : ((n/d : ℕ) : ℝ)*(d:ℝ) + ((n%d : ℕ) : ℝ) = (n:ℝ) := by
    exact_mod_cast (by simpa only [Nat.mul_comm] using Nat.div_add_mod n d)
  have lower : ((n/d : ℕ) : ℝ) ≤ (n:ℝ)/(d:ℝ) := by
    apply (le_div_iff₀ dReal).mpr
    have rem : (0:ℝ) ≤ ((n%d : ℕ) : ℝ) := by positivity
    linarith
  have upper : (n:ℝ)/(d:ℝ) ≤ ((n/d : ℕ) : ℝ)+1 := by
    apply (div_le_iff₀ dReal).mpr
    have rem : ((n%d : ℕ) : ℝ) ≤ (d:ℝ) := by exact_mod_cast (Nat.mod_lt n dPos).le
    nlinarith
  rw [abs_of_nonpos (sub_nonpos.mpr lower)]
  linarith

/-- The Euler-product approximation has error at most the number of prime subsets. -/
theorem card_avoids_error_bound (n : ℕ) {support : Finset ℕ}
    (primes : ∀ r ∈ support, r.Prime) :
    |((avoids n support).card : ℝ) -
      (n:ℝ)*(∏ r ∈ support, ((1:ℝ)-1/(r:ℝ)))| ≤ (2:ℝ)^support.card := by
  have count : ((avoids n support).card : ℝ) =
      ∑ t ∈ support.powerset, (-1 : ℝ)^t.card * ((n / t.prod id : ℕ) : ℝ) := by
    have lift := congrArg (fun z : ℤ => (z : ℝ)) (card_avoids_eq_sum n primes)
    simpa only [Int.cast_natCast, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] using lift
  rw [count, euler_product_expansion, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ support.powerset, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro t ht
      have eq : (-1:ℝ)^t.card * ((n / t.prod id : ℕ) : ℝ) -
          (n:ℝ)*((-1:ℝ)^t.card*(1/((t.prod id : ℕ) : ℝ))) =
          (-1:ℝ)^t.card*(((n / t.prod id : ℕ) : ℝ)-(n:ℝ)/((t.prod id : ℕ) : ℝ)) := by ring
      rw [eq, abs_mul]
      have hsign : |(-1:ℝ)^t.card| = 1 := by simp
      rw [hsign, one_mul]
      have dPos : 0 < t.prod id := Finset.prod_pos (fun r hr =>
        (primes r ((Finset.mem_powerset.mp ht) hr)).pos)
      exact nat_div_error n (t.prod id) dPos
    _ = (2:ℝ)^support.card := by simp [Finset.card_powerset]

/-- Transfer products of divisibility indicators to reciprocal squarefree moduli.
The prime function can repeat values at different indices. -/
theorem divisibility_product_transfer {ι : Type*} [DecidableEq ι] (n : ℕ)
    (s : Finset ι) (prime : ι → ℕ) (weight : ι → ℝ)
    (hp : ∀ i ∈ s, (prime i).Prime) (hw : ∀ i ∈ s, |weight i| ≤ 1) :
    |(∑ k ∈ Finset.range n, ∏ i ∈ s, ((if prime i ∣ k+1 then (1:ℝ) else 0) + weight i)) -
      (n:ℝ)*(∑ t ∈ s.powerset, (∏ i ∈ s \ t, weight i)/(((t.image prime).prod id:ℕ):ℝ))| ≤
      (2:ℝ)^s.card := by
  classical
  let divisor (t : Finset ι) := (t.image prime).prod id
  let coeff (t : Finset ι) := ∏ i ∈ s \ t, weight i
  let indicator (k : ℕ) (i : ι) : ℝ := if prime i ∣ k+1 then 1 else 0
  change |(∑ k ∈ Finset.range n, ∏ i ∈ s, (indicator k i + weight i)) -
    (n:ℝ)*(∑ t ∈ s.powerset, coeff t/(divisor t:ℝ))| ≤ _
  have imagePrime (t : Finset ι) (ht : t ⊆ s) (r : ℕ) (hr : r ∈ t.image prime) : r.Prime := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
    exact hp i (ht hi)
  have count (t : Finset ι) (ht : t ⊆ s) :
      (∑ k ∈ Finset.range n, ∏ i ∈ t, indicator k i) = ((n/divisor t:ℕ):ℝ) := by
    have shape (k : ℕ) :
        (∏ i ∈ t, indicator k i) = if divisor t ∣ k+1 then (1:ℝ) else 0 := by
      have characterization : divisor t ∣ k+1 ↔ ∀ i ∈ t, prime i ∣ k+1 := by
        rw [show divisor t = (t.image prime).prod id by rfl, prod_dvd_iff (imagePrime t ht)]
        constructor
        · exact fun h i hi => h _ (Finset.mem_image_of_mem prime hi)
        · intro h r hr
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
          exact h i hi
      by_cases hd : divisor t ∣ k+1
      · rw [if_pos hd]
        exact Finset.prod_eq_one fun i hi => if_pos (characterization.mp hd i hi)
      · rw [if_neg hd]
        obtain ⟨i, hi, hnot⟩ : ∃ i ∈ t, ¬ prime i ∣ k+1 := by
          by_contra! all
          exact hd (characterization.mpr all)
        exact Finset.prod_eq_zero hi (if_neg hnot)
    simp_rw [shape]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_multiples]
  have expansion :
      (∑ k ∈ Finset.range n, ∏ i ∈ s, (indicator k i + weight i)) =
        ∑ t ∈ s.powerset, ((n/divisor t:ℕ):ℝ)*coeff t := by
    simp_rw [Finset.prod_add _ _ s]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t ht
    change ∑ k ∈ Finset.range n, (∏ i ∈ t, indicator k i)*coeff t = _
    rw [← Finset.sum_mul, count t (Finset.mem_powerset.mp ht)]
  rw [expansion, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ s.powerset, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro t ht
      have pos : 0 < divisor t :=
        Finset.prod_pos fun r hr => (imagePrime t (Finset.mem_powerset.mp ht) r hr).pos
      have coeffLe : |coeff t| ≤ 1 := by
        rw [show coeff t = ∏ i ∈ s \ t, weight i by rfl, Finset.abs_prod]
        exact Finset.prod_le_one (fun i _ => abs_nonneg (weight i))
          (fun i hi => hw i (Finset.mem_sdiff.mp hi).1)
      have factor :
          ((n/divisor t:ℕ):ℝ)*coeff t - (n:ℝ)*(coeff t/(divisor t:ℝ)) =
            (((n/divisor t:ℕ):ℝ)-(n:ℝ)/(divisor t:ℝ))*coeff t := by ring
      rw [factor, abs_mul]
      exact mul_le_one₀ (nat_div_error n (divisor t) pos) (abs_nonneg _) coeffLe
    _ = (2:ℝ)^s.card := by simp [Finset.card_powerset]

end EnotsWolleyCofactors

#print axioms EnotsWolleyCofactors.card_avoids_eq_sum


#print axioms EnotsWolleyCofactors.card_avoids_error_bound
#print axioms EnotsWolleyCofactors.divisibility_product_transfer
