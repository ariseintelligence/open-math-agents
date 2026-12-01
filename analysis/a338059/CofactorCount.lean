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

end EnotsWolleyCofactors

#print axioms EnotsWolleyCofactors.card_avoids_eq_sum


#print axioms EnotsWolleyCofactors.card_avoids_error_bound
