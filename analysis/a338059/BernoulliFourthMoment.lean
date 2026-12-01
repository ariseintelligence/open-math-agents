import CofactorCount

namespace EnotsWolleyBernoulli

open scoped BigOperators

/-- The weighted average over the subsets selected by independent Bernoulli variables. -/
noncomputable def average (support : Finset ℕ) (rate : ℕ → ℝ) (f : Finset ℕ → ℝ) : ℝ :=
  ∑ t ∈ support.powerset, ((∏ p ∈ t, rate p)*(∏ p ∈ support \ t, (1-rate p)))*f t

private theorem average_congr (s : Finset ℕ) (rate : ℕ → ℝ) {f g : Finset ℕ → ℝ}
    (eq : ∀ t ⊆ s, f t = g t) : average s rate f = average s rate g := by
  unfold average
  exact Finset.sum_congr rfl fun t ht => by rw [eq t (Finset.mem_powerset.mp ht)]

private theorem average_add (s : Finset ℕ) (rate : ℕ → ℝ) (f g : Finset ℕ → ℝ) :
    average s rate (fun t => f t+g t) = average s rate f + average s rate g := by
  simp only [average, mul_add, Finset.sum_add_distrib]

private theorem average_smul (s : Finset ℕ) (rate : ℕ → ℝ) (a : ℝ) (f : Finset ℕ → ℝ) :
    average s rate (fun t => a*f t) = a*average s rate f := by
  rw [average, average, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

private theorem average_insert {s : Finset ℕ} {r : ℕ} (hr : r ∉ s)
    (rate : ℕ → ℝ) (f : Finset ℕ → ℝ) :
    average (insert r s) rate f =
      (1-rate r)*average s rate f + rate r*average s rate (fun t => f (insert r t)) := by
  have absent (t : Finset ℕ) (ht : t ∈ s.powerset) : r ∉ t :=
    Finset.notMem_of_mem_powerset_of_notMem ht hr
  have disj : Disjoint s.powerset (s.powerset.image (insert r)) := by
    apply Finset.disjoint_left.mpr
    intro t ht himage
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp himage
    exact absent _ ht (Finset.mem_insert_self r u)
  have unique : Set.InjOn (insert r) (↑s.powerset : Set (Finset ℕ)) := by
    intro t ht u hu same
    have erased := congrArg (fun v : Finset ℕ => v.erase r) same
    simpa [Finset.erase_insert, absent t ht, absent u hu] using erased
  rw [average, Finset.powerset_insert, Finset.sum_union disj, Finset.sum_image unique]
  simp only [average, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro t ht
    have outside : r ∉ s \ t := fun h => hr (Finset.mem_sdiff.mp h).1
    rw [Finset.insert_sdiff_of_notMem s (absent t ht), Finset.prod_insert outside]
    ring
  · apply Finset.sum_congr rfl
    intro t ht
    have comp : insert r s \ insert r t = s \ t := by
      rw [Finset.insert_sdiff_insert]
      ext x
      by_cases eq : x = r
      · subst x
        simp [hr]
      · simp [Finset.mem_sdiff, eq]
    rw [comp, Finset.prod_insert (absent t ht)]
    ring

private theorem average_empty (rate : ℕ → ℝ) (f : Finset ℕ → ℝ) :
    average ∅ rate f = f ∅ := by simp [average]

private theorem average_one (s : Finset ℕ) (rate : ℕ → ℝ) :
    average s rate (fun _ => 1) = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact average_empty _ _
  | insert r s hr ih =>
    rw [average_insert hr, ih]
    ring

private theorem average_const (s : Finset ℕ) (rate : ℕ → ℝ) (a : ℝ) :
    average s rate (fun _ => a) = a := by
  have scale := average_smul s rate a (fun _ => 1)
  simpa [average_one] using scale

/-- The number of selected elements minus its mean. -/
noncomputable def centered (s : Finset ℕ) (rate : ℕ → ℝ) (t : Finset ℕ) : ℝ :=
  (t.card:ℝ) - ∑ p ∈ s, rate p

private theorem average_centered_insert {s : Finset ℕ} {r : ℕ} (hr : r ∉ s)
    (rate : ℕ → ℝ) (g : ℝ → ℝ) :
    average (insert r s) rate (fun t => g (centered (insert r s) rate t)) =
      average s rate (fun t =>
        (1-rate r)*g (centered s rate t-rate r) +
        rate r*g (centered s rate t+(1-rate r))) := by
  rw [average_insert hr, average_add, average_smul, average_smul]
  congr 1
  · congr 1
    apply average_congr
    intro t _
    congr 1
    unfold centered
    rw [Finset.sum_insert hr]
    ring
  · congr 1
    apply average_congr
    intro t ht
    congr 1
    have hrt : r ∉ t := fun hm => hr (ht hm)
    unfold centered
    rw [Finset.sum_insert hr, Finset.card_insert_of_notMem hrt, Nat.cast_add, Nat.cast_one]
    ring

/-- Centering removes the linear and cubic terms in the fourth-moment recurrence. -/
theorem centered_moment_bounds (s : Finset ℕ) (rate : ℕ → ℝ)
    (bounds : ∀ r ∈ s, 0 ≤ rate r ∧ rate r ≤ 1) :
    average s rate (centered s rate) = 0 ∧
    average s rate (fun t => (centered s rate t)^2) ≤ ∑ r ∈ s, rate r ∧
    average s rate (fun t => (centered s rate t)^4) ≤
      (∑ r ∈ s, rate r) + 3*(∑ r ∈ s, rate r)^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [average_empty, centered]
  | insert r s hr ih =>
    obtain ⟨meanZero, secondBound, fourthBound⟩ :=
      ih (fun p hp => bounds p (Finset.mem_insert_of_mem hp))
    let μ := ∑ p ∈ s, rate p
    let m := rate r
    let σ := m*(1-m)
    let z := centered s rate
    have μNonneg : 0 ≤ μ := Finset.sum_nonneg fun p hp =>
      (bounds p (Finset.mem_insert_of_mem hp)).1
    have ⟨mNonneg, mLe⟩ := bounds r (Finset.mem_insert_self r s)
    have σNonneg : 0 ≤ σ := mul_nonneg mNonneg (sub_nonneg.mpr mLe)
    have σLe : σ ≤ m := by
      unfold σ
      nlinarith [sq_nonneg m]
    have mean : ∑ p ∈ insert r s, rate p = μ+m := by
      rw [Finset.sum_insert hr]
      exact add_comm _ _
    have first : average (insert r s) rate (centered (insert r s) rate) = 0 := by
      change average (insert r s) rate (fun t => id (centered (insert r s) rate t)) = _
      rw [average_centered_insert hr rate id]
      refine (average_congr s rate (g := z) ?_).trans meanZero
      intro t _
      dsimp [z, id]
      ring
    have second : average (insert r s) rate (fun t => (centered (insert r s) rate t)^2) =
        average s rate (fun t => (z t)^2) + σ := by
      rw [average_centered_insert hr rate (fun x => x^2)]
      calc
        _ = average s rate (fun t => (z t)^2+σ) := by
          apply average_congr
          intro t _
          dsimp [z, σ, m]
          ring
        _ = _ := by rw [average_add, average_const]
    have fourth : average (insert r s) rate (fun t => (centered (insert r s) rate t)^4) =
        average s rate (fun t => (z t)^4) + 6*σ*average s rate (fun t => (z t)^2) +
          σ*((1-m)^3+m^3) := by
      rw [average_centered_insert hr rate (fun x => x^4)]
      calc
        _ = average s rate (fun t => ((z t)^4 + (6*σ)*(z t)^2) +
              (4*σ*(1-2*m))*z t + σ*((1-m)^3+m^3)) := by
          apply average_congr
          intro t _
          dsimp [z, σ, m]
          ring
        _ = _ := by
          simp only [average_add, average_smul, average_const, z, meanZero, mul_zero, add_zero]
    have fourthSingle : σ*((1-m)^3+m^3) ≤ m := by
      have cube : (1-m)^3+m^3 ≤ 1 := by
        have eq : (1-m)^3+m^3 = 1-3*σ := by unfold σ; ring
        linarith
      exact (mul_le_mul_of_nonneg_left cube σNonneg).trans (by rw [mul_one]; exact σLe)
    have pair : 6*σ*average s rate (fun t => (z t)^2) ≤ 6*m*μ := by
      calc
        _ ≤ (6*σ)*μ := mul_le_mul_of_nonneg_left secondBound (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left σLe (by norm_num)) μNonneg
    refine ⟨first, ?_, ?_⟩
    · rw [second, mean]
      exact add_le_add secondBound σLe
    · rw [fourth, mean]
      calc
        _ ≤ (μ+3*μ^2)+6*m*μ+m := add_le_add (add_le_add fourthBound pair) fourthSingle
        _ ≤ μ+m+3*(μ+m)^2 := by nlinarith [sq_nonneg m]

private theorem average_subset {s required : Finset ℕ} (sub : required ⊆ s) (rate : ℕ → ℝ) :
    average s rate (fun t => if required ⊆ t then 1 else 0) = ∏ p ∈ required, rate p := by
  classical
  induction s using Finset.induction_on generalizing required with
  | empty =>
    have eq := Finset.subset_empty.mp sub
    simp [eq, average_empty]
  | insert r s hr ih =>
    rw [average_insert hr]
    by_cases rm : r ∈ required
    · let remaining := required.erase r
      have smaller : remaining ⊆ s := by
        intro p hp
        obtain ⟨different, member⟩ := Finset.mem_erase.mp hp
        exact (Finset.mem_insert.mp (sub member)).resolve_left different
      have zero : average s rate (fun t => if required ⊆ t then 1 else 0) = 0 := by
        refine (average_congr s rate (g := fun _ => 0) ?_).trans (average_const s rate 0)
        exact fun t ht => if_neg (fun h => hr (ht (h rm)))
      have step : average s rate (fun t => if required ⊆ insert r t then 1 else 0) =
          ∏ p ∈ remaining, rate p := by
        refine (average_congr s rate (g := fun t => if remaining ⊆ t then 1 else 0) ?_).trans
          (ih smaller)
        intro t _
        have equivalence : required ⊆ insert r t ↔ remaining ⊆ t := by
          constructor
          · intro h p hp
            obtain ⟨different, member⟩ := Finset.mem_erase.mp hp
            exact (Finset.mem_insert.mp (h member)).resolve_left different
          · intro h p hp
            by_cases eq : p = r
            · exact Finset.mem_insert.mpr (Or.inl eq)
            · exact Finset.mem_insert_of_mem (h (Finset.mem_erase.mpr ⟨eq, hp⟩))
        simp only [equivalence]
      rw [zero, step, mul_zero, zero_add, ← Finset.prod_insert (Finset.notMem_erase r required)]
      exact Finset.prod_congr (Finset.insert_erase rm) (fun _ _ => rfl)
    · have smaller : required ⊆ s := by
        intro p hp
        exact (Finset.mem_insert.mp (sub hp)).resolve_left (fun eq => rm (eq ▸ hp))
      have unchanged : average s rate (fun t => if required ⊆ insert r t then 1 else 0) =
          average s rate (fun t => if required ⊆ t then 1 else 0) := by
        apply average_congr
        intro t _
        have equivalence : required ⊆ insert r t ↔ required ⊆ t := by
          constructor
          · intro h p hp
            exact (Finset.mem_insert.mp (h hp)).resolve_left (fun eq => rm (eq ▸ hp))
          · exact fun h p hp => Finset.mem_insert_of_mem (h hp)
        simp only [equivalence]
      rw [unchanged, ih smaller]
      ring

private theorem average_prime_indicator_product {ι : Type*} {s : Finset ℕ} (t : Finset ι)
    (prime : ι → ℕ) (sub : t.image prime ⊆ s) :
    average s (fun r => 1/(r:ℝ))
      (fun selected => ∏ i ∈ t, (if prime i ∈ selected then (1:ℝ) else 0)) =
    1/(((t.image prime).prod id:ℕ):ℝ) := by
  calc
    _ = average s (fun r => 1/(r:ℝ))
          (fun selected => if t.image prime ⊆ selected then 1 else 0) := by
      apply average_congr
      intro selected _
      by_cases covered : t.image prime ⊆ selected
      · rw [if_pos covered]
        exact Finset.prod_eq_one fun i hi => if_pos (covered (Finset.mem_image_of_mem prime hi))
      · rw [if_neg covered]
        obtain ⟨i, hi, outside⟩ : ∃ i ∈ t, prime i ∉ selected := by
          by_contra! all
          exact covered (by
            intro p hp
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
            exact all i hi)
        exact Finset.prod_eq_zero hi (if_neg outside)
    _ = ∏ r ∈ t.image prime, 1/(r:ℝ) := average_subset sub _
    _ = _ := by simp only [one_div, Finset.prod_inv_distrib, Nat.cast_prod, id_eq]

private theorem average_sum {ι : Type*} (s : Finset ℕ) (rate : ℕ → ℝ) (v : Finset ι)
    (g : ι → Finset ℕ → ℝ) :
    average s rate (fun t => ∑ i ∈ v, g i t) = ∑ i ∈ v, average s rate (g i) := by
  simp only [average, Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem average_shifted_prime_product {ι : Type*} [DecidableEq ι]
    {s : Finset ℕ} (v : Finset ι) (prime : ι → ℕ) (weight : ι → ℝ)
    (sub : ∀ i ∈ v, prime i ∈ s) :
    average s (fun r => 1/(r:ℝ))
      (fun selected => ∏ i ∈ v, ((if prime i ∈ selected then (1:ℝ) else 0) + weight i)) =
        ∑ t ∈ v.powerset, (∏ i ∈ v \ t, weight i)/(((t.image prime).prod id:ℕ):ℝ) := by
  simp_rw [Finset.prod_add _ _ v]
  rw [average_sum]
  apply Finset.sum_congr rfl
  intro t ht
  have img : t.image prime ⊆ s := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    exact sub i (Finset.mem_powerset.mp ht hi)
  let coeff : ℝ := ∏ i ∈ v \ t, weight i
  change average s (fun r => 1/(r:ℝ))
    (fun selected => (∏ i ∈ t, (if prime i ∈ selected then (1:ℝ) else 0))*coeff) = _
  conv_lhs => arg 3; intro selected; rw [mul_comm]
  rw [average_smul, average_prime_indicator_product t prime img]
  ring

/-- Finite fourth-moment bound for the number of prime divisors in a specified set. -/
theorem divisibility_fourth_moment_bound (X : ℕ) (s : Finset ℕ)
    (primes : ∀ p ∈ s, p.Prime) :
    (∑ k ∈ Finset.range X,
      ((∑ p ∈ s, (if p ∣ k+1 then (1:ℝ) else 0))-(∑ p ∈ s, 1/(p:ℝ)))^4) ≤
      (X:ℝ)*((∑ p ∈ s, 1/(p:ℝ)) + 3*(∑ p ∈ s, 1/(p:ℝ))^2) + 16*(s.card:ℝ)^4 := by
  classical
  let rate (p : ℕ) : ℝ := 1/(p:ℝ)
  let μ := ∑ p ∈ s, rate p
  let tuples := Fintype.piFinset (fun _ : Fin 4 => s)
  let actual (a : Fin 4 → ℕ) (k : ℕ) : ℝ :=
    ∏ i : Fin 4, ((if a i ∣ k+1 then (1:ℝ) else 0)-rate (a i))
  let model (a : Fin 4 → ℕ) (t : Finset ℕ) : ℝ :=
    ∏ i : Fin 4, ((if a i ∈ t then (1:ℝ) else 0)-rate (a i))
  change (∑ k ∈ Finset.range X, ((∑ p ∈ s, (if p ∣ k+1 then (1:ℝ) else 0))-μ)^4) ≤
    (X:ℝ)*(μ+3*μ^2)+16*(s.card:ℝ)^4
  have rates (p : ℕ) (hp : p ∈ s) : 0 ≤ rate p ∧ rate p ≤ 1 := by
    have large : 1 < (p:ℝ) := by exact_mod_cast (primes p hp).one_lt
    unfold rate
    exact ⟨by positivity, (div_le_one (by linarith)).mpr large.le⟩
  have transfer (a : Fin 4 → ℕ) (ha : a ∈ tuples) :
      (∑ k ∈ Finset.range X, actual a k) ≤ (X:ℝ)*average s rate (model a)+16 := by
    have member (i : Fin 4) : a i ∈ s := Fintype.mem_piFinset.mp ha i
    have magnitude (i : Fin 4) : |-rate (a i)| ≤ 1 := by
      rw [abs_neg, abs_of_nonneg (rates _ (member i)).1]
      exact (rates _ (member i)).2
    have raw := EnotsWolleyCofactors.divisibility_product_transfer X
      (Finset.univ : Finset (Fin 4)) a (fun i => -rate (a i))
      (fun i _ => primes _ (member i)) (fun i _ => magnitude i)
    have expectation := average_shifted_prime_product (Finset.univ : Finset (Fin 4)) a
      (fun i => -rate (a i)) (fun i _ => member i)
    have sixteen : (2:ℝ)^(Finset.univ : Finset (Fin 4)).card = 16 := by norm_num
    rw [← expectation, sixteen] at raw
    have error : (∑ k ∈ Finset.range X, actual a k) - (X:ℝ)*average s rate (model a) ≤ 16 := by
      simpa only [actual, model, rate, sub_eq_add_neg] using (abs_le.mp raw).2
    linarith
  have expansion (k : ℕ) :
      ((∑ p ∈ s, (if p ∣ k+1 then (1:ℝ) else 0))-μ)^4 = ∑ a ∈ tuples, actual a k := by
    unfold μ
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_pow' s (fun p => (if p ∣ k+1 then (1:ℝ) else 0)-rate p) 4
  have expectationExpansion :
      average s rate (fun t => (centered s rate t)^4) = ∑ a ∈ tuples, average s rate (model a) := by
    calc
      _ = average s rate (fun t => ∑ a ∈ tuples, model a t) := by
        apply average_congr
        intro t ht
        have filter : s.filter (fun p => p ∈ t) = t := by
          ext p
          exact ⟨fun hp => (Finset.mem_filter.mp hp).2, fun hp => Finset.mem_filter.mpr ⟨ht hp, hp⟩⟩
        have count : (∑ p ∈ s, (if p ∈ t then (1:ℝ) else 0)) = (t.card:ℝ) := by
          rw [← Finset.sum_filter, filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [centered, ← count, ← Finset.sum_sub_distrib]
        exact Finset.sum_pow' s (fun p => (if p ∈ t then (1:ℝ) else 0)-rate p) 4
      _ = _ := average_sum s rate tuples model
  have card : (tuples.card:ℝ) = (s.card:ℝ)^4 := by
    simp [tuples]
  calc
    _ = ∑ a ∈ tuples, ∑ k ∈ Finset.range X, actual a k := by
      simp only [expansion]
      rw [Finset.sum_comm]
    _ ≤ ∑ a ∈ tuples, ((X:ℝ)*average s rate (model a)+16) := Finset.sum_le_sum transfer
    _ = (X:ℝ)*average s rate (fun t => (centered s rate t)^4)+16*(s.card:ℝ)^4 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← expectationExpansion,
        Finset.sum_const, nsmul_eq_mul, card]
      ring
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left (centered_moment_bounds s rate rates).2.2 (Nat.cast_nonneg X)) le_rfl

end EnotsWolleyBernoulli

#print axioms EnotsWolleyBernoulli.centered_moment_bounds
#print axioms EnotsWolleyBernoulli.divisibility_fourth_moment_bound
