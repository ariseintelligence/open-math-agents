import Mathlib

namespace EnotsWolleyExchange

open Filter MeasureTheory
open scoped BigOperators Topology

/-- The primes strictly inside a real interval. -/
noncomputable def primesInOpenInterval (a b : ℝ) : Finset ℕ :=
  (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter fun p => p.Prime ∧ (p:ℝ) < b

theorem mem_primesInOpenInterval {a b : ℝ} (aNonneg : 0 ≤ a) (bNonneg : 0 ≤ b) {p : ℕ} :
    p ∈ primesInOpenInterval a b ↔ p.Prime ∧ a < (p:ℝ) ∧ (p:ℝ) < b := by
  rw [primesInOpenInterval, Finset.mem_filter, Finset.mem_Ioc, Nat.floor_lt aNonneg,
    Nat.le_floor_iff bNonneg]
  constructor
  · rintro ⟨⟨lo, _⟩, prime, hi⟩
    exact ⟨prime, lo, hi⟩
  · rintro ⟨prime, lo, hi⟩
    exact ⟨⟨lo, hi.le⟩, prime, hi⟩

private theorem theta_sub_eq_sum_primes {a b : ℝ} (ab : a ≤ b) :
    Chebyshev.theta b-Chebyshev.theta a =
      ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, Real.log (p:ℝ) := by
  have subset : Nat.primesLE ⌊a⌋₊ ⊆ Nat.primesLE ⌊b⌋₊ := by
    intro p hp
    obtain ⟨bound, prime⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨bound.trans (Nat.floor_le_floor ab), prime⟩
  have diff : (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime =
      Nat.primesLE ⌊b⌋₊ \ Nat.primesLE ⌊a⌋₊ := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_sdiff, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨lo, hi⟩, prime⟩
      exact ⟨⟨hi, prime⟩, fun h => (not_le_of_gt lo) h.1⟩
    · rintro ⟨⟨hi, prime⟩, h⟩
      exact ⟨⟨lt_of_not_ge (fun lo => h ⟨lo, prime⟩), hi⟩, prime⟩
  rw [Chebyshev.theta_eq_sum_primesLE, Chebyshev.theta_eq_sum_primesLE, diff]
  linarith [Finset.sum_sdiff (f := fun p : ℕ => Real.log (p:ℝ)) subset]

private theorem theta_error_above
    (pnt : Tendsto (fun x : ℝ => Chebyshev.theta x/x) atTop (𝓝 1))
    {δ : ℝ} (δPos : 0 < δ) :
    ∃ A : ℝ, 0 < A ∧ ∀ x : ℝ, A ≤ x →
      (1-δ)*x ≤ Chebyshev.theta x ∧ Chebyshev.theta x ≤ (1+δ)*x := by
  obtain ⟨T, eventuallyClose⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1 pnt) δ δPos)
  refine ⟨max 1 T, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro x hx
  have pos : 0 < x := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hx)
  have error := eventuallyClose x ((le_max_right _ _).trans hx)
  rw [Real.dist_eq] at error
  obtain ⟨lo, hi⟩ := abs_le.mp error.le
  exact ⟨(le_div_iff₀ pos).mp (by linarith), (div_le_iff₀ pos).mp (by linarith)⟩

/-- At a sufficiently high endpoint, a strict exchange interval has its expected prime supply
up to a uniform arbitrarily small error. -/
theorem outgoing_prime_interval_supply
    (pnt : Tendsto (fun x : ℝ => Chebyshev.theta x/x) atTop (𝓝 1))
    {ε : ℝ} (εPos : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ b : ℝ, M ≤ b →
      (1/4-ε)*b ≤ ((primesInOpenInterval (3*b/4) b).card:ℝ)*Real.log b := by
  let δ := min (1/8:ℝ) (ε/4)
  have δPos : 0 < δ := lt_min (by norm_num) (by positivity)
  have δSmall : δ ≤ 1/8 := min_le_left _ _
  have δErr : δ ≤ ε/4 := min_le_right _ _
  obtain ⟨A, APos, estimate⟩ := theta_error_above pnt δPos
  refine ⟨2*A, by positivity, ?_⟩
  intro b hb
  have bPos : 0 < b := by linarith
  let a := 3*b/4
  let u := (1-δ)*b
  have aLarge : A ≤ a := by dsimp [a]; linarith
  have au : a ≤ u := by
    dsimp [a, u]
    nlinarith [mul_le_mul_of_nonneg_right δSmall bPos.le]
  have ub : u < b := by
    dsimp [u]
    nlinarith [mul_pos δPos bPos]
  have uPos : 0 < u := APos.trans_le (aLarge.trans au)
  have subset : (Finset.Ioc ⌊a⌋₊ ⌊u⌋₊).filter Nat.Prime ⊆ primesInOpenInterval a b := by
    intro p hp
    obtain ⟨within, prime⟩ := Finset.mem_filter.mp hp
    obtain ⟨lo, hi⟩ := Finset.mem_Ioc.mp within
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨lo, hi.trans (Nat.floor_le_floor ub.le)⟩,
      prime, ?_⟩
    exact ((Nat.le_floor_iff uPos.le).mp hi).trans_lt ub
  have coefficient : 1/4-ε ≤ (1-δ)*(1-δ)-(1+δ)*(3/4) := by nlinarith [sq_nonneg δ]
  have lower : (1/4-ε)*b ≤ Chebyshev.theta u-Chebyshev.theta a := by
    calc
      _ ≤ ((1-δ)*(1-δ)-(1+δ)*(3/4))*b :=
        mul_le_mul_of_nonneg_right coefficient bPos.le
      _ = (1-δ)*u-(1+δ)*a := by dsimp [u,a]; ring
      _ ≤ _ := sub_le_sub (estimate u (aLarge.trans au)).1 (estimate a aLarge).2
  calc
    _ ≤ Chebyshev.theta u-Chebyshev.theta a := lower
    _ = ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊u⌋₊).filter Nat.Prime, Real.log (p:ℝ) :=
      theta_sub_eq_sum_primes au
    _ ≤ ∑ p ∈ primesInOpenInterval a b, Real.log (p:ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg subset
      intro p hp _
      have prime := (Finset.mem_filter.mp hp).2.1
      exact Real.log_nonneg (by exact_mod_cast prime.one_lt.le)
    _ ≤ ∑ _ ∈ primesInOpenInterval a b, Real.log b := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨_, prime, hi⟩ := Finset.mem_filter.mp hp
      exact Real.log_le_log (by exact_mod_cast prime.pos) hi.le
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

private noncomputable def primeLog (p : ℕ) : ℝ :=
  if p.Prime then Real.log (p:ℝ) else 0

private theorem theta_as_partial_sum (x : ℝ) :
    Chebyshev.theta x = ∑ j ∈ Finset.Icc 0 ⌊x⌋₊, primeLog j := by
  rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
  rfl

private theorem weighted_prime_interval_formula {a b : ℝ} (aPos : 0 < a) (ab : a ≤ b) :
    (∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, Real.log (p:ℝ)/(p:ℝ)) =
      Chebyshev.theta b/b-Chebyshev.theta a/a +
        ∫ t in Set.Ioc a b, (t^2)⁻¹*Chebyshev.theta t := by
  let f (t : ℝ) := t⁻¹
  have d (t : ℝ) (atLeast : a ≤ t) : HasDerivAt f (-(t^2)⁻¹) t :=
    hasDerivAt_inv (aPos.trans_le atLeast).ne'
  have fd (t : ℝ) (ht : t ∈ Set.Icc a b) : DifferentiableAt ℝ f t :=
    (d t ht.1).differentiableAt
  have derivInt : IntegrableOn (deriv f) (Set.Icc a b) := by
    have cont : ContinuousOn (fun t : ℝ => -(t^2)⁻¹) (Set.Icc a b) :=
      ((continuousOn_id.pow 2).inv₀ (fun t ht => (pow_pos (aPos.trans_le ht.1) _).ne')).neg
    exact (cont.congr (fun t ht => (d t ht.1).deriv)).integrableOn_compact isCompact_Icc
  have formula := sum_mul_eq_sub_sub_integral_mul (c := primeLog) (f := f) aPos.le ab fd derivInt
  simp_rw [← theta_as_partial_sum] at formula
  have sign :
      (∫ t in Set.Ioc a b, deriv f t*Chebyshev.theta t) =
        -(∫ t in Set.Ioc a b, (t^2)⁻¹*Chebyshev.theta t) := by
    rw [← integral_neg]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    change deriv f t*Chebyshev.theta t = -((t^2)⁻¹*Chebyshev.theta t)
    rw [(d t ht.1.le).deriv, neg_mul]
  calc
    _ = ∑ j ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f j*primeLog j := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p _
      by_cases hp : p.Prime
      · simp [primeLog, f, hp, div_eq_mul_inv, mul_comm]
      · simp [primeLog, hp]
    _ = _ := by rw [formula, sign]; unfold f; ring

/-- The incoming weighted sum over the strict interval of ratio four thirds has a uniform
upper bound with arbitrarily small error once its lower endpoint is large. -/
theorem incoming_prime_interval_weight
    (pnt : Tendsto (fun x : ℝ => Chebyshev.theta x/x) atTop (𝓝 1))
    {ε : ℝ} (εPos : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ a : ℝ, M ≤ a →
      (∑ r ∈ primesInOpenInterval a (4*a/3), Real.log (r:ℝ)/(r:ℝ)) ≤ Real.log (4/3)+ε := by
  let L := Real.log (4/3)
  have LNonneg : 0 ≤ L := Real.log_nonneg (by norm_num)
  let δ := ε/(2+L)
  have δPos : 0 < δ := div_pos εPos (by linarith)
  obtain ⟨A, APos, estimate⟩ := theta_error_above pnt δPos
  refine ⟨A, APos, ?_⟩
  intro a aa
  have aPos : 0 < a := APos.trans_le aa
  let b := 4*a/3
  have ab : a ≤ b := by dsimp [b]; linarith
  have bPos : 0 < b := aPos.trans_le ab
  have subset : primesInOpenInterval a b ⊆ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime := by
    intro r hr
    obtain ⟨whereIn, prime, _⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨whereIn, prime⟩
  have endpoint : Chebyshev.theta b/b-Chebyshev.theta a/a ≤ 2*δ := by
    have one := (div_le_iff₀ bPos).mpr (estimate b (aa.trans ab)).2
    have other := (le_div_iff₀ aPos).mpr (estimate a aa).1
    linarith
  have contInv : ContinuousOn (fun t : ℝ => t⁻¹) (Set.Icc a b) :=
    continuousOn_id.inv₀ (fun t ht => (aPos.trans_le ht.1).ne')
  have squareInt : IntegrableOn (fun t : ℝ => (t^2)⁻¹) (Set.Icc a b) := by
    have cont : ContinuousOn (fun t : ℝ => (t^2)⁻¹) (Set.Icc a b) :=
      (continuousOn_id.pow 2).inv₀ (fun t ht => (pow_pos (aPos.trans_le ht.1) _).ne')
    exact cont.integrableOn_compact isCompact_Icc
  have leftCompact : IntegrableOn (fun t : ℝ => (t^2)⁻¹*Chebyshev.theta t) (Set.Icc a b) := by
    simpa only [← theta_as_partial_sum] using integrableOn_mul_sum_Icc (m := 0) primeLog aPos.le squareInt
  have rightCompact : IntegrableOn (fun t : ℝ => (1+δ)*t⁻¹) (Set.Icc a b) :=
    (continuousOn_const.mul contInv).integrableOn_compact isCompact_Icc
  have integralBound : (∫ t in Set.Ioc a b, (t^2)⁻¹*Chebyshev.theta t) ≤ (1+δ)*L := by
    calc
      _ ≤ ∫ t in Set.Ioc a b, (1+δ)*t⁻¹ := by
        apply setIntegral_mono_on (leftCompact.mono_set Set.Ioc_subset_Icc_self)
          (rightCompact.mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioc
        intro t ht
        have tPos := aPos.trans ht.1
        calc
          _ ≤ (t^2)⁻¹*((1+δ)*t) := mul_le_mul_of_nonneg_left
            (estimate t (aa.trans ht.1.le)).2 (by positivity)
          _ = _ := by field_simp [tPos.ne']
      _ = _ := by
        have ratio : b/a = (4/3:ℝ) := by dsimp [b]; field_simp [aPos.ne']
        rw [integral_const_mul, ← intervalIntegral.integral_of_le ab,
          integral_inv_of_pos aPos bPos, ratio]
  calc
    _ ≤ ∑ r ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, Real.log (r:ℝ)/(r:ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg subset
      intro r hr _
      have prime := (Finset.mem_filter.mp hr).2
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast prime.one_lt.le)) (by positivity)
    _ = _ := weighted_prime_interval_formula aPos ab
    _ ≤ 2*δ+(1+δ)*L := add_le_add endpoint integralBound
    _ = _ := by
      have h : δ*(2+L) = ε := (div_mul_cancel₀ ε (by linarith : 2+L ≠ 0))
      linarith only [h]

end EnotsWolleyExchange

#print axioms EnotsWolleyExchange.outgoing_prime_interval_supply
#print axioms EnotsWolleyExchange.incoming_prime_interval_weight
