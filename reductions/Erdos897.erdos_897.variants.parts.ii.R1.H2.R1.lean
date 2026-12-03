import OMAReductions.R_Erdos897_erdos_897_variants_parts_ii_R1
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Nat.Factorial.Basic

-- Credit: @ariseintelligence

open Set

namespace Erdos897Signed

private theorem stepAbove {t d : ℝ} (ht : t ≤ 0) (hd : 0 < d) :
    ∃ k : ℕ, 0 < t + k * d ∧ t + k * d ≤ d := by
  have hz : 0 ≤ -t / d := div_nonneg (neg_nonneg.mpr ht) hd.le
  let k := ⌊-t / d⌋₊
  have hle := Nat.floor_le hz
  have hlt := Nat.lt_floor_add_one (-t / d)
  have hle' := (le_div_iff₀ hd).mp hle
  have hlt' := (div_lt_iff₀ hd).mp hlt
  refine ⟨k + 1, ?_, ?_⟩ <;> push_cast <;> change _ at * <;> linarith

/-- A sufficiently small positive step from opposing weights moves any initial value
into a prescribed interval, with natural coefficients at least the supplied bound. -/
theorem positive_small_signed_sum_of_step {α β ε : ℝ} (ha : 0 < α)
    {a₀ b₀ : ℕ} (hpos : 0 < (b₀ : ℝ) * β - (a₀ : ℝ) * α)
    (hsmall : (b₀ : ℝ) * β - (a₀ : ℝ) * α < ε) (c : ℝ) (N : ℕ) :
    ∃ a b : ℕ, N ≤ a ∧ N ≤ b ∧ 0 < c + b * β - a * α ∧ c + b * β - a * α < ε := by
  let t := c + (N : ℝ) * β - (N : ℝ) * α
  let m := ⌊max (t / α) 0⌋₊ + 1
  have hm₀ : t / α < (m : ℝ) := by
    dsimp [m]
    rw [Nat.cast_add, Nat.cast_one]
    exact (le_max_left _ _).trans_lt (Nat.lt_floor_add_one _)
  have hm : t - (m : ℝ) * α ≤ 0 := by linarith [(div_lt_iff₀ ha).mp hm₀]
  obtain ⟨k, hkpos, hkmax⟩ := stepAbove hm hpos
  have hval : c + ((N + k * b₀ : ℕ) : ℝ) * β - ((N + m + k * a₀ : ℕ) : ℝ) * α =
      t - (m : ℝ) * α + (k : ℝ) * ((b₀ : ℝ) * β - (a₀ : ℝ) * α) := by
    dsimp [t]
    push_cast
    ring
  refine ⟨N + m + k * a₀, N + k * b₀, by omega, by omega, ?_, ?_⟩
  · rwa [hval]
  · rw [hval]
    exact hkmax.trans_lt hsmall

/-- Opposite real weights with irrational ratio can approximate any real value from above
with both natural coefficients as large as prescribed. -/
theorem positive_small_signed_sum {α β ε : ℝ} (ha : 0 < α) (hb : 0 < β)
    (hirr : Irrational (β / α)) (he : 0 < ε) (c : ℝ) (N : ℕ) :
    ∃ a b : ℕ, N ≤ a ∧ N ≤ b ∧ 0 < c + b * β - a * α ∧ c + b * β - a * α < ε := by
  let δ := min α (min β (ε / 2))
  have hd : 0 < δ := by dsimp [δ]; positivity
  have hda : δ ≤ α := min_le_left _ _
  have hdb : δ ≤ β := (min_le_right _ _).trans (min_le_left _ _)
  have hde : δ ≤ ε / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hDense := (dense_addSubgroupClosure_pair_iff (a := β) (b := α)).mpr hirr
  obtain ⟨x, hx, hxcl⟩ := hDense.inter_open_nonempty (Ioo 0 δ) isOpen_Ioo (nonempty_Ioo.mpr hd)
  obtain ⟨u, v, heq⟩ := AddSubgroup.mem_closure_pair.mp hxcl
  have hval : (u : ℝ) * β + (v : ℝ) * α = x := by simpa only [zsmul_eq_mul] using heq
  have hxa := hx.2.trans_le hda
  have hxb := hx.2.trans_le hdb
  let t := c + (N : ℝ) * β - (N : ℝ) * α
  by_cases hu : 0 ≤ u
  · have hv : v ≤ 0 := by
      by_contra! hv
      have hc : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ v by omega)
      have huc : 0 ≤ (u : ℝ) := by exact_mod_cast hu
      have h1 := mul_le_mul_of_nonneg_right hc ha.le
      have h2 := mul_nonneg huc hb.le
      linarith
    let p := u.toNat
    let q := (-v).toNat
    have hp : (p : ℝ) = u := by exact_mod_cast Int.toNat_of_nonneg hu
    have hq : (q : ℝ) = -v := by exact_mod_cast Int.toNat_of_nonneg (neg_nonneg.mpr hv)
    have hstep : (p : ℝ) * β - (q : ℝ) * α = x := by rw [hp, hq]; push_cast; linarith
    refine positive_small_signed_sum_of_step ha (hstep ▸ hx.1) ?_ c N
    rw [hstep]
    linarith [hx.2]
  · have hv : 0 ≤ v := by
      by_contra! hv
      have huc : (u : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt (lt_of_not_ge hu))
      have hvc : (v : ℝ) ≤ 0 := by exact_mod_cast hv.le
      have h1 := mul_nonpos_of_nonpos_of_nonneg huc hb.le
      have h2 := mul_nonpos_of_nonpos_of_nonneg hvc ha.le
      linarith [hx.1]
    let p := (-u).toNat
    let q := v.toNat
    have hp : (p : ℝ) = -u := by exact_mod_cast Int.toNat_of_nonneg (neg_nonneg.mpr (le_of_lt (lt_of_not_ge hu)))
    have hq : (q : ℝ) = v := by exact_mod_cast Int.toNat_of_nonneg hv
    have hstep : (p : ℝ) * β - (q : ℝ) * α = -x := by rw [hp, hq]; push_cast; linarith
    let m := ⌊max ((ε / 2 - t) / β) 0⌋₊ + 1
    have hm₀ : (ε / 2 - t) / β < (m : ℝ) := by
      dsimp [m]
      rw [Nat.cast_add, Nat.cast_one]
      exact (le_max_left _ _).trans_lt (Nat.lt_floor_add_one _)
    have hm : ε / 2 - (t + (m : ℝ) * β) ≤ 0 := by linarith [(div_lt_iff₀ hb).mp hm₀]
    obtain ⟨k, hkpos, hkmax⟩ := stepAbove hm hx.1
    have hh : c + ((N + m + k * p : ℕ) : ℝ) * β - ((N + k * q : ℕ) : ℝ) * α =
        t + (m : ℝ) * β - (k : ℝ) * x := by
      rw [← neg_neg x, ← hstep]
      dsimp [t]
      push_cast
      ring
    refine ⟨N + k * q, N + m + k * p, by omega, by omega, ?_, ?_⟩
    · rw [hh]
      linarith [hx.2]
    · rw [hh]
      linarith


end Erdos897Signed

namespace Erdos897Signed

open scoped BigOperators

private theorem value_one (f : ℕ → ℝ)
    (hf : ∀ x y : ℕ, 0 < x → 0 < y → f (x * y) = f x + f y) : f 1 = 0 := by
  have h := hf 1 1 (by decide) (by decide)
  simp only [Nat.one_mul] at h
  linarith

private theorem value_pow (f : ℕ → ℝ)
    (hf : ∀ x y : ℕ, 0 < x → 0 < y → f (x * y) = f x + f y)
    {p : ℕ} (hp : 0 < p) (k : ℕ) : f (p ^ k) = k * f p := by
  induction k with
  | zero => simp [value_one f hf]
  | succ k ih =>
    rw [pow_succ, hf _ _ (Nat.pow_pos hp) hp, ih, Nat.cast_succ]
    ring

private theorem value_nonneg_of_prime_factors (f : ℕ → ℝ)
    (hf : ∀ x y : ℕ, 0 < x → 0 < y → f (x * y) = f x + f y)
    (n : ℕ) (hn : 0 < n) (h : ∀ p : ℕ, p.Prime → p ∣ n → 0 ≤ f p) : 0 ≤ f n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · simp [h1, value_one f hf]
    obtain ⟨p, hp, hpdiv⟩ := Nat.exists_prime_and_dvd h1
    rcases hpdiv with ⟨k, hk⟩
    have hkpos : 0 < k := by
      by_contra! hkzero
      simp [show k = 0 by omega] at hk
      omega
    have hklt : k < n := by
      rw [hk]
      nth_rw 1 [← one_mul k]
      exact Nat.mul_lt_mul_of_pos_right hp.one_lt hkpos
    have head_nonneg := h p hp ⟨k, hk⟩
    have tail_nonneg := ih k hklt hkpos fun q hq hqdiv =>
      h q hq (hqdiv.trans (hk ▸ dvd_mul_left k p))
    rw [hk, hf _ _ hp.pos hkpos]
    exact add_nonneg head_nonneg tail_nonneg

/-- A modulus and a multiple of the negative primes turn small positive signed sums into
large consecutive ratios. The multiplier of the negative primes is the starting point. -/
theorem ratio_witness_of_signed_setup (f : ℕ → ℝ)
    (hf : ∀ x y : ℕ, 0 < x → 0 < y → f (x * y) = f x + f y)
    {m P Q r : ℕ} (hm : 0 < m) (hP : 1 < P) (hQ : 0 < Q) (hr : r.Prime)
    (hm_mod : m ≡ r - 1 [MOD r]) (hP_mod : P ≡ 1 [MOD r]) (hQ_mod : Q ≡ 1 [MOD r])
    (hcover : ∀ s : ℕ, s.Prime → f s < 0 → s ∣ m)
    (C : ℝ) (N : ℕ)
    (hclose : ∃ a b : ℕ, N ≤ b ∧ 0 < f m + b * f P - a * (-f Q) ∧
      f m + b * f P - a * (-f Q) < f r / (max C 0 + 1)) :
    ∃ n ≥ N, C < f (n + 1) / f n := by
  have hC : 0 < max C 0 + 1 := by linarith [le_max_right C 0]
  let ε := f r / (max C 0 + 1)
  obtain ⟨a, b, hb, hpos, hsmall⟩ := hclose
  let n := m * P ^ b * Q ^ a
  have hPb : 0 < P ^ b := Nat.pow_pos (by omega)
  have hQa : 0 < Q ^ a := Nat.pow_pos hQ
  have hn : 0 < n := Nat.mul_pos (Nat.mul_pos hm hPb) hQa
  have mn : m ∣ n := (dvd_mul_right m (P ^ b)).trans (dvd_mul_right _ _)
  have htwo (j : ℕ) : j ≤ 2 ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ]
      have hpos : 0 < (2 : ℕ) ^ j := by positivity
      omega
  have hnN : N ≤ n := by
    calc
      N ≤ b := hb
      _ ≤ 2 ^ b := htwo b
      _ ≤ P ^ b := Nat.pow_le_pow_left (by omega) b
      _ ≤ m * P ^ b := Nat.le_mul_of_pos_left _ hm
      _ ≤ n := Nat.le_mul_of_pos_right _ hQa
  have hfn : f n = f m + (b : ℝ) * f P - (a : ℝ) * (-f Q) := by
    dsimp [n]
    rw [hf _ _ (Nat.mul_pos hm hPb) hQa, hf _ _ hm hPb, value_pow f hf (by omega : 0 < P), value_pow f hf hQ]
    ring
  have hd : r ∣ n + 1 := by
    have hdmod : n ≡ (r - 1) * 1 ^ b * 1 ^ a [MOD r] :=
      (hm_mod.mul (hP_mod.pow b)).mul (hQ_mod.pow a)
    have hs : r - 1 + 1 = r := by have := hr.pos; omega
    have hold : n + 1 ≡ r [MOD r] := by
      simpa [hs] using hdmod.add_right 1
    exact Nat.modEq_zero_iff_dvd.mp (hold.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl r)))
  obtain ⟨k, hk⟩ := hd
  have hkpos : 0 < k := by
    by_contra! hz
    simp [show k = 0 by omega] at hk
  have hk_nonneg : 0 ≤ f k := by
    refine value_nonneg_of_prime_factors f hf k hkpos ?_
    intro p hp hpdiv
    by_contra! hneg
    have hp_n := (hcover p hp hneg).trans mn
    have hp_next : p ∣ n + 1 := hk ▸ hpdiv.trans (dvd_mul_left k r)
    have hpone := Nat.dvd_sub hp_next hp_n
    simp at hpone
    exact hp.ne_one hpone
  have hnu : f r ≤ f (n + 1) := by
    rw [hk, hf _ _ hr.pos hkpos]
    linarith
  have hfpos : 0 < f n := hfn ▸ hpos
  have hfs : f n < ε := hfn ▸ hsmall
  have hmul := (lt_div_iff₀ hC).mp hfs
  have hC_le : C ≤ max C 0 + 1 := by linarith [le_max_left C 0]
  have hleft := mul_le_mul_of_nonneg_right hC_le hfpos.le
  refine ⟨n, hnN, (lt_div_iff₀ hfpos).mpr ?_⟩
  have hswap : (max C 0 + 1) * f n = f n * (max C 0 + 1) := mul_comm _ _
  rw [hswap] at hleft
  exact (hleft.trans_lt hmul).trans_le hnu

/-- A signed step small enough for the chosen positive prime yields a large ratio
when the set of negative primes is finite. -/
theorem ratio_witness_of_finite_negative_primes (f : ℕ → ℝ)
    (hf : ∀ x y : ℕ, 0 < x → 0 < y → f (x * y) = f x + f y)
    (hfin : {s : ℕ | s.Prime ∧ f s < 0}.Finite)
    {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hfp : 0 < f p) (hfq : f q < 0) (hfr : 0 < f r) (hrp : r ≠ p)
    (C : ℝ) (N : ℕ)
    (hstep : ∃ a b : ℕ, 0 < (b : ℝ) * f p - (a : ℝ) * (-f q) ∧
      ((r - 1 : ℕ) : ℝ) * ((b : ℝ) * f p - (a : ℝ) * (-f q)) <
        f r / (max C 0 + 1)) :
    ∃ n ≥ N, C < f (n + 1) / f n := by
  let s := hfin.toFinset
  let u := ∏ t ∈ s, t
  have hs (t : ℕ) : t ∈ s ↔ t.Prime ∧ f t < 0 := hfin.mem_toFinset
  have hu : 0 < u := Finset.prod_pos fun t ht => ((hs t).mp ht).1.pos
  have hru : ¬ r ∣ u := by
    intro h
    obtain ⟨t, ht, hd⟩ := ((Nat.prime_iff.mp hr).dvd_finsetProd_iff (fun t : ℕ => t)).mp h
    have ht' := (hs t).mp ht
    have heq := (Nat.prime_dvd_prime_iff_eq hr ht'.1).mp hd
    rw [← heq] at ht'
    exact ht'.2.not_gt hfr
  have hrq : r ≠ q := by
    intro h
    rw [← h] at hfq
    exact hfq.not_gt hfr
  have hPmod : p ^ (r - 1) ≡ 1 [MOD r] :=
    Nat.ModEq.pow_card_sub_one_eq_one hr ((hr.coprime_iff_not_dvd.mpr
      (fun h => hrp ((Nat.prime_dvd_prime_iff_eq hr hp).mp h))).symm)
  have hQmod : q ^ (r - 1) ≡ 1 [MOD r] :=
    Nat.ModEq.pow_card_sub_one_eq_one hr ((hr.coprime_iff_not_dvd.mpr
      (fun h => hrq ((Nat.prime_dvd_prime_iff_eq hr hq).mp h))).symm)
  have humod : u ^ (r - 1) ≡ 1 [MOD r] :=
    Nat.ModEq.pow_card_sub_one_eq_one hr ((hr.coprime_iff_not_dvd.mpr hru).symm)
  let m := (r - 1) * u ^ (r - 1)
  have hr1 : 0 < r - 1 := by have := hr.one_lt; omega
  have hm : 0 < m := Nat.mul_pos hr1 (Nat.pow_pos hu)
  have hmmod : m ≡ r - 1 [MOD r] := by
    simpa [m] using humod.mul_left (r - 1)
  have hcover : ∀ t : ℕ, t.Prime → f t < 0 → t ∣ m := by
    intro t ht hft
    have htu : t ∣ u := Finset.dvd_prod_of_mem (fun t : ℕ => t) ((hs t).mpr ⟨ht, hft⟩)
    have hpow : t ∣ u ^ (r - 1) := dvd_pow htu hr1.ne'
    exact hpow.trans (dvd_mul_left _ _)
  have hr1cast : 0 < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast hr1
  obtain ⟨a₀, b₀, hpos, hsmall⟩ := hstep
  have hscaled : (b₀ : ℝ) * f (p ^ (r - 1)) - (a₀ : ℝ) * (-f (q ^ (r - 1))) =
      ((r - 1 : ℕ) : ℝ) * ((b₀ : ℝ) * f p - (a₀ : ℝ) * (-f q)) := by
    rw [value_pow f hf hp.pos, value_pow f hf hq.pos]
    ring
  have hfq' : -f (q ^ (r - 1)) > 0 := by
    rw [value_pow f hf hq.pos]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg hr1cast hfq)
  obtain ⟨a, b, _, hb, hpos', hsmall'⟩ :=
    positive_small_signed_sum_of_step hfq'
      (show 0 < (b₀ : ℝ) * f (p ^ (r - 1)) - (a₀ : ℝ) * (-f (q ^ (r - 1))) by
        rw [hscaled]; exact mul_pos hr1cast hpos)
      (hscaled.symm ▸ hsmall) (f m) N
  exact ratio_witness_of_signed_setup f hf hm (one_lt_pow₀ hp.one_lt hr1.ne')
    (Nat.pow_pos hq.pos) hr hmmod hPmod hQmod hcover C N ⟨a,b,hb,hpos',hsmall'⟩

/-- The signed case under finitely many negative primes and an irrational ratio between
one positive and one negative prime weight. -/
theorem ratio_unbounded_of_finite_negative_primes (f : ℕ → ℝ)
    (hf : ∀ x y : ℕ, 0 < x → 0 < y → f (x * y) = f x + f y)
    (hfin : {s : ℕ | s.Prime ∧ f s < 0}.Finite)
    {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hfp : 0 < f p) (hfq : f q < 0) (hfr : 0 < f r) (hrp : r ≠ p)
    (hirr : Irrational (f p / (-f q))) (C : ℝ) (N : ℕ) :
    ∃ n ≥ N, C < f (n + 1) / f n := by
  apply ratio_witness_of_finite_negative_primes f hf hfin hp hq hr hfp hfq hfr hrp C N
  have hr1 : 0 < r - 1 := by have := hr.one_lt; omega
  have hr1cast : 0 < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast hr1
  have hC : 0 < max C 0 + 1 := by linarith [le_max_right C 0]
  let ε := f r / (max C 0 + 1)
  have hε : 0 < ε := div_pos hfr hC
  obtain ⟨a, b, _, _, hpos, hsmall⟩ :=
    positive_small_signed_sum (neg_pos.mpr hfq) hfp hirr (div_pos hε hr1cast) 0 0
  refine ⟨a, b, by simpa only [zero_add] using hpos, ?_⟩
  rw [mul_comm]
  apply (lt_div_iff₀ hr1cast).mp
  simpa only [zero_add] using hsmall


end Erdos897Signed

namespace Erdos897Signed



theorem ratio_unbounded_of_normalized_weights (f : ℕ → ℝ)
    (hf : ∀ x y : ℕ, 0 < x → 0 < y → f (x * y) = f x + f y)
    (hunbounded : ∀ K : ℝ, ∃ r : ℕ, r.Prime ∧ K * Real.log r < f r)
    (hfinite : (({p : ℕ | p.Prime ∧ f p < 0} : Set ℕ)).Finite) (hirrational : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 0 < f p ∧ f q < 0 ∧ Irrational (f p / (-f q)))) :
    ∀ (C : ℝ) (N : ℕ), ∃ n ≥ N, C < f (n + 1) / f n := by
  obtain ⟨p, q, hp, hq, hfp, hfq, hirr⟩ := hirrational
  let K := max (f p / Real.log p) 0
  have hK : 0 ≤ K := le_max_right _ _
  obtain ⟨r, hr, hbig⟩ := hunbounded K
  have log_pos (s : ℕ) (hs : s.Prime) : 0 < Real.log s := by
    apply Real.log_pos
    exact_mod_cast hs.one_lt
  have hfr : 0 < f r := (mul_nonneg hK (log_pos r hr).le).trans_lt hbig
  have hne : r ≠ p := by
    intro he
    subst r
    have hsmall := mul_le_mul_of_nonneg_right (le_max_left (f p / Real.log p) 0) (log_pos p hp).le
    rw [div_mul_cancel₀ _ (log_pos p hp).ne'] at hsmall
    exact not_lt_of_ge hsmall hbig
  exact ratio_unbounded_of_finite_negative_primes f hf hfinite hp hq hr hfp hfq hfr hne hirr

end Erdos897Signed

namespace Erdos897Signed

/-- The positive step generated by a rational ratio is the negative weight's magnitude
divided by the reduced denominator. Bézout coefficients can be shifted to natural exponents. -/
theorem positive_step_of_rational_ratio {α β : ℝ} (ha : 0 < α) (hb : 0 < β)
    (x : ℚ) (hx : β / α = (x : ℝ)) :
    ∃ a b : ℕ, (b : ℝ) * β - (a : ℝ) * α = α / (x.den : ℝ) := by
  have hxReal : 0 < (x : ℝ) := hx ▸ div_pos hb ha
  have hxPos : 0 < x := by exact_mod_cast hxReal
  have hxNum : 0 < x.num := Rat.num_pos.mpr hxPos
  let n := x.num.natAbs
  let d := x.den
  have hn : 0 < n := by omega
  have hd : 0 < d := x.den_pos
  have hnr : (n : ℝ) = (x.num : ℝ) := by
    exact_mod_cast (show (n : ℤ) = x.num from Int.natAbs_of_nonneg hxNum.le)
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hq : β / α = (n : ℝ) / (d : ℝ) := by
    simpa only [Rat.cast_def, hnr] using hx
  have hw := (div_eq_div_iff ha.ne' hdR.ne').mp hq
  let u := Nat.gcdA n d
  let v := Nat.gcdB n d
  have hbez : (1 : ℤ) = (n : ℤ) * u + (d : ℤ) * v := by
    have h := Nat.gcd_eq_gcd_ab n d
    rw [show n.gcd d = 1 from x.reduced] at h
    exact h
  let k : ℤ := (u.natAbs : ℤ) + v.natAbs
  let ai : ℤ := -v + k * n
  let bi : ℤ := u + k * d
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hkₙ : k ≤ k * (n : ℤ) := by
    have h : 1 ≤ (n : ℤ) := by exact_mod_cast hn
    simpa using mul_le_mul_of_nonneg_left h hk
  have hk_d : k ≤ k * (d : ℤ) := by
    have h : 1 ≤ (d : ℤ) := by exact_mod_cast hd
    simpa using mul_le_mul_of_nonneg_left h hk
  have hai : 0 ≤ ai := by
    dsimp [ai]
    have h : v ≤ k := by dsimp [k]; omega
    omega
  have hbi : 0 ≤ bi := by
    dsimp [bi]
    have h : -u ≤ k := by dsimp [k]; omega
    omega
  let a := ai.toNat
  let b := bi.toNat
  have hac : (a : ℤ) = ai := Int.toNat_of_nonneg hai
  have hbc : (b : ℤ) = bi := Int.toNat_of_nonneg hbi
  have hNat : (b : ℤ) * n - (a : ℤ) * d = 1 := by
    rw [hac, hbc]
    calc
      bi * (n : ℤ) - ai * (d : ℤ) = (n : ℤ) * u + (d : ℤ) * v := by
        dsimp [ai, bi]
        ring
      _ = 1 := hbez.symm
  have hReal : (b : ℝ) * n - (a : ℝ) * d = 1 := by exact_mod_cast hNat
  refine ⟨a, b, (eq_div_iff hdR.ne').mpr ?_⟩
  calc
    ((b : ℝ) * β - (a : ℝ) * α) * (d : ℝ) =
        (b : ℝ) * (β * (d : ℝ)) - (a : ℝ) * α * (d : ℝ) := by ring
    _ = ((b : ℝ) * (n : ℝ) - (a : ℝ) * (d : ℝ)) * α := by rw [hw]; ring
    _ = α := by rw [hReal, one_mul]

/-- The finite-negative-prime case with unbounded reduced denominators relative to a fixed
negative prime. The positive prime used to bound the numerator can be fixed in advance. -/
theorem ratio_unbounded_of_unbounded_denominators (f : ℕ → ℝ)
    (hf : ∀ x y : ℕ, 0 < x → 0 < y → f (x * y) = f x + f y)
    (hfin : (({p : ℕ | p.Prime ∧ f p < 0} : Set ℕ)).Finite)
    {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hfq : f q < 0) (hfr : 0 < f r)
    (hden : ∀ D : ℕ, ∃ p : ℕ, p.Prime ∧ 0 < f p ∧
      ∃ x : ℚ, f p / (-f q) = (x : ℝ) ∧ D < x.den)
    (C : ℝ) (N : ℕ) : ∃ n ≥ N, C < f (n + 1) / f n := by
  let α := -f q
  let ε := f r / (max C 0 + 1)
  have ha : 0 < α := neg_pos.mpr hfq
  have hC : 0 < max C 0 + 1 := by linarith [le_max_right C 0]
  have hε : 0 < ε := div_pos hfr hC
  obtain ⟨D, hD⟩ := exists_nat_gt (((r - 1 : ℕ) : ℝ) * α / ε)
  have hchoose : ∃ p : ℕ, p.Prime ∧ 0 < f p ∧ r ≠ p ∧
      ∃ x : ℚ, f p / (-f q) = (x : ℝ) ∧ D < x.den := by
    by_cases hrRat : ∃ y : ℚ, f r / (-f q) = (y : ℝ)
    · obtain ⟨y, hy⟩ := hrRat
      obtain ⟨p, hp, hfp, x, hx, hxd⟩ := hden (max D y.den)
      refine ⟨p, hp, hfp, ?_, x, hx, (le_max_left _ _).trans_lt hxd⟩
      intro heq
      subst p
      have hyx : y = x := by exact_mod_cast (hy.symm.trans hx)
      rw [← hyx] at hxd
      exact not_lt_of_ge (le_max_right _ _) hxd
    · obtain ⟨p, hp, hfp, x, hx, hxd⟩ := hden D
      refine ⟨p, hp, hfp, ?_, x, hx, hxd⟩
      intro heq
      subst p
      exact hrRat ⟨x, hx⟩
  obtain ⟨p, hp, hfp, hrp, x, hx, hdx⟩ := hchoose
  obtain ⟨a, b, hstep⟩ := positive_step_of_rational_ratio ha hfp x hx
  apply ratio_witness_of_finite_negative_primes f hf hfin hp hq hr hfp hfq hfr hrp C N
  have hd : 0 < (x.den : ℝ) := by exact_mod_cast x.den_pos
  refine ⟨a, b, by rw [hstep]; exact div_pos ha hd, ?_⟩
  change ((r - 1 : ℕ) : ℝ) * ((b : ℝ) * f p - (a : ℝ) * α) < ε
  rw [hstep, ← mul_div_assoc]
  apply (div_lt_iff₀ hd).mpr
  have hs : (((r - 1 : ℕ) : ℝ) * α / ε) < (x.den : ℝ) :=
    hD.trans (by exact_mod_cast hdx)
  simpa only [mul_comm ε] using (div_lt_iff₀ hε).mp hs


end Erdos897Signed

namespace Erdos897Signed

private theorem exists_rat_ratio_of_no_irrational_pair (f : ℕ → ℝ)
    (hirr : ¬ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 0 < f p ∧ f q < 0 ∧ Irrational (f p / (-f q)))) {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hfp : 0 < f p) (hfq : f q < 0) :
    ∃ x : ℚ, f p / (-f q) = (x : ℝ) := by
  have ht : ¬ Irrational (f p / (-f q)) := fun h => hirr ⟨p,q,hp,hq,hfp,hfq,h⟩
  simpa only [Irrational, not_not, Set.mem_range, eq_comm] using ht

/-- Bounded reduced denominators place all prime weights in a common integer lattice. -/
theorem prime_weights_on_lattice_of_bounded_denominators (f : ℕ → ℝ) {α : ℝ} (ha : 0 < α)
    (D : ℕ) (hden : ∀ p, p.Prime → ∃ x : ℚ, f p / α = (x : ℝ) ∧ x.den ≤ D) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p, p.Prime → ∃ z : ℤ, f p = (z : ℝ) * δ := by
  have hD : 0 < (D.factorial : ℝ) := by exact_mod_cast D.factorial_pos
  refine ⟨α / (D.factorial : ℝ), div_pos ha hD, ?_⟩
  intro p hp
  obtain ⟨x, hx, hb⟩ := hden p hp
  obtain ⟨k, hk⟩ := Nat.dvd_factorial x.den_pos hb
  have hd : (x.den : ℝ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have hkr : (D.factorial : ℝ) = (x.den : ℝ) * (k : ℝ) := by exact_mod_cast hk
  have hk0 : (k : ℝ) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hkr
    exact hD.ne' hkr
  refine ⟨x.num * (k : ℤ), ?_⟩
  calc
    f p = (x : ℝ) * α := (div_eq_iff ha.ne').mp hx
    _ = ((x.num * (k : ℤ) : ℤ) : ℝ) * (α / (D.factorial : ℝ)) := by
      rw [Rat.cast_def, Int.cast_mul, Int.cast_natCast, hkr]
      field_simp

/-- Under finitely many negative primes, the unresolved signed case can be restricted
to weights lying in a single integer lattice. -/
theorem signed_case_split_on_lattice (f : ℕ → ℝ)
    (hf : ∀ a b : ℕ, 0 < a → 0 < b → f (a * b) = f a + f b)
    (hneg : ∃ q, q.Prime ∧ f q < 0)
    (hunbounded : ∀ K : ℝ, ∃ p : ℕ, p.Prime ∧ K * Real.log p < f p)
    (infinite_case : (({p : ℕ | p.Prime ∧ f p < 0} : Set ℕ)).Infinite →
      ∀ (C : ℝ) (N : ℕ), ∃ n ≥ N, C < f (n + 1) / f n)
    (lattice_case : (({p : ℕ | p.Prime ∧ f p < 0} : Set ℕ)).Finite →
      (∃ δ : ℝ, 0 < δ ∧ ∀ p : ℕ, p.Prime → ∃ z : ℤ, f p = (z : ℝ) * δ) →
      ∀ (C : ℝ) (N : ℕ), ∃ n ≥ N, C < f (n + 1) / f n) :
    ∀ (C : ℝ) (N : ℕ), ∃ n ≥ N, C < f (n + 1) / f n := by
  by_cases hfin : (({p : ℕ | p.Prime ∧ f p < 0} : Set ℕ)).Finite
  · by_cases hirr : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 0 < f p ∧ f q < 0 ∧ Irrational (f p / (-f q)))
    · exact ratio_unbounded_of_normalized_weights f hf hunbounded hfin hirr
    obtain ⟨q, hq, hfq⟩ := hneg
    obtain ⟨r, hr, hfr⟩ := hunbounded 0
    have hfr' : 0 < f r := by simpa only [zero_mul] using hfr
    let α := -f q
    have ha : 0 < α := neg_pos.mpr hfq
    by_cases hmany : ∀ D : ℕ, ∃ p : ℕ, p.Prime ∧ 0 < f p ∧
      ∃ x : ℚ, f p / α = (x : ℝ) ∧ D < x.den
    · exact ratio_unbounded_of_unbounded_denominators f hf hfin hq hr hfq hfr' hmany
    obtain ⟨D, hD⟩ := not_forall.mp hmany
    obtain ⟨y, hy⟩ := exists_rat_ratio_of_no_irrational_pair f hirr hr hq hfr' hfq
    let S := hfin.toFinset
    have hS (p : ℕ) : p ∈ S ↔ p.Prime ∧ f p < 0 := by
      exact hfin.mem_toFinset
    have negative_ratio (p : ℕ) (hp : p ∈ S) : ∃ x : ℚ, f p / α = (x : ℝ) := by
      obtain ⟨hPrime, hfp⟩ := (hS p).mp hp
      obtain ⟨x, hx⟩ := exists_rat_ratio_of_no_irrational_pair f hirr hr hPrime hfr' hfp
      refine ⟨-(y / x), ?_⟩
      have hxR : 0 < (x : ℝ) := hx ▸ div_pos hfr' (neg_pos.mpr hfp)
      rw [Rat.cast_neg, Rat.cast_div, ← hx, ← hy]
      dsimp [α]
      field_simp [hfq.ne, hfp.ne, hfr'.ne']
    classical
    choose x hx using negative_ratio
    let d (p : ℕ) := if hp : p ∈ S then (x p hp).den else 0
    let B := max (max D (S.sup d)) 1
    apply lattice_case hfin
    apply prime_weights_on_lattice_of_bounded_denominators f ha B
    intro p hp
    rcases lt_trichotomy (f p) 0 with hlt | heq | hgt
    · have hpS := (hS p).mpr ⟨hp,hlt⟩
      refine ⟨x p hpS, hx p hpS, ?_⟩
      have hb : d p ≤ S.sup d := Finset.le_sup hpS
      have hb' : (x p hpS).den ≤ S.sup d := by simpa [d, hpS] using hb
      exact hb'.trans ((le_max_right _ _).trans (le_max_left _ _))
    · refine ⟨0, by simp [heq], ?_⟩
      change 1 ≤ B
      exact le_max_right _ _
    · obtain ⟨z, hz⟩ := exists_rat_ratio_of_no_irrational_pair f hirr hp hq hgt hfq
      refine ⟨z, hz, ?_⟩
      have hDb : z.den ≤ D := by
        by_contra! hd
        exact hD ⟨p,hp,hgt,z,hz,hd⟩
      exact hDb.trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact infinite_case hfin


end Erdos897Signed

namespace Erdos897Signed

/-- Completely additive weights on an integer lattice are positive multiples of a
completely additive integer-valued function on the positive integers. -/
theorem integer_model_of_lattice (f : ℕ → ℝ)
    (hf : ∀ a b : ℕ, 0 < a → 0 < b → f (a * b) = f a + f b)
    {δ : ℝ} (hδ : 0 < δ)
    (hprimes : ∀ p : ℕ, p.Prime → ∃ z : ℤ, f p = (z : ℝ) * δ) :
    ∃ g : ℕ → ℤ, (∀ n > 0, f n = (g n : ℝ) * δ) ∧
      (∀ a b : ℕ, 0 < a → 0 < b → g (a * b) = g a + g b) := by
  have h_all (n : ℕ) (hn : 0 < n) : ∃ z : ℤ, f n = (z : ℝ) * δ := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases h1 : n = 1
      · have he := hf 1 1 (by decide) (by decide)
        simp only [Nat.one_mul] at he
        exact ⟨0, by simp [h1]; linarith⟩
      obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd h1
      obtain ⟨k, hk⟩ := hpn
      have hkpos : 0 < k := by
        by_contra! h
        simp [show k = 0 by omega] at hk
        omega
      have hklt : k < n := by
        rw [hk]
        nth_rw 1 [← one_mul k]
        exact Nat.mul_lt_mul_of_pos_right hp.one_lt hkpos
      obtain ⟨x, hx⟩ := hprimes p hp
      obtain ⟨y, hy⟩ := ih k hklt hkpos
      exact ⟨x + y, by rw [hk, hf p k hp.pos hkpos, hx, hy, Int.cast_add, add_mul]⟩
  classical
  let g (n : ℕ) : ℤ := if hn : 0 < n then Classical.choose (h_all n hn) else 0
  have hg (n : ℕ) (hn : 0 < n) : f n = (g n : ℝ) * δ := by
    simpa only [g, dif_pos hn] using Classical.choose_spec (h_all n hn)
  refine ⟨g, hg, ?_⟩
  intro a b ha hb
  have heq : (g (a * b) : ℝ) * δ = ((g a : ℝ) + (g b : ℝ)) * δ := by
    rw [← hg _ (Nat.mul_pos ha hb), add_mul, ← hg _ ha, ← hg _ hb, hf a b ha hb]
  have heq' := mul_right_cancel₀ hδ.ne' heq
  exact_mod_cast heq'

/-- Reduction of the signed problem to the infinitely many negative primes case
and the integer-valued case with finitely many negative primes. -/
theorem signed_case_split_on_integers (f : ℕ → ℝ)
    (hf : ∀ a b : ℕ, 0 < a → 0 < b → f (a * b) = f a + f b)
    (hneg : ∃ q, q.Prime ∧ f q < 0)
    (hunbounded : ∀ K : ℝ, ∃ p : ℕ, p.Prime ∧ K * Real.log p < f p)
    (infinite_case : (({p : ℕ | p.Prime ∧ f p < 0} : Set ℕ)).Infinite →
      ∀ (C : ℝ) (N : ℕ), ∃ n ≥ N, C < f (n + 1) / f n)
    (integer_case : ∀ g : ℕ → ℤ,
      (∀ a b : ℕ, 0 < a → 0 < b → g (a * b) = g a + g b) →
      (∃ q, q.Prime ∧ g q < 0) →
      ({q : ℕ | q.Prime ∧ g q < 0} : Set ℕ).Finite →
      (∀ K : ℝ, ∃ p : ℕ, p.Prime ∧ K * Real.log p < (g p : ℝ)) →
      ∀ (C : ℝ) (N : ℕ), ∃ n ≥ N, C < (g (n + 1) : ℝ) / (g n : ℝ)) :
    ∀ (C : ℝ) (N : ℕ), ∃ n ≥ N, C < f (n + 1) / f n := by
  apply signed_case_split_on_lattice f hf hneg hunbounded infinite_case
  intro hfinite hgrid C N
  obtain ⟨δ, hδ, hprimes⟩ := hgrid
  obtain ⟨g, hg, hgadd⟩ := integer_model_of_lattice f hf hδ hprimes
  have hneg_equiv (q : ℕ) (hq : q.Prime) : g q < 0 ↔ f q < 0 := by
    rw [hg q hq.pos]
    constructor
    · intro h
      exact mul_neg_of_neg_of_pos (by exact_mod_cast h) hδ
    · intro h
      have h' : (g q : ℝ) < 0 := by
        by_contra! hnonneg
        exact h.not_ge (mul_nonneg hnonneg hδ.le)
      exact_mod_cast h'
  have hgneg : ∃ q, q.Prime ∧ g q < 0 := by
    obtain ⟨q,hq,hqneg⟩ := hneg
    exact ⟨q,hq,(hneg_equiv q hq).mpr hqneg⟩
  have hgfinite : ({q : ℕ | q.Prime ∧ g q < 0} : Set ℕ).Finite := by
    apply hfinite.subset
    intro q hq
    exact ⟨hq.1,(hneg_equiv q hq.1).mp hq.2⟩
  have hgunbounded : ∀ K : ℝ, ∃ p : ℕ, p.Prime ∧ K * Real.log p < (g p : ℝ) := by
    intro K
    obtain ⟨p,hp,hlarge⟩ := hunbounded (K * δ)
    rw [hg p hp.pos, show (K * δ) * Real.log p = (K * Real.log p) * δ by ring] at hlarge
    refine ⟨p,hp,?_⟩
    by_contra! htoo
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_right htoo hδ.le)) hlarge
  obtain ⟨n, hn, hl⟩ := integer_case g hgadd hgneg hgfinite hgunbounded C (max N 1)
  have hnpos : 0 < n := (le_max_right N 1).trans hn
  refine ⟨n, (le_max_left N 1).trans hn, ?_⟩
  rwa [hg (n + 1) (Nat.succ_pos _), hg n hnpos, mul_div_mul_right _ _ hδ.ne']


end Erdos897Signed

namespace OMA.R_Erdos897_erdos_897_variants_parts_ii_R1_H2_R1

/-- Completely additive real weights with infinitely many negative primes. -/
def H1 : Prop :=
  ∀ f : ℕ → ℝ,
    (∀ a b : ℕ, 0 < a → 0 < b → f (a * b) = f a + f b) →
    (∀ K : ℝ, ∃ p : ℕ, p.Prime ∧ K * Real.log p < f p) →
    ({q : ℕ | q.Prime ∧ f q < 0} : Set ℕ).Infinite →
    ∀ (C : ℝ) (N : ℕ), ∃ n ≥ N, C < f (n + 1) / f n

/-- Completely additive integer weights with a finite nonempty set of negative primes. -/
def H2 : Prop :=
  ∀ g : ℕ → ℤ,
    (∀ a b : ℕ, 0 < a → 0 < b → g (a * b) = g a + g b) →
    (∃ q : ℕ, q.Prime ∧ g q < 0) →
    ({q : ℕ | q.Prime ∧ g q < 0} : Set ℕ).Finite →
    (∀ K : ℝ, ∃ p : ℕ, p.Prime ∧ K * Real.log p < (g p : ℝ)) →
    ∀ (C : ℝ) (N : ℕ), ∃ n ≥ N, C < (g (n + 1) : ℝ) / (g n : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos897_erdos_897_variants_parts_ii_R1.H2 := by
  intro hinfinite hinteger f hadd hneg hunbounded
  exact Erdos897Signed.signed_case_split_on_integers f hadd hneg hunbounded
    (hinfinite f hadd hunbounded) hinteger

end OMA.R_Erdos897_erdos_897_variants_parts_ii_R1_H2_R1
