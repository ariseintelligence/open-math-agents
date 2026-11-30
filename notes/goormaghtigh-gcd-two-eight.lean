import FormalConjectures.Wikipedia.Goormaghtigh
import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Consecutive repunits with gcd two and a shorter length divisible by eight

This covers the normalized gcd-two, unit-multiplier slice of the gap reduction.
First, the endpoint identity gives a congruence modulo the full power of two.
Three successive squarings lift the half-base residue. The base window then
leaves one candidate, which the original endpoint identity excludes modulo
the half-base.
-/

namespace GoormaghtighEvenLengths



private theorem square_lifts (w : ℤ) (r : ℕ) (hw : Odd w)
    (h : (2 : ℤ)^r ∣ w - 1) : (2 : ℤ)^(r + 1) ∣ w^2 - 1 := by
  obtain ⟨k, hk⟩ := hw
  have he : (2 : ℤ) ∣ w + 1 := ⟨k + 1, by linarith⟩
  rw [pow_succ, show w^2 - 1 = (w - 1)*(w + 1) by ring]
  exact mul_dvd_mul h he

private theorem power_lifts_of_eight_dvd {w : ℤ} {r n : ℕ} (hw : Odd w)
    (hn : 8 ∣ n) (h : (2 : ℤ)^r ∣ w - 1) :
    w^n ≡ 1 [ZMOD (2 : ℤ)^(r + 3)] := by
  have h₂ := square_lifts w r hw h
  have h₄ := square_lifts (w^2) (r+1) (hw.pow (n := 2)) h₂
  have h₈ := square_lifts ((w^2)^2) (r+2) ((hw.pow (n := 2)).pow (n := 2)) h₄
  have hmod : (1 : ℤ) ≡ w^8 [ZMOD (2 : ℤ)^(r+3)] := by
    apply Int.modEq_of_dvd
    convert h₈ using 1
    ring
  obtain ⟨k, rfl⟩ := hn
  simpa only [pow_mul, one_pow] using hmod.symm.pow k

/-- A modular consequence of a consecutive-length solution, when the shorter length
is divisible by eight and the base gap is the matching power of two. -/
theorem residue_one_of_eight_dvd {w : ℤ} {n : ℕ} (hw : Odd w) (hn : 8 ∣ n)
    (hn₀ : 8 ≤ n) (heq : w^n * (2*w-1)^2 ≡ 1 [ZMOD (2 : ℤ)^n]) :
    (2 : ℤ)^(n-2) ∣ w-1 := by
  have hcop : IsCoprime (2 : ℤ) w := by
    obtain ⟨k, hk⟩ := hw
    exact ⟨-k, 1, by linarith⟩
  have hstart : (2 : ℤ)^1 ∣ w-1 := by
    obtain ⟨k, hk⟩ := hw
    exact ⟨k, by norm_num; linarith⟩
  have hstep (s : ℕ) (hs : s+3 ≤ n) (h : (2 : ℤ)^s ∣ w-1) :
      (2 : ℤ)^(s+1) ∣ w-1 := by
    have hu := power_lifts_of_eight_dvd hw hn h
    have heq' := heq.of_dvd (pow_dvd_pow (2 : ℤ) hs)
    have hsquare : (2*w-1)^2 ≡ 1 [ZMOD (2 : ℤ)^(s+3)] :=
      (by simpa only [one_mul] using hu.mul_right ((2*w-1)^2) :
        w^n * (2*w-1)^2 ≡ (2*w-1)^2 [ZMOD (2 : ℤ)^(s+3)]).symm.trans heq'
    have hmul : (2 : ℤ)^(s+3) ∣ 4 * (w * (w-1)) := by
      convert hsquare.symm.dvd using 1
      ring
    have hfac : (2 : ℤ)^(s+3) = 4 * (2 : ℤ)^(s+1) := by
      rw [show s+3 = 2+(s+1) by omega, pow_add]
      norm_num
    rw [hfac] at hmul
    exact hcop.pow_left.dvd_of_dvd_mul_left
      (Int.dvd_of_mul_dvd_mul_left (by norm_num : (4 : ℤ) ≠ 0) hmul)
  have hAll (s : ℕ) (hs₁ : 1 ≤ s) (hs₂ : s+2 ≤ n) : (2 : ℤ)^s ∣ w-1 := by
    induction s with
    | zero => omega
    | succ s ih =>
      by_cases hs : s = 0
      · simpa [hs] using hstart
      · exact hstep s (by omega) (ih (by omega) (by omega))
  exact hAll (n-2) (by omega) (by omega)

end GoormaghtighEvenLengths

namespace GoormaghtighEvenLengths

open Goormaghtigh

private theorem endpoint (x n : ℕ) :
    (x : ℤ)^n - 1 = ((x : ℤ)-1)*(repunit x n : ℤ) := by
  simp only [repunit, Nat.cast_sum, Nat.cast_pow]
  rw [mul_comm, geom_sum_mul]

private theorem cross_of_equal {x y m n : ℕ} (h : repunit x m = repunit y n) :
    ((y : ℤ)-1)*((x : ℤ)^m-1) = ((x : ℤ)-1)*((y : ℤ)^n-1) := by
  rw [endpoint x m, endpoint y n, h]
  ring

theorem even_length_congruence {u n : ℕ} (hn : 2 ≤ n) (heven : Even n)
    (h : repunit (2*u) (n+1) = repunit (2*u + 2^n) n) :
    (u : ℤ)^n * (2*(u : ℤ)-1)^2 ≡ 1 [ZMOD (2 : ℤ)^n] := by
  let D : ℤ := (2 : ℤ)^(n-1)
  let v : ℤ := (u : ℤ) + D
  have hD : (2 : ℤ)^n = 2*D := by
    dsimp only [D]
    conv_lhs => rw [show n = (n-1)+1 by omega, pow_succ, mul_comm]
  have hy : ((2*u + 2^n : ℕ) : ℤ) = 2*v := by
    push_cast
    rw [hD]
    dsimp only [v]
    ring
  have hcross := cross_of_equal h
  rw [hy] at hcross
  push_cast at hcross
  have hleft : (2*(u : ℤ))^(n+1) = (2 : ℤ)^n * (2*(u : ℤ)^(n+1)) := by
    rw [mul_pow, pow_succ (2 : ℤ) n]
    ring
  have hright : (2*v)^n = (2 : ℤ)^n * v^n := mul_pow _ _ _
  rw [hleft, hright] at hcross
  have hgap : 2*v - 2*(u : ℤ) = (2 : ℤ)^n := by rw [hD]; dsimp [v]; ring
  have hscaled :
      (2*v-1)*(2*(u : ℤ)^(n+1)) - (2*(u : ℤ)-1)*v^n = 1 := by
    apply mul_left_cancel₀ (pow_ne_zero n (by norm_num : (2 : ℤ) ≠ 0))
    linear_combination hcross + hgap
  have hd_even : (2 : ℤ) ∣ D := by
    simpa only [pow_one] using pow_dvd_pow (2 : ℤ) (show 1 ≤ n-1 by omega)
  have hv₂ : v^2 ≡ (u : ℤ)^2 [ZMOD (2 : ℤ)^n] := by
    obtain ⟨b, hb⟩ := hd_even
    apply Int.modEq_of_dvd
    refine ⟨-((u : ℤ)+b), ?_⟩
    rw [hD, show (u : ℤ)^2 - v^2 = -D * (2*(u : ℤ)+D) by dsimp [v]; ring, hb]
    ring
  have hv : v^n ≡ (u : ℤ)^n [ZMOD (2 : ℤ)^n] := by
    obtain ⟨k, hk⟩ := heven
    have hk' : n = 2*k := by omega
    simpa only [hk', pow_mul] using hv₂.pow k
  have hc : 2*v-1 ≡ 2*(u : ℤ)-1 [ZMOD (2 : ℤ)^n] := by
    apply Int.modEq_of_dvd
    refine ⟨-1, ?_⟩
    rw [hD]
    dsimp only [v]
    ring
  have hmod := (hc.mul_right (2*(u : ℤ)^(n+1))).sub (hv.mul_left (2*(u : ℤ)-1))
  rw [hscaled] at hmod
  convert hmod.symm using 1
  rw [pow_succ]
  ring

end GoormaghtighEvenLengths

/- Exclusion of the remaining residue in the gcd-two base window. -/

namespace GoormaghtighEvenLengths

open Goormaghtigh

private theorem exclude_candidate {u n : ℕ} (hn : 8 ≤ n) (he : Even n)
    (hu : u = 2^(n-2)+1)
    (h : repunit (2*u) (n+1) = repunit (2*u + 2^n) n) : False := by
  let x : ℕ := 2*u
  let y : ℕ := 2*u+2^n
  have hcross : ((y : ℤ)-1)*((x : ℤ)^(n+1)-1) =
      ((x : ℤ)-1)*((y : ℤ)^n-1) := cross_of_equal h
  have hx : (x : ℤ) ≡ 0 [ZMOD (u : ℤ)] := by
    apply Int.modEq_of_dvd
    exact ⟨-2, by push_cast [x]; ring⟩
  have hxpow : (x : ℤ)^(n+1) ≡ 0 [ZMOD (u : ℤ)] := by
    simpa only [zero_pow (Nat.succ_ne_zero _)] using hx.pow (n+1)
  have hL : ((y : ℤ)-1)*((x : ℤ)^(n+1)-1) ≡ -((y : ℤ)-1) [ZMOD (u : ℤ)] := by
    simpa using (hxpow.sub_right 1).mul_left ((y : ℤ)-1)
  have hR : ((x : ℤ)-1)*((y : ℤ)^n-1) ≡ -((y : ℤ)^n-1) [ZMOD (u : ℤ)] := by
    simpa using (hx.sub_right 1).mul_right ((y : ℤ)^n-1)
  rw [hcross] at hL
  have hy_pow_eq : (y : ℤ)^n ≡ (y : ℤ) [ZMOD (u : ℤ)] := by
    convert (hR.symm.trans hL).neg.add_right 1 using 1 <;> ring
  have hu' : (u : ℤ) = (2 : ℤ)^(n-2)+1 := by exact_mod_cast hu
  have htwo : (2 : ℤ)^n = 4*(2 : ℤ)^(n-2) := by
    conv_lhs => rw [show n = (n-2)+2 by omega, pow_add, mul_comm]
    norm_num
  have htwo_mod : (2 : ℤ)^n ≡ -4 [ZMOD (u : ℤ)] := by
    apply Int.modEq_of_dvd
    exact ⟨-4, by rw [htwo, hu']; ring⟩
  have hy_mod : (y : ℤ) ≡ -4 [ZMOD (u : ℤ)] := by
    apply Int.modEq_of_dvd
    refine ⟨-6, ?_⟩
    push_cast [y]
    rw [htwo, hu']
    ring
  have hnegpow : (-4 : ℤ)^n = ((2 : ℤ)^n)^2 := by
    rw [he.neg_pow, pow_two, ← mul_pow]
    norm_num
  have h16 : (y : ℤ)^n ≡ 16 [ZMOD (u : ℤ)] := by
    refine (hy_mod.pow n).trans ?_
    rw [hnegpow]
    simpa using htwo_mod.pow 2
  have h20 : (u : ℤ) ∣ 20 := by
    simpa using ((hy_pow_eq.trans hy_mod).symm.trans h16).dvd
  have h64 : (64 : ℕ) ≤ 2^(n-2) := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : 6 ≤ n-2)
  have hle : u ≤ 20 := Nat.le_of_dvd (by decide) (by exact_mod_cast h20)
  omega

/-- The window for the half-base has no equality at length a multiple of eight. -/
theorem no_eight_dvd_in_base_window {u n : ℕ} (hn : 8 ≤ n) (h8 : 8 ∣ n)
    (hu : Odd u) (hlo : 2^(n-2) < u) (hhi : u < 2^(n-1)) :
    repunit (2*u) (n+1) ≠ repunit (2*u+2^n) n := by
  intro h
  have he : Even n := even_iff_two_dvd.2 ((by decide : 2 ∣ 8).trans h8)
  have hmod := even_length_congruence (by omega) he h
  have hu' : Odd (u : ℤ) := by exact_mod_cast hu
  have hdiv := residue_one_of_eight_dvd hu' h8 hn hmod
  have hu₀ : 1 ≤ u := Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt hlo)
  have hN : (2 : ℕ)^(n-2) ∣ u-1 := by
    have hd : (2 : ℤ)^(n-2) ∣ (↑(u-1) : ℤ) := by simpa [Nat.cast_sub hu₀] using hdiv
    exact_mod_cast hd
  obtain ⟨k, hk⟩ := hN
  have hbase : (2 : ℕ)^(n-1) = 2^(n-2)*2 := by
    conv_lhs => rw [show n-1 = (n-2)+1 by omega, pow_succ]
  have hklt : k < 2 := by
    by_contra! hk'
    have hm := Nat.mul_le_mul_left (2^(n-2)) hk'
    omega
  have hk₀ : k ≠ 0 := by
    intro hzero
    simp [hzero] at hk
    have hpos : 0 < (2 : ℕ)^(n-2) := by positivity
    omega
  have hk₁ : k = 1 := by omega
  apply exclude_candidate hn he _ h
  simp only [hk₁, mul_one] at hk
  omega

end GoormaghtighEvenLengths

/- The normalized gcd-two case at shorter lengths divisible by eight. -/

namespace GoormaghtighEvenLengths

open Goormaghtigh
open scoped BigOperators

private theorem repunit_last (x k : ℕ) :
    repunit x (k+1) = repunit x k + x^k := Finset.sum_range_succ _ _

private theorem last_pow_le_repunit (x k : ℕ) :
    x^k ≤ repunit x (k+1) := by rw [repunit_last]; exact Nat.le_add_left _ _

private theorem repunit_pos {x n : ℕ} (hn : 0 < n) : 0 < repunit x n := by
  have h : x^0 ≤ repunit x n :=
    Finset.single_le_sum (fun i _ => Nat.zero_le (x^i)) (Finset.mem_range.mpr hn)
  exact Nat.succ_le_iff.mp (by simpa using h)

private theorem repunit_succ_le_twice_last {x : ℕ} (hx : 2 ≤ x) (k : ℕ) :
    repunit x (k+1) ≤ 2*x^k := by
  induction k with
  | zero => simp [repunit]
  | succ k ih =>
    have h := Nat.mul_le_mul_right (x^k) hx
    rw [← pow_succ'] at h
    rw [repunit_last]
    omega

private theorem two_pow_plus_two_le_three_pow {k : ℕ} (hk : 2 ≤ k) :
    (2 : ℕ)^k + 2 ≤ 3^k := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j+2 := ⟨k-2, by omega⟩
  clear hk
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show j.succ+2 = (j+2)+1 by omega, pow_succ (2 : ℕ) (j+2), pow_succ (3 : ℕ) (j+2)]
    omega

private theorem strict_base_bounds {x n : ℕ} (hx : 2 ≤ x) (hn : 3 ≤ n)
    (h : repunit x (n+1) = repunit (x+2^n) n) :
    2^(n-1) < x ∧ x < 2^n := by
  have hn' : n - 1 + 1 = n := by omega
  let y : ℕ := x+2^n
  have hy : repunit x (n+1) = repunit y n := h
  have hpowx : 0 < x^(n-1) := pow_pos (by omega) _
  have h2 : (2 : ℕ)^n = 2^(n-1)*2 := by
    conv_lhs => rw [← hn', pow_succ]
  constructor
  · by_contra! hlo
    have hy3 : 3*x ≤ y := by dsimp [y]; omega
    have hR : repunit x n ≤ 2*x^(n-1) := by
      simpa only [hn'] using repunit_succ_le_twice_last hx (n-1)
    have hUpper : repunit x (n+1) ≤ (x+2)*x^(n-1) := by
      rw [repunit_last, add_mul, ← pow_succ', hn']
      omega
    have hY : y^(n-1) < repunit y n := by
      rw [← hn', repunit_last, Nat.add_sub_cancel]
      exact Nat.lt_add_of_pos_left (repunit_pos (by omega))
    have hXY : (x+2)*x^(n-1) ≤ y^(n-1) := by
      calc
        _ ≤ 3^(n-1)*x^(n-1) := Nat.mul_le_mul_right _
          ((Nat.add_le_add_right hlo 2).trans (two_pow_plus_two_le_three_pow (by omega)))
        _ = (3*x)^(n-1) := (mul_pow _ _ _).symm
        _ ≤ _ := Nat.pow_le_pow_left hy3 _
    omega
  · by_contra! hhi
    have hy2 : y ≤ 2*x := by dsimp [y]; omega
    have hR₂ : (∑ i ∈ Finset.range n, (2 : ℕ)^i) = 2^n-1 := by
      have he := geom_sum_mul_add (1 : ℕ) n
      simp only [show (1 : ℕ)+1=2 by decide, mul_one] at he
      omega
    have hUpper : repunit y n ≤ (2^n-1)*x^(n-1) := by
      calc
        repunit y n ≤ ∑ i ∈ Finset.range n, (2^i)*x^(n-1) := Finset.sum_le_sum fun i hi => by
          calc
            y^i ≤ (2*x)^i := Nat.pow_le_pow_left hy2 _
            _ = 2^i*x^i := mul_pow _ _ _
            _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
              (by have := Finset.mem_range.mp hi; omega))
        _ = _ := by rw [← Finset.sum_mul, hR₂]
    have hSmall : (2^n-1)*x^(n-1) < x^n := by
      calc
        _ < 2^n*x^(n-1) := Nat.mul_lt_mul_of_pos_right
          (Nat.sub_lt (by positivity) (by decide)) hpowx
        _ ≤ x*x^(n-1) := Nat.mul_le_mul_right _ hhi
        _ = _ := by rw [← pow_succ', hn']
    have hLast := last_pow_le_repunit x n
    omega

/-- The gcd-two, unit-multiplier, consecutive-length slice of the proposed gap
reduction has no solution when the shorter length is divisible by eight. -/
theorem no_gcd_two_consecutive_eight {x n : ℕ} (hx : 2 ≤ x) (hn : 4 ≤ n) (h8 : 8 ∣ n)
    (hg : x.gcd (x+2^n) = 2) :
    repunit x (n+1) ≠ repunit (x+2^n) n := by
  intro h
  have hn₈ : 8 ≤ n := Nat.le_of_dvd (by omega) h8
  obtain ⟨hlo, hhi⟩ := strict_base_bounds hx (by omega) h
  have hdiv : 2 ∣ x := hg ▸ Nat.gcd_dvd_left x (x+2^n)
  obtain ⟨u, rfl⟩ := hdiv
  have hu : Odd u := by
    by_contra hnot
    have he : Even u := Nat.not_odd_iff_even.mp hnot
    obtain ⟨k, hk⟩ := he
    have h4x : 4 ∣ 2*u := ⟨k, by rw [hk]; ring⟩
    have h4p : 4 ∣ (2 : ℕ)^n := by
      simpa using pow_dvd_pow (2 : ℕ) (show 2 ≤ n by omega)
    have hbad : 4 ∣ 2 := hg ▸ Nat.dvd_gcd h4x (Nat.dvd_add h4x h4p)
    exact (by decide : ¬ 4 ∣ 2) hbad
  have p₁ : (2 : ℕ)^(n-1) = 2^(n-2)*2 := by
    conv_lhs => rw [show n-1 = (n-2)+1 by omega, pow_succ]
  have p₂ : (2 : ℕ)^n = 2^(n-1)*2 := by
    conv_lhs => rw [show n=(n-1)+1 by omega, pow_succ]
  exact no_eight_dvd_in_base_window hn₈ h8 hu (by omega) (by omega) h

end GoormaghtighEvenLengths
