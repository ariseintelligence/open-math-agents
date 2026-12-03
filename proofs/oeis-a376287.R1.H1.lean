import OMAReductions.R_oeis_a376287_R1
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases

-- A bounded prime test reduces the repeated trial divisions to one gcd.
-- Each closed count below is checked by Lean's kernel on adjacent intervals.
namespace A376287Certificate
open OMA.S_oeis_a376287

private def smallFactorial : ℕ := 342264005492421343275414643826311165556431438957621174058107779491223560199369110281174457557764578608094325646509866268126504159057633921023031343266985642187074709354903318146669397561249047271554561603099473802297519871503913757587834403184675102779210873773513705371093943944126144157843716933897994319549285115024042054178636429216016788169329898099686129228029369202743610134646478621040250463793446642600048811841152558681903307748037320782651491231336669957324800000000000000000000000000000000000000000000000000000000000000000

private theorem smallFactorial_eq : smallFactorial = (267 : ℕ).factorial := by
  decide +kernel

private def primeBit (n : ℕ) : Bool :=
  if n ≤ 267 then decide (2 ≤ n) && (n.minFac == n) else n.gcd smallFactorial == 1

private theorem primeBit_eq (n : ℕ) (hn : n ≤ 71400) : primeBit n = true ↔ Nat.Prime n := by
  unfold primeBit
  split_ifs with hsmall
  · simp [Nat.prime_def_minFac]
  · simp only [beq_iff_eq, smallFactorial_eq]
    change n.Coprime (267 : ℕ).factorial ↔ Nat.Prime n
    refine ⟨?_, fun hp => hp.coprime_factorial_of_lt (Nat.lt_of_not_ge hsmall)⟩
    intro hc
    refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
    intro m hm hms hmn
    have hs : n.sqrt < 268 := Nat.sqrt_lt.mpr (by omega)
    have hmf : m ∣ (267 : ℕ).factorial := Nat.dvd_factorial (by omega) (by omega)
    have hmg := Nat.dvd_gcd hmn hmf
    rw [show n.gcd (267 : ℕ).factorial = 1 from hc] at hmg
    have := Nat.dvd_one.mp hmg
    omega

private def twinBit (n : ℕ) : Bool :=
  primeBit n && (primeBit (n - 2) || primeBit (n + 2))

private theorem twinBit_eq (n : ℕ) (hn : n ≤ 71398) : twinBit n = true ↔ IsTwin n := by
  simp only [twinBit, IsTwin, Bool.and_eq_true, Bool.or_eq_true,
    primeBit_eq _ (by omega : n ≤ 71400), primeBit_eq _ (by omega : n - 2 ≤ 71400),
    primeBit_eq _ (by omega : n + 2 ≤ 71400)]

private def window (k a b : ℕ) : ℕ :=
  ((Finset.Ico a b).filter fun p => (twinBit p && twinBit (2 * k - p)) = true).card

private theorem window_split (k a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    window k a c = window k a b + window k b c := by
  unfold window
  rw [← Finset.Ico_union_Ico_eq_Ico hab hbc, Finset.filter_union,
    Finset.card_union_of_disjoint]
  exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    (Finset.Ico_disjoint_Ico_consecutive _ _ _)

private theorem count_eq (k : ℕ) (hk : k ≤ 35699) : c k = window k 0 (k + 1) := by
  classical
  unfold c window
  rw [Nat.Ico_zero_eq_range]
  congr 1
  apply Finset.filter_congr
  intro p hp
  have hpk := Finset.mem_range.mp hp
  simp only [Bool.and_eq_true, twinBit_eq p (by omega), twinBit_eq (2 * k - p) (by omega)]




set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_0_0 : window 1 0 2 = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_0 : c 1 = 0 := by
  rw [count_eq 1 (by decide)]
  rw [block_0_0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_1_0 : window 3 0 4 = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_1 : c 3 = 1 := by
  rw [count_eq 3 (by decide)]
  rw [block_1_0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_2_0 : window 5 0 6 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_2 : c 5 = 2 := by
  rw [count_eq 5 (by decide)]
  rw [block_2_0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_3_0 : window 11 0 12 = 3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_3 : c 11 = 3 := by
  rw [count_eq 11 (by decide)]
  rw [block_3_0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_4_0 : window 24 0 25 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_4 : c 24 = 4 := by
  rw [count_eq 24 (by decide)]
  rw [block_4_0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_5_0 : window 60 0 61 = 5 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_5 : c 60 = 5 := by
  rw [count_eq 60 (by decide)]
  rw [block_5_0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_6_0 : window 57 0 58 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_6 : c 57 = 6 := by
  rw [count_eq 57 (by decide)]
  rw [block_6_0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_7_0 : window 149 0 150 = 7 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_7 : c 149 = 7 := by
  rw [count_eq 149 (by decide)]
  rw [block_7_0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_8_0 : window 120 0 121 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_8 : c 120 = 8 := by
  rw [count_eq 120 (by decide)]
  rw [block_8_0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_9_0 : window 270 0 271 = 9 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_9 : c 270 = 9 := by
  rw [count_eq 270 (by decide)]
  rw [block_9_0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_10_0 : window 144 0 145 = 10 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_10 : c 144 = 10 := by
  rw [count_eq 144 (by decide)]
  rw [block_10_0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_11_0 : window 810 0 811 = 11 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_11 : c 810 = 11 := by
  rw [count_eq 810 (by decide)]
  rw [block_11_0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_12_0 : window 105 0 106 = 12 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_12 : c 105 = 12 := by
  rw [count_eq 105 (by decide)]
  rw [block_12_0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_13_0 : window 150 0 151 = 13 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_13 : c 150 = 13 := by
  rw [count_eq 150 (by decide)]
  rw [block_13_0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_14_0 : window 351 0 352 = 14 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_14 : c 351 = 14 := by
  rw [count_eq 351 (by decide)]
  rw [block_14_0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_15_0 : window 420 0 421 = 15 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_15 : c 420 = 15 := by
  rw [count_eq 420 (by decide)]
  rw [block_15_0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_16_0 : window 330 0 331 = 16 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_16 : c 330 = 16 := by
  rw [count_eq 330 (by decide)]
  rw [block_16_0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_17_0 : window 1156 0 1024 = 16 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_17_1 : window 1156 1024 1157 = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_17 : c 1156 = 17 := by
  rw [count_eq 1156 (by decide)]
  rw [window_split 1156 0 1024 1157 (by decide) (by decide), block_17_0]
  rw [block_17_1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_18_0 : window 645 0 646 = 18 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_18 : c 645 = 18 := by
  rw [count_eq 645 (by decide)]
  rw [block_18_0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_19_0 : window 2142 0 1024 = 14 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_19_1 : window 2142 1024 2048 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_19_2 : window 2142 2048 2143 = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_19 : c 2142 = 19 := by
  rw [count_eq 2142 (by decide)]
  rw [window_split 2142 0 1024 2143 (by decide) (by decide), block_19_0]
  rw [window_split 2142 1024 2048 2143 (by decide) (by decide), block_19_1]
  rw [block_19_2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_20_0 : window 666 0 667 = 20 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_20 : c 666 = 20 := by
  rw [count_eq 666 (by decide)]
  rw [block_20_0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_21_0 : window 1290 0 1024 = 14 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_21_1 : window 1290 1024 1291 = 7 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_21 : c 1290 = 21 := by
  rw [count_eq 1290 (by decide)]
  rw [window_split 1290 0 1024 1291 (by decide) (by decide), block_21_0]
  rw [block_21_1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_22_0 : window 1035 0 1024 = 22 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_22_1 : window 1035 1024 1036 = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_22 : c 1035 = 22 := by
  rw [count_eq 1035 (by decide)]
  rw [window_split 1035 0 1024 1036 (by decide) (by decide), block_22_0]
  rw [block_22_1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_23_0 : window 1050 0 1024 = 22 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_23_1 : window 1050 1024 1051 = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_23 : c 1050 = 23 := by
  rw [count_eq 1050 (by decide)]
  rw [window_split 1050 0 1024 1051 (by decide) (by decide), block_23_0]
  rw [block_23_1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_24_0 : window 945 0 946 = 24 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_24 : c 945 = 24 := by
  rw [count_eq 945 (by decide)]
  rw [block_24_0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_25_0 : window 2550 0 1024 = 12 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_25_1 : window 2550 1024 2048 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_25_2 : window 2550 2048 2551 = 5 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_25 : c 2550 = 25 := by
  rw [count_eq 2550 (by decide)]
  rw [window_split 2550 0 1024 2551 (by decide) (by decide), block_25_0]
  rw [window_split 2550 1024 2048 2551 (by decide) (by decide), block_25_1]
  rw [block_25_2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_26_0 : window 1170 0 1024 = 22 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_26_1 : window 1170 1024 1171 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_26 : c 1170 = 26 := by
  rw [count_eq 1170 (by decide)]
  rw [window_split 1170 0 1024 1171 (by decide) (by decide), block_26_0]
  rw [block_26_1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_27_0 : window 2790 0 1024 = 12 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_27_1 : window 2790 1024 2048 = 12 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_27_2 : window 2790 2048 2791 = 3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_27 : c 2790 = 27 := by
  rw [count_eq 2790 (by decide)]
  rw [window_split 2790 0 1024 2791 (by decide) (by decide), block_27_0]
  rw [window_split 2790 1024 2048 2791 (by decide) (by decide), block_27_1]
  rw [block_27_2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_28_0 : window 1860 0 1024 = 14 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_28_1 : window 1860 1024 1861 = 14 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_28 : c 1860 = 28 := by
  rw [count_eq 1860 (by decide)]
  rw [window_split 1860 0 1024 1861 (by decide) (by decide), block_28_0]
  rw [block_28_1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_29_0 : window 3330 0 1024 = 10 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_29_1 : window 3330 1024 2048 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_29_2 : window 3330 2048 3072 = 10 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_29_3 : window 3330 3072 3331 = 5 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_29 : c 3330 = 29 := by
  rw [count_eq 3330 (by decide)]
  rw [window_split 3330 0 1024 3331 (by decide) (by decide), block_29_0]
  rw [window_split 3330 1024 2048 3331 (by decide) (by decide), block_29_1]
  rw [window_split 3330 2048 3072 3331 (by decide) (by decide), block_29_2]
  rw [block_29_3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_30_0 : window 1806 0 1024 = 22 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_30_1 : window 1806 1024 1807 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_30 : c 1806 = 30 := by
  rw [count_eq 1806 (by decide)]
  rw [window_split 1806 0 1024 1807 (by decide) (by decide), block_30_0]
  rw [block_30_1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_31_0 : window 3120 0 1024 = 10 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_31_1 : window 3120 1024 2048 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_31_2 : window 3120 2048 3072 = 12 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_31_3 : window 3120 3072 3121 = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_31 : c 3120 = 31 := by
  rw [count_eq 3120 (by decide)]
  rw [window_split 3120 0 1024 3121 (by decide) (by decide), block_31_0]
  rw [window_split 3120 1024 2048 3121 (by decide) (by decide), block_31_1]
  rw [window_split 3120 2048 3072 3121 (by decide) (by decide), block_31_2]
  rw [block_31_3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_32_0 : window 1155 0 1024 = 30 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_32_1 : window 1155 1024 1156 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_32 : c 1155 = 32 := by
  rw [count_eq 1155 (by decide)]
  rw [window_split 1155 0 1024 1156 (by decide) (by decide), block_32_0]
  rw [block_32_1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_33_0 : window 5144 0 1024 = 10 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_33_1 : window 5144 1024 2048 = 7 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_33_2 : window 5144 2048 3072 = 3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_33_3 : window 5144 3072 4096 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_33_4 : window 5144 4096 5120 = 7 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_33_5 : window 5144 5120 5145 = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_33 : c 5144 = 33 := by
  rw [count_eq 5144 (by decide)]
  rw [window_split 5144 0 1024 5145 (by decide) (by decide), block_33_0]
  rw [window_split 5144 1024 2048 5145 (by decide) (by decide), block_33_1]
  rw [window_split 5144 2048 3072 5145 (by decide) (by decide), block_33_2]
  rw [window_split 5144 3072 4096 5145 (by decide) (by decide), block_33_3]
  rw [window_split 5144 4096 5120 5145 (by decide) (by decide), block_33_4]
  rw [block_33_5]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_34_0 : window 1770 0 1024 = 22 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_34_1 : window 1770 1024 1771 = 12 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_34 : c 1770 = 34 := by
  rw [count_eq 1770 (by decide)]
  rw [window_split 1770 0 1024 1771 (by decide) (by decide), block_34_0]
  rw [block_34_1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_35_0 : window 2340 0 1024 = 18 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_35_1 : window 2340 1024 2048 = 12 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_35_2 : window 2340 2048 2341 = 5 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_35 : c 2340 = 35 := by
  rw [count_eq 2340 (by decide)]
  rw [window_split 2340 0 1024 2341 (by decide) (by decide), block_35_0]
  rw [window_split 2340 1024 2048 2341 (by decide) (by decide), block_35_1]
  rw [block_35_2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_36_0 : window 2394 0 1024 = 16 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_36_1 : window 2394 1024 2048 = 16 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_36_2 : window 2394 2048 2395 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_36 : c 2394 = 36 := by
  rw [count_eq 2394 (by decide)]
  rw [window_split 2394 0 1024 2395 (by decide) (by decide), block_36_0]
  rw [window_split 2394 1024 2048 2395 (by decide) (by decide), block_36_1]
  rw [block_36_2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_37_0 : window 2730 0 1024 = 14 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_37_1 : window 2730 1024 2048 = 14 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_37_2 : window 2730 2048 2731 = 9 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_37 : c 2730 = 37 := by
  rw [count_eq 2730 (by decide)]
  rw [window_split 2730 0 1024 2731 (by decide) (by decide), block_37_0]
  rw [window_split 2730 1024 2048 2731 (by decide) (by decide), block_37_1]
  rw [block_37_2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_38_0 : window 2205 0 1024 = 20 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_38_1 : window 2205 1024 2048 = 16 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_38_2 : window 2205 2048 2206 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_38 : c 2205 = 38 := by
  rw [count_eq 2205 (by decide)]
  rw [window_split 2205 0 1024 2206 (by decide) (by decide), block_38_0]
  rw [window_split 2205 1024 2048 2206 (by decide) (by decide), block_38_1]
  rw [block_38_2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_39_0 : window 2970 0 1024 = 16 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_39_1 : window 2970 1024 2048 = 12 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_39_2 : window 2970 2048 2971 = 11 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_39 : c 2970 = 39 := by
  rw [count_eq 2970 (by decide)]
  rw [window_split 2970 0 1024 2971 (by decide) (by decide), block_39_0]
  rw [window_split 2970 1024 2048 2971 (by decide) (by decide), block_39_1]
  rw [block_39_2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_40_0 : window 3060 0 1024 = 16 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_40_1 : window 3060 1024 2048 = 12 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_40_2 : window 3060 2048 3061 = 12 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_40 : c 3060 = 40 := by
  rw [count_eq 3060 (by decide)]
  rw [window_split 3060 0 1024 3061 (by decide) (by decide), block_40_0]
  rw [window_split 3060 1024 2048 3061 (by decide) (by decide), block_40_1]
  rw [block_40_2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_41_0 : window 5100 0 1024 = 16 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_41_1 : window 5100 1024 2048 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_41_2 : window 5100 2048 3072 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_41_3 : window 5100 3072 4096 = 12 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_41_4 : window 5100 4096 5101 = 7 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_41 : c 5100 = 41 := by
  rw [count_eq 5100 (by decide)]
  rw [window_split 5100 0 1024 5101 (by decide) (by decide), block_41_0]
  rw [window_split 5100 1024 2048 5101 (by decide) (by decide), block_41_1]
  rw [window_split 5100 2048 3072 5101 (by decide) (by decide), block_41_2]
  rw [window_split 5100 3072 4096 5101 (by decide) (by decide), block_41_3]
  rw [block_41_4]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_42_0 : window 2100 0 1024 = 30 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_42_1 : window 2100 1024 2048 = 10 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_42_2 : window 2100 2048 2101 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_42 : c 2100 = 42 := by
  rw [count_eq 2100 (by decide)]
  rw [window_split 2100 0 1024 2101 (by decide) (by decide), block_42_0]
  rw [window_split 2100 1024 2048 2101 (by decide) (by decide), block_42_1]
  rw [block_42_2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_43_0 : window 2310 0 1024 = 20 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_43_1 : window 2310 1024 2048 = 20 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_43_2 : window 2310 2048 2311 = 3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_43 : c 2310 = 43 := by
  rw [count_eq 2310 (by decide)]
  rw [window_split 2310 0 1024 2311 (by decide) (by decide), block_43_0]
  rw [window_split 2310 1024 2048 2311 (by decide) (by decide), block_43_1]
  rw [block_43_2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_44_0 : window 1785 0 1024 = 30 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_44_1 : window 1785 1024 1786 = 14 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_44 : c 1785 = 44 := by
  rw [count_eq 1785 (by decide)]
  rw [window_split 1785 0 1024 1786 (by decide) (by decide), block_44_0]
  rw [block_44_1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_45_0 : window 5280 0 1024 = 14 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_45_1 : window 5280 1024 2048 = 10 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_45_2 : window 5280 2048 3072 = 14 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_45_3 : window 5280 3072 4096 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_45_4 : window 5280 4096 5120 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_45_5 : window 5280 5120 5281 = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_45 : c 5280 = 45 := by
  rw [count_eq 5280 (by decide)]
  rw [window_split 5280 0 1024 5281 (by decide) (by decide), block_45_0]
  rw [window_split 5280 1024 2048 5281 (by decide) (by decide), block_45_1]
  rw [window_split 5280 2048 3072 5281 (by decide) (by decide), block_45_2]
  rw [window_split 5280 3072 4096 5281 (by decide) (by decide), block_45_3]
  rw [window_split 5280 4096 5120 5281 (by decide) (by decide), block_45_4]
  rw [block_45_5]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_46_0 : window 2850 0 1024 = 14 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_46_1 : window 2850 1024 2048 = 22 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_46_2 : window 2850 2048 2851 = 10 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_46 : c 2850 = 46 := by
  rw [count_eq 2850 (by decide)]
  rw [window_split 2850 0 1024 2851 (by decide) (by decide), block_46_0]
  rw [window_split 2850 1024 2048 2851 (by decide) (by decide), block_46_1]
  rw [block_46_2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_47_0 : window 8294 0 1024 = 5 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_47_1 : window 8294 1024 2048 = 7 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_47_2 : window 8294 2048 3072 = 7 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_47_3 : window 8294 3072 4096 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_47_4 : window 8294 4096 5120 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_47_5 : window 8294 5120 6144 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_47_6 : window 8294 6144 7168 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_47_7 : window 8294 7168 8192 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_47_8 : window 8294 8192 8295 = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_47 : c 8294 = 47 := by
  rw [count_eq 8294 (by decide)]
  rw [window_split 8294 0 1024 8295 (by decide) (by decide), block_47_0]
  rw [window_split 8294 1024 2048 8295 (by decide) (by decide), block_47_1]
  rw [window_split 8294 2048 3072 8295 (by decide) (by decide), block_47_2]
  rw [window_split 8294 3072 4096 8295 (by decide) (by decide), block_47_3]
  rw [window_split 8294 4096 5120 8295 (by decide) (by decide), block_47_4]
  rw [window_split 8294 5120 6144 8295 (by decide) (by decide), block_47_5]
  rw [window_split 8294 6144 7168 8295 (by decide) (by decide), block_47_6]
  rw [window_split 8294 7168 8192 8295 (by decide) (by decide), block_47_7]
  rw [block_47_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_48_0 : window 2625 0 1024 = 18 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_48_1 : window 2625 1024 2048 = 24 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_48_2 : window 2625 2048 2626 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_48 : c 2625 = 48 := by
  rw [count_eq 2625 (by decide)]
  rw [window_split 2625 0 1024 2626 (by decide) (by decide), block_48_0]
  rw [window_split 2625 1024 2048 2626 (by decide) (by decide), block_48_1]
  rw [block_48_2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_49_0 : window 11234 0 1024 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_49_1 : window 11234 1024 2048 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_49_2 : window 11234 2048 3072 = 3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_49_3 : window 11234 3072 4096 = 5 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_49_4 : window 11234 4096 5120 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_49_5 : window 11234 5120 6144 = 3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_49_6 : window 11234 6144 7168 = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_49_7 : window 11234 7168 8192 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_49_8 : window 11234 8192 9216 = 3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_49_9 : window 11234 9216 10240 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_49_10 : window 11234 10240 11235 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_49 : c 11234 = 49 := by
  rw [count_eq 11234 (by decide)]
  rw [window_split 11234 0 1024 11235 (by decide) (by decide), block_49_0]
  rw [window_split 11234 1024 2048 11235 (by decide) (by decide), block_49_1]
  rw [window_split 11234 2048 3072 11235 (by decide) (by decide), block_49_2]
  rw [window_split 11234 3072 4096 11235 (by decide) (by decide), block_49_3]
  rw [window_split 11234 4096 5120 11235 (by decide) (by decide), block_49_4]
  rw [window_split 11234 5120 6144 11235 (by decide) (by decide), block_49_5]
  rw [window_split 11234 6144 7168 11235 (by decide) (by decide), block_49_6]
  rw [window_split 11234 7168 8192 11235 (by decide) (by decide), block_49_7]
  rw [window_split 11234 8192 9216 11235 (by decide) (by decide), block_49_8]
  rw [window_split 11234 9216 10240 11235 (by decide) (by decide), block_49_9]
  rw [block_49_10]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_50_0 : window 3990 0 1024 = 12 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_50_1 : window 3990 1024 2048 = 14 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_50_2 : window 3990 2048 3072 = 10 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_50_3 : window 3990 3072 3991 = 14 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_50 : c 3990 = 50 := by
  rw [count_eq 3990 (by decide)]
  rw [window_split 3990 0 1024 3991 (by decide) (by decide), block_50_0]
  rw [window_split 3990 1024 2048 3991 (by decide) (by decide), block_50_1]
  rw [window_split 3990 2048 3072 3991 (by decide) (by decide), block_50_2]
  rw [block_50_3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_51_0 : window 3360 0 1024 = 14 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_51_1 : window 3360 1024 2048 = 18 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_51_2 : window 3360 2048 3072 = 12 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_51_3 : window 3360 3072 3361 = 7 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_51 : c 3360 = 51 := by
  rw [count_eq 3360 (by decide)]
  rw [window_split 3360 0 1024 3361 (by decide) (by decide), block_51_0]
  rw [window_split 3360 1024 2048 3361 (by decide) (by decide), block_51_1]
  rw [window_split 3360 2048 3072 3361 (by decide) (by decide), block_51_2]
  rw [block_51_3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_52_0 : window 2925 0 1024 = 18 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_52_1 : window 2925 1024 2048 = 20 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_52_2 : window 2925 2048 2926 = 14 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_52 : c 2925 = 52 := by
  rw [count_eq 2925 (by decide)]
  rw [window_split 2925 0 1024 2926 (by decide) (by decide), block_52_0]
  rw [window_split 2925 1024 2048 2926 (by decide) (by decide), block_52_1]
  rw [block_52_2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_53_0 : window 14279 0 1024 = 9 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_53_1 : window 14279 1024 2048 = 9 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_53_2 : window 14279 2048 3072 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_53_3 : window 14279 3072 4096 = 5 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_53_4 : window 14279 4096 5120 = 3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_53_5 : window 14279 5120 6144 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_53_6 : window 14279 6144 7168 = 3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_53_7 : window 14279 7168 8192 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_53_8 : window 14279 8192 9216 = 3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_53_9 : window 14279 9216 10240 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_53_10 : window 14279 10240 11264 = 5 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_53_11 : window 14279 11264 12288 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_53_12 : window 14279 12288 13312 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_53_13 : window 14279 13312 14280 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_53 : c 14279 = 53 := by
  rw [count_eq 14279 (by decide)]
  rw [window_split 14279 0 1024 14280 (by decide) (by decide), block_53_0]
  rw [window_split 14279 1024 2048 14280 (by decide) (by decide), block_53_1]
  rw [window_split 14279 2048 3072 14280 (by decide) (by decide), block_53_2]
  rw [window_split 14279 3072 4096 14280 (by decide) (by decide), block_53_3]
  rw [window_split 14279 4096 5120 14280 (by decide) (by decide), block_53_4]
  rw [window_split 14279 5120 6144 14280 (by decide) (by decide), block_53_5]
  rw [window_split 14279 6144 7168 14280 (by decide) (by decide), block_53_6]
  rw [window_split 14279 7168 8192 14280 (by decide) (by decide), block_53_7]
  rw [window_split 14279 8192 9216 14280 (by decide) (by decide), block_53_8]
  rw [window_split 14279 9216 10240 14280 (by decide) (by decide), block_53_9]
  rw [window_split 14279 10240 11264 14280 (by decide) (by decide), block_53_10]
  rw [window_split 14279 11264 12288 14280 (by decide) (by decide), block_53_11]
  rw [window_split 14279 12288 13312 14280 (by decide) (by decide), block_53_12]
  rw [block_53_13]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_54_0 : window 3255 0 1024 = 16 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_54_1 : window 3255 1024 2048 = 18 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_54_2 : window 3255 2048 3072 = 16 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_54_3 : window 3255 3072 3256 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_54 : c 3255 = 54 := by
  rw [count_eq 3255 (by decide)]
  rw [window_split 3255 0 1024 3256 (by decide) (by decide), block_54_0]
  rw [window_split 3255 1024 2048 3256 (by decide) (by decide), block_54_1]
  rw [window_split 3255 2048 3072 3256 (by decide) (by decide), block_54_2]
  rw [block_54_3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_55_0 : window 8970 0 1024 = 14 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_55_1 : window 8970 1024 2048 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_55_2 : window 8970 2048 3072 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_55_3 : window 8970 3072 4096 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_55_4 : window 8970 4096 5120 = 12 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_55_5 : window 8970 5120 6144 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_55_6 : window 8970 6144 7168 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_55_7 : window 8970 7168 8192 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_55_8 : window 8970 8192 8971 = 5 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_55 : c 8970 = 55 := by
  rw [count_eq 8970 (by decide)]
  rw [window_split 8970 0 1024 8971 (by decide) (by decide), block_55_0]
  rw [window_split 8970 1024 2048 8971 (by decide) (by decide), block_55_1]
  rw [window_split 8970 2048 3072 8971 (by decide) (by decide), block_55_2]
  rw [window_split 8970 3072 4096 8971 (by decide) (by decide), block_55_3]
  rw [window_split 8970 4096 5120 8971 (by decide) (by decide), block_55_4]
  rw [window_split 8970 5120 6144 8971 (by decide) (by decide), block_55_5]
  rw [window_split 8970 6144 7168 8971 (by decide) (by decide), block_55_6]
  rw [window_split 8970 7168 8192 8971 (by decide) (by decide), block_55_7]
  rw [block_55_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_56_0 : window 4200 0 1024 = 14 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_56_1 : window 4200 1024 2048 = 14 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_56_2 : window 4200 2048 3072 = 10 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_56_3 : window 4200 3072 4096 = 14 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_56_4 : window 4200 4096 4201 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_56 : c 4200 = 56 := by
  rw [count_eq 4200 (by decide)]
  rw [window_split 4200 0 1024 4201 (by decide) (by decide), block_56_0]
  rw [window_split 4200 1024 2048 4201 (by decide) (by decide), block_56_1]
  rw [window_split 4200 2048 3072 4201 (by decide) (by decide), block_56_2]
  rw [window_split 4200 3072 4096 4201 (by decide) (by decide), block_56_3]
  rw [block_56_4]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_57_0 : window 11940 0 1024 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_57_1 : window 11940 1024 2048 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_57_2 : window 11940 2048 3072 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_57_3 : window 11940 3072 4096 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_57_4 : window 11940 4096 5120 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_57_5 : window 11940 5120 6144 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_57_6 : window 11940 6144 7168 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_57_7 : window 11940 7168 8192 = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_57_8 : window 11940 8192 9216 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_57_9 : window 11940 9216 10240 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_57_10 : window 11940 10240 11264 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_57_11 : window 11940 11264 11941 = 3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_57 : c 11940 = 57 := by
  rw [count_eq 11940 (by decide)]
  rw [window_split 11940 0 1024 11941 (by decide) (by decide), block_57_0]
  rw [window_split 11940 1024 2048 11941 (by decide) (by decide), block_57_1]
  rw [window_split 11940 2048 3072 11941 (by decide) (by decide), block_57_2]
  rw [window_split 11940 3072 4096 11941 (by decide) (by decide), block_57_3]
  rw [window_split 11940 4096 5120 11941 (by decide) (by decide), block_57_4]
  rw [window_split 11940 5120 6144 11941 (by decide) (by decide), block_57_5]
  rw [window_split 11940 6144 7168 11941 (by decide) (by decide), block_57_6]
  rw [window_split 11940 7168 8192 11941 (by decide) (by decide), block_57_7]
  rw [window_split 11940 8192 9216 11941 (by decide) (by decide), block_57_8]
  rw [window_split 11940 9216 10240 11941 (by decide) (by decide), block_57_9]
  rw [window_split 11940 10240 11264 11941 (by decide) (by decide), block_57_10]
  rw [block_57_11]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_58_0 : window 5445 0 1024 = 14 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_58_1 : window 5445 1024 2048 = 12 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_58_2 : window 5445 2048 3072 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_58_3 : window 5445 3072 4096 = 14 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_58_4 : window 5445 4096 5120 = 12 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_58_5 : window 5445 5120 5446 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_58 : c 5445 = 58 := by
  rw [count_eq 5445 (by decide)]
  rw [window_split 5445 0 1024 5446 (by decide) (by decide), block_58_0]
  rw [window_split 5445 1024 2048 5446 (by decide) (by decide), block_58_1]
  rw [window_split 5445 2048 3072 5446 (by decide) (by decide), block_58_2]
  rw [window_split 5445 3072 4096 5446 (by decide) (by decide), block_58_3]
  rw [window_split 5445 4096 5120 5446 (by decide) (by decide), block_58_4]
  rw [block_58_5]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_59_0 : window 11339 0 1024 = 9 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_59_1 : window 11339 1024 2048 = 9 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_59_2 : window 11339 2048 3072 = 5 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_59_3 : window 11339 3072 4096 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_59_4 : window 11339 4096 5120 = 7 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_59_5 : window 11339 5120 6144 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_59_6 : window 11339 6144 7168 = 3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_59_7 : window 11339 7168 8192 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_59_8 : window 11339 8192 9216 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_59_9 : window 11339 9216 10240 = 7 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_59_10 : window 11339 10240 11264 = 3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_59_11 : window 11339 11264 11340 = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_59 : c 11339 = 59 := by
  rw [count_eq 11339 (by decide)]
  rw [window_split 11339 0 1024 11340 (by decide) (by decide), block_59_0]
  rw [window_split 11339 1024 2048 11340 (by decide) (by decide), block_59_1]
  rw [window_split 11339 2048 3072 11340 (by decide) (by decide), block_59_2]
  rw [window_split 11339 3072 4096 11340 (by decide) (by decide), block_59_3]
  rw [window_split 11339 4096 5120 11340 (by decide) (by decide), block_59_4]
  rw [window_split 11339 5120 6144 11340 (by decide) (by decide), block_59_5]
  rw [window_split 11339 6144 7168 11340 (by decide) (by decide), block_59_6]
  rw [window_split 11339 7168 8192 11340 (by decide) (by decide), block_59_7]
  rw [window_split 11339 8192 9216 11340 (by decide) (by decide), block_59_8]
  rw [window_split 11339 9216 10240 11340 (by decide) (by decide), block_59_9]
  rw [window_split 11339 10240 11264 11340 (by decide) (by decide), block_59_10]
  rw [block_59_11]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_60_0 : window 4095 0 1024 = 18 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_60_1 : window 4095 1024 2048 = 12 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_60_2 : window 4095 2048 3072 = 10 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_60_3 : window 4095 3072 4096 = 20 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_60 : c 4095 = 60 := by
  rw [count_eq 4095 (by decide)]
  rw [window_split 4095 0 1024 4096 (by decide) (by decide), block_60_0]
  rw [window_split 4095 1024 2048 4096 (by decide) (by decide), block_60_1]
  rw [window_split 4095 2048 3072 4096 (by decide) (by decide), block_60_2]
  rw [block_60_3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_61_0 : window 16904 0 1024 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_61_1 : window 16904 1024 2048 = 5 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_61_2 : window 16904 2048 3072 = 7 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_61_3 : window 16904 3072 4096 = 5 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_61_4 : window 16904 4096 5120 = 3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_61_5 : window 16904 5120 6144 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_61_6 : window 16904 6144 7168 = 5 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_61_7 : window 16904 7168 8192 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_61_8 : window 16904 8192 9216 = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_61_9 : window 16904 9216 10240 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_61_10 : window 16904 10240 11264 = 3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_61_11 : window 16904 11264 12288 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_61_12 : window 16904 12288 13312 = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_61_13 : window 16904 13312 14336 = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_61_14 : window 16904 14336 15360 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_61_15 : window 16904 15360 16384 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_61_16 : window 16904 16384 16905 = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_61 : c 16904 = 61 := by
  rw [count_eq 16904 (by decide)]
  rw [window_split 16904 0 1024 16905 (by decide) (by decide), block_61_0]
  rw [window_split 16904 1024 2048 16905 (by decide) (by decide), block_61_1]
  rw [window_split 16904 2048 3072 16905 (by decide) (by decide), block_61_2]
  rw [window_split 16904 3072 4096 16905 (by decide) (by decide), block_61_3]
  rw [window_split 16904 4096 5120 16905 (by decide) (by decide), block_61_4]
  rw [window_split 16904 5120 6144 16905 (by decide) (by decide), block_61_5]
  rw [window_split 16904 6144 7168 16905 (by decide) (by decide), block_61_6]
  rw [window_split 16904 7168 8192 16905 (by decide) (by decide), block_61_7]
  rw [window_split 16904 8192 9216 16905 (by decide) (by decide), block_61_8]
  rw [window_split 16904 9216 10240 16905 (by decide) (by decide), block_61_9]
  rw [window_split 16904 10240 11264 16905 (by decide) (by decide), block_61_10]
  rw [window_split 16904 11264 12288 16905 (by decide) (by decide), block_61_11]
  rw [window_split 16904 12288 13312 16905 (by decide) (by decide), block_61_12]
  rw [window_split 16904 13312 14336 16905 (by decide) (by decide), block_61_13]
  rw [window_split 16904 14336 15360 16905 (by decide) (by decide), block_61_14]
  rw [window_split 16904 15360 16384 16905 (by decide) (by decide), block_61_15]
  rw [block_61_16]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_62_0 : window 3465 0 1024 = 18 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_62_1 : window 3465 1024 2048 = 18 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_62_2 : window 3465 2048 3072 = 18 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_62_3 : window 3465 3072 3466 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_62 : c 3465 = 62 := by
  rw [count_eq 3465 (by decide)]
  rw [window_split 3465 0 1024 3466 (by decide) (by decide), block_62_0]
  rw [window_split 3465 1024 2048 3466 (by decide) (by decide), block_62_1]
  rw [window_split 3465 2048 3072 3466 (by decide) (by decide), block_62_2]
  rw [block_62_3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_63_0 : window 5880 0 1024 = 12 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_63_1 : window 5880 1024 2048 = 16 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_63_2 : window 5880 2048 3072 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_63_3 : window 5880 3072 4096 = 14 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_63_4 : window 5880 4096 5120 = 12 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_63_5 : window 5880 5120 5881 = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_63 : c 5880 = 63 := by
  rw [count_eq 5880 (by decide)]
  rw [window_split 5880 0 1024 5881 (by decide) (by decide), block_63_0]
  rw [window_split 5880 1024 2048 5881 (by decide) (by decide), block_63_1]
  rw [window_split 5880 2048 3072 5881 (by decide) (by decide), block_63_2]
  rw [window_split 5880 3072 4096 5881 (by decide) (by decide), block_63_3]
  rw [window_split 5880 4096 5120 5881 (by decide) (by decide), block_63_4]
  rw [block_63_5]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_64_0 : window 5475 0 1024 = 20 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_64_1 : window 5475 1024 2048 = 14 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_64_2 : window 5475 2048 3072 = 12 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_64_3 : window 5475 3072 4096 = 10 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_64_4 : window 5475 4096 5120 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_64_5 : window 5475 5120 5476 = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_64 : c 5475 = 64 := by
  rw [count_eq 5475 (by decide)]
  rw [window_split 5475 0 1024 5476 (by decide) (by decide), block_64_0]
  rw [window_split 5475 1024 2048 5476 (by decide) (by decide), block_64_1]
  rw [window_split 5475 2048 3072 5476 (by decide) (by decide), block_64_2]
  rw [window_split 5475 3072 4096 5476 (by decide) (by decide), block_64_3]
  rw [window_split 5475 4096 5120 5476 (by decide) (by decide), block_64_4]
  rw [block_64_5]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_65_0 : window 13680 0 1024 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_65_1 : window 13680 1024 2048 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_65_2 : window 13680 2048 3072 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_65_3 : window 13680 3072 4096 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_65_4 : window 13680 4096 5120 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_65_5 : window 13680 5120 6144 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_65_6 : window 13680 6144 7168 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_65_7 : window 13680 7168 8192 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_65_8 : window 13680 8192 9216 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_65_9 : window 13680 9216 10240 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_65_10 : window 13680 10240 11264 = 10 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_65_11 : window 13680 11264 12288 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_65_12 : window 13680 12288 13312 = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_65_13 : window 13680 13312 13681 = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_65 : c 13680 = 65 := by
  rw [count_eq 13680 (by decide)]
  rw [window_split 13680 0 1024 13681 (by decide) (by decide), block_65_0]
  rw [window_split 13680 1024 2048 13681 (by decide) (by decide), block_65_1]
  rw [window_split 13680 2048 3072 13681 (by decide) (by decide), block_65_2]
  rw [window_split 13680 3072 4096 13681 (by decide) (by decide), block_65_3]
  rw [window_split 13680 4096 5120 13681 (by decide) (by decide), block_65_4]
  rw [window_split 13680 5120 6144 13681 (by decide) (by decide), block_65_5]
  rw [window_split 13680 6144 7168 13681 (by decide) (by decide), block_65_6]
  rw [window_split 13680 7168 8192 13681 (by decide) (by decide), block_65_7]
  rw [window_split 13680 8192 9216 13681 (by decide) (by decide), block_65_8]
  rw [window_split 13680 9216 10240 13681 (by decide) (by decide), block_65_9]
  rw [window_split 13680 10240 11264 13681 (by decide) (by decide), block_65_10]
  rw [window_split 13680 11264 12288 13681 (by decide) (by decide), block_65_11]
  rw [window_split 13680 12288 13312 13681 (by decide) (by decide), block_65_12]
  rw [block_65_13]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_66_0 : window 5145 0 1024 = 20 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_66_1 : window 5145 1024 2048 = 14 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_66_2 : window 5145 2048 3072 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_66_3 : window 5145 3072 4096 = 12 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_66_4 : window 5145 4096 5120 = 14 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_66_5 : window 5145 5120 5146 = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_66 : c 5145 = 66 := by
  rw [count_eq 5145 (by decide)]
  rw [window_split 5145 0 1024 5146 (by decide) (by decide), block_66_0]
  rw [window_split 5145 1024 2048 5146 (by decide) (by decide), block_66_1]
  rw [window_split 5145 2048 3072 5146 (by decide) (by decide), block_66_2]
  rw [window_split 5145 3072 4096 5146 (by decide) (by decide), block_66_3]
  rw [window_split 5145 4096 5120 5146 (by decide) (by decide), block_66_4]
  rw [block_66_5]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_67_0 : window 10890 0 1024 = 10 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_67_1 : window 10890 1024 2048 = 12 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_67_2 : window 10890 2048 3072 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_67_3 : window 10890 3072 4096 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_67_4 : window 10890 4096 5120 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_67_5 : window 10890 5120 6144 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_67_6 : window 10890 6144 7168 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_67_7 : window 10890 7168 8192 = 10 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_67_8 : window 10890 8192 9216 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_67_9 : window 10890 9216 10240 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_67_10 : window 10890 10240 10891 = 5 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_67 : c 10890 = 67 := by
  rw [count_eq 10890 (by decide)]
  rw [window_split 10890 0 1024 10891 (by decide) (by decide), block_67_0]
  rw [window_split 10890 1024 2048 10891 (by decide) (by decide), block_67_1]
  rw [window_split 10890 2048 3072 10891 (by decide) (by decide), block_67_2]
  rw [window_split 10890 3072 4096 10891 (by decide) (by decide), block_67_3]
  rw [window_split 10890 4096 5120 10891 (by decide) (by decide), block_67_4]
  rw [window_split 10890 5120 6144 10891 (by decide) (by decide), block_67_5]
  rw [window_split 10890 6144 7168 10891 (by decide) (by decide), block_67_6]
  rw [window_split 10890 7168 8192 10891 (by decide) (by decide), block_67_7]
  rw [window_split 10890 8192 9216 10891 (by decide) (by decide), block_67_8]
  rw [window_split 10890 9216 10240 10891 (by decide) (by decide), block_67_9]
  rw [block_67_10]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_68_0 : window 5985 0 1024 = 14 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_68_1 : window 5985 1024 2048 = 10 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_68_2 : window 5985 2048 3072 = 14 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_68_3 : window 5985 3072 4096 = 10 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_68_4 : window 5985 4096 5120 = 12 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_68_5 : window 5985 5120 5986 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_68 : c 5985 = 68 := by
  rw [count_eq 5985 (by decide)]
  rw [window_split 5985 0 1024 5986 (by decide) (by decide), block_68_0]
  rw [window_split 5985 1024 2048 5986 (by decide) (by decide), block_68_1]
  rw [window_split 5985 2048 3072 5986 (by decide) (by decide), block_68_2]
  rw [window_split 5985 3072 4096 5986 (by decide) (by decide), block_68_3]
  rw [window_split 5985 4096 5120 5986 (by decide) (by decide), block_68_4]
  rw [block_68_5]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_69_0 : window 8820 0 1024 = 14 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_69_1 : window 8820 1024 2048 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_69_2 : window 8820 2048 3072 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_69_3 : window 8820 3072 4096 = 10 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_69_4 : window 8820 4096 5120 = 10 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_69_5 : window 8820 5120 6144 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_69_6 : window 8820 6144 7168 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_69_7 : window 8820 7168 8192 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_69_8 : window 8820 8192 8821 = 7 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_69 : c 8820 = 69 := by
  rw [count_eq 8820 (by decide)]
  rw [window_split 8820 0 1024 8821 (by decide) (by decide), block_69_0]
  rw [window_split 8820 1024 2048 8821 (by decide) (by decide), block_69_1]
  rw [window_split 8820 2048 3072 8821 (by decide) (by decide), block_69_2]
  rw [window_split 8820 3072 4096 8821 (by decide) (by decide), block_69_3]
  rw [window_split 8820 4096 5120 8821 (by decide) (by decide), block_69_4]
  rw [window_split 8820 5120 6144 8821 (by decide) (by decide), block_69_5]
  rw [window_split 8820 6144 7168 8821 (by decide) (by decide), block_69_6]
  rw [window_split 8820 7168 8192 8821 (by decide) (by decide), block_69_7]
  rw [block_69_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_70_0 : window 5460 0 1024 = 14 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_70_1 : window 5460 1024 2048 = 14 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_70_2 : window 5460 2048 3072 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_70_3 : window 5460 3072 4096 = 12 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_70_4 : window 5460 4096 5120 = 16 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_70_5 : window 5460 5120 5461 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_70 : c 5460 = 70 := by
  rw [count_eq 5460 (by decide)]
  rw [window_split 5460 0 1024 5461 (by decide) (by decide), block_70_0]
  rw [window_split 5460 1024 2048 5461 (by decide) (by decide), block_70_1]
  rw [window_split 5460 2048 3072 5461 (by decide) (by decide), block_70_2]
  rw [window_split 5460 3072 4096 5461 (by decide) (by decide), block_70_3]
  rw [window_split 5460 4096 5120 5461 (by decide) (by decide), block_70_4]
  rw [block_70_5]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_71_0 : window 17490 0 1024 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_71_1 : window 17490 1024 2048 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_71_2 : window 17490 2048 3072 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_71_3 : window 17490 3072 4096 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_71_4 : window 17490 4096 5120 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_71_5 : window 17490 5120 6144 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_71_6 : window 17490 6144 7168 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_71_7 : window 17490 7168 8192 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_71_8 : window 17490 8192 9216 = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_71_9 : window 17490 9216 10240 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_71_10 : window 17490 10240 11264 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_71_11 : window 17490 11264 12288 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_71_12 : window 17490 12288 13312 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_71_13 : window 17490 13312 14336 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_71_14 : window 17490 14336 15360 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_71_15 : window 17490 15360 16384 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_71_16 : window 17490 16384 17408 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_71_17 : window 17490 17408 17491 = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_71 : c 17490 = 71 := by
  rw [count_eq 17490 (by decide)]
  rw [window_split 17490 0 1024 17491 (by decide) (by decide), block_71_0]
  rw [window_split 17490 1024 2048 17491 (by decide) (by decide), block_71_1]
  rw [window_split 17490 2048 3072 17491 (by decide) (by decide), block_71_2]
  rw [window_split 17490 3072 4096 17491 (by decide) (by decide), block_71_3]
  rw [window_split 17490 4096 5120 17491 (by decide) (by decide), block_71_4]
  rw [window_split 17490 5120 6144 17491 (by decide) (by decide), block_71_5]
  rw [window_split 17490 6144 7168 17491 (by decide) (by decide), block_71_6]
  rw [window_split 17490 7168 8192 17491 (by decide) (by decide), block_71_7]
  rw [window_split 17490 8192 9216 17491 (by decide) (by decide), block_71_8]
  rw [window_split 17490 9216 10240 17491 (by decide) (by decide), block_71_9]
  rw [window_split 17490 10240 11264 17491 (by decide) (by decide), block_71_10]
  rw [window_split 17490 11264 12288 17491 (by decide) (by decide), block_71_11]
  rw [window_split 17490 12288 13312 17491 (by decide) (by decide), block_71_12]
  rw [window_split 17490 13312 14336 17491 (by decide) (by decide), block_71_13]
  rw [window_split 17490 14336 15360 17491 (by decide) (by decide), block_71_14]
  rw [window_split 17490 15360 16384 17491 (by decide) (by decide), block_71_15]
  rw [window_split 17490 16384 17408 17491 (by decide) (by decide), block_71_16]
  rw [block_71_17]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_72_0 : window 7140 0 1024 = 18 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_72_1 : window 7140 1024 2048 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_72_2 : window 7140 2048 3072 = 10 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_72_3 : window 7140 3072 4096 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_72_4 : window 7140 4096 5120 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_72_5 : window 7140 5120 6144 = 12 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_72_6 : window 7140 6144 7141 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_72 : c 7140 = 72 := by
  rw [count_eq 7140 (by decide)]
  rw [window_split 7140 0 1024 7141 (by decide) (by decide), block_72_0]
  rw [window_split 7140 1024 2048 7141 (by decide) (by decide), block_72_1]
  rw [window_split 7140 2048 3072 7141 (by decide) (by decide), block_72_2]
  rw [window_split 7140 3072 4096 7141 (by decide) (by decide), block_72_3]
  rw [window_split 7140 4096 5120 7141 (by decide) (by decide), block_72_4]
  rw [window_split 7140 5120 6144 7141 (by decide) (by decide), block_72_5]
  rw [block_72_6]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_73_0 : window 19140 0 1024 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_73_1 : window 19140 1024 2048 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_73_2 : window 19140 2048 3072 = 10 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_73_3 : window 19140 3072 4096 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_73_4 : window 19140 4096 5120 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_73_5 : window 19140 5120 6144 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_73_6 : window 19140 6144 7168 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_73_7 : window 19140 7168 8192 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_73_8 : window 19140 8192 9216 = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_73_9 : window 19140 9216 10240 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_73_10 : window 19140 10240 11264 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_73_11 : window 19140 11264 12288 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_73_12 : window 19140 12288 13312 = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_73_13 : window 19140 13312 14336 = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_73_14 : window 19140 14336 15360 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_73_15 : window 19140 15360 16384 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_73_16 : window 19140 16384 17408 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_73_17 : window 19140 17408 18432 = 10 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_73_18 : window 19140 18432 19141 = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_73 : c 19140 = 73 := by
  rw [count_eq 19140 (by decide)]
  rw [window_split 19140 0 1024 19141 (by decide) (by decide), block_73_0]
  rw [window_split 19140 1024 2048 19141 (by decide) (by decide), block_73_1]
  rw [window_split 19140 2048 3072 19141 (by decide) (by decide), block_73_2]
  rw [window_split 19140 3072 4096 19141 (by decide) (by decide), block_73_3]
  rw [window_split 19140 4096 5120 19141 (by decide) (by decide), block_73_4]
  rw [window_split 19140 5120 6144 19141 (by decide) (by decide), block_73_5]
  rw [window_split 19140 6144 7168 19141 (by decide) (by decide), block_73_6]
  rw [window_split 19140 7168 8192 19141 (by decide) (by decide), block_73_7]
  rw [window_split 19140 8192 9216 19141 (by decide) (by decide), block_73_8]
  rw [window_split 19140 9216 10240 19141 (by decide) (by decide), block_73_9]
  rw [window_split 19140 10240 11264 19141 (by decide) (by decide), block_73_10]
  rw [window_split 19140 11264 12288 19141 (by decide) (by decide), block_73_11]
  rw [window_split 19140 12288 13312 19141 (by decide) (by decide), block_73_12]
  rw [window_split 19140 13312 14336 19141 (by decide) (by decide), block_73_13]
  rw [window_split 19140 14336 15360 19141 (by decide) (by decide), block_73_14]
  rw [window_split 19140 15360 16384 19141 (by decide) (by decide), block_73_15]
  rw [window_split 19140 16384 17408 19141 (by decide) (by decide), block_73_16]
  rw [window_split 19140 17408 18432 19141 (by decide) (by decide), block_73_17]
  rw [block_73_18]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_74_0 : window 5775 0 1024 = 10 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_74_1 : window 5775 1024 2048 = 12 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_74_2 : window 5775 2048 3072 = 18 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_74_3 : window 5775 3072 4096 = 16 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_74_4 : window 5775 4096 5120 = 14 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_74_5 : window 5775 5120 5776 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_74 : c 5775 = 74 := by
  rw [count_eq 5775 (by decide)]
  rw [window_split 5775 0 1024 5776 (by decide) (by decide), block_74_0]
  rw [window_split 5775 1024 2048 5776 (by decide) (by decide), block_74_1]
  rw [window_split 5775 2048 3072 5776 (by decide) (by decide), block_74_2]
  rw [window_split 5775 3072 4096 5776 (by decide) (by decide), block_74_3]
  rw [window_split 5775 4096 5120 5776 (by decide) (by decide), block_74_4]
  rw [block_74_5]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_75_0 : window 17190 0 1024 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_75_1 : window 17190 1024 2048 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_75_2 : window 17190 2048 3072 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_75_3 : window 17190 3072 4096 = 10 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_75_4 : window 17190 4096 5120 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_75_5 : window 17190 5120 6144 = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_75_6 : window 17190 6144 7168 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_75_7 : window 17190 7168 8192 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_75_8 : window 17190 8192 9216 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_75_9 : window 17190 9216 10240 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_75_10 : window 17190 10240 11264 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_75_11 : window 17190 11264 12288 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_75_12 : window 17190 12288 13312 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_75_13 : window 17190 13312 14336 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_75_14 : window 17190 14336 15360 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_75_15 : window 17190 15360 16384 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_75_16 : window 17190 16384 17191 = 3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_75 : c 17190 = 75 := by
  rw [count_eq 17190 (by decide)]
  rw [window_split 17190 0 1024 17191 (by decide) (by decide), block_75_0]
  rw [window_split 17190 1024 2048 17191 (by decide) (by decide), block_75_1]
  rw [window_split 17190 2048 3072 17191 (by decide) (by decide), block_75_2]
  rw [window_split 17190 3072 4096 17191 (by decide) (by decide), block_75_3]
  rw [window_split 17190 4096 5120 17191 (by decide) (by decide), block_75_4]
  rw [window_split 17190 5120 6144 17191 (by decide) (by decide), block_75_5]
  rw [window_split 17190 6144 7168 17191 (by decide) (by decide), block_75_6]
  rw [window_split 17190 7168 8192 17191 (by decide) (by decide), block_75_7]
  rw [window_split 17190 8192 9216 17191 (by decide) (by decide), block_75_8]
  rw [window_split 17190 9216 10240 17191 (by decide) (by decide), block_75_9]
  rw [window_split 17190 10240 11264 17191 (by decide) (by decide), block_75_10]
  rw [window_split 17190 11264 12288 17191 (by decide) (by decide), block_75_11]
  rw [window_split 17190 12288 13312 17191 (by decide) (by decide), block_75_12]
  rw [window_split 17190 13312 14336 17191 (by decide) (by decide), block_75_13]
  rw [window_split 17190 14336 15360 17191 (by decide) (by decide), block_75_14]
  rw [window_split 17190 15360 16384 17191 (by decide) (by decide), block_75_15]
  rw [block_75_16]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_76_0 : window 8190 0 1024 = 14 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_76_1 : window 8190 1024 2048 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_76_2 : window 8190 2048 3072 = 10 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_76_3 : window 8190 3072 4096 = 10 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_76_4 : window 8190 4096 5120 = 10 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_76_5 : window 8190 5120 6144 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_76_6 : window 8190 6144 7168 = 10 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_76_7 : window 8190 7168 8191 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_76 : c 8190 = 76 := by
  rw [count_eq 8190 (by decide)]
  rw [window_split 8190 0 1024 8191 (by decide) (by decide), block_76_0]
  rw [window_split 8190 1024 2048 8191 (by decide) (by decide), block_76_1]
  rw [window_split 8190 2048 3072 8191 (by decide) (by decide), block_76_2]
  rw [window_split 8190 3072 4096 8191 (by decide) (by decide), block_76_3]
  rw [window_split 8190 4096 5120 8191 (by decide) (by decide), block_76_4]
  rw [window_split 8190 5120 6144 8191 (by decide) (by decide), block_76_5]
  rw [window_split 8190 6144 7168 8191 (by decide) (by decide), block_76_6]
  rw [block_76_7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_77_0 : window 11700 0 1024 = 12 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_77_1 : window 11700 1024 2048 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_77_2 : window 11700 2048 3072 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_77_3 : window 11700 3072 4096 = 10 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_77_4 : window 11700 4096 5120 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_77_5 : window 11700 5120 6144 = 10 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_77_6 : window 11700 6144 7168 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_77_7 : window 11700 7168 8192 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_77_8 : window 11700 8192 9216 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_77_9 : window 11700 9216 10240 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_77_10 : window 11700 10240 11264 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_77_11 : window 11700 11264 11701 = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_77 : c 11700 = 77 := by
  rw [count_eq 11700 (by decide)]
  rw [window_split 11700 0 1024 11701 (by decide) (by decide), block_77_0]
  rw [window_split 11700 1024 2048 11701 (by decide) (by decide), block_77_1]
  rw [window_split 11700 2048 3072 11701 (by decide) (by decide), block_77_2]
  rw [window_split 11700 3072 4096 11701 (by decide) (by decide), block_77_3]
  rw [window_split 11700 4096 5120 11701 (by decide) (by decide), block_77_4]
  rw [window_split 11700 5120 6144 11701 (by decide) (by decide), block_77_5]
  rw [window_split 11700 6144 7168 11701 (by decide) (by decide), block_77_6]
  rw [window_split 11700 7168 8192 11701 (by decide) (by decide), block_77_7]
  rw [window_split 11700 8192 9216 11701 (by decide) (by decide), block_77_8]
  rw [window_split 11700 9216 10240 11701 (by decide) (by decide), block_77_9]
  rw [window_split 11700 10240 11264 11701 (by decide) (by decide), block_77_10]
  rw [block_77_11]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_78_0 : window 8625 0 1024 = 16 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_78_1 : window 8625 1024 2048 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_78_2 : window 8625 2048 3072 = 12 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_78_3 : window 8625 3072 4096 = 14 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_78_4 : window 8625 4096 5120 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_78_5 : window 8625 5120 6144 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_78_6 : window 8625 6144 7168 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_78_7 : window 8625 7168 8192 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_78_8 : window 8625 8192 8626 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_78 : c 8625 = 78 := by
  rw [count_eq 8625 (by decide)]
  rw [window_split 8625 0 1024 8626 (by decide) (by decide), block_78_0]
  rw [window_split 8625 1024 2048 8626 (by decide) (by decide), block_78_1]
  rw [window_split 8625 2048 3072 8626 (by decide) (by decide), block_78_2]
  rw [window_split 8625 3072 4096 8626 (by decide) (by decide), block_78_3]
  rw [window_split 8625 4096 5120 8626 (by decide) (by decide), block_78_4]
  rw [window_split 8625 5120 6144 8626 (by decide) (by decide), block_78_5]
  rw [window_split 8625 6144 7168 8626 (by decide) (by decide), block_78_6]
  rw [window_split 8625 7168 8192 8626 (by decide) (by decide), block_78_7]
  rw [block_78_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_79_0 : window 19634 0 1024 = 11 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_79_1 : window 19634 1024 2048 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_79_2 : window 19634 2048 3072 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_79_3 : window 19634 3072 4096 = 5 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_79_4 : window 19634 4096 5120 = 5 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_79_5 : window 19634 5120 6144 = 5 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_79_6 : window 19634 6144 7168 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_79_7 : window 19634 7168 8192 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_79_8 : window 19634 8192 9216 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_79_9 : window 19634 9216 10240 = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_79_10 : window 19634 10240 11264 = 3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_79_11 : window 19634 11264 12288 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_79_12 : window 19634 12288 13312 = 3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_79_13 : window 19634 13312 14336 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_79_14 : window 19634 14336 15360 = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_79_15 : window 19634 15360 16384 = 5 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_79_16 : window 19634 16384 17408 = 3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_79_17 : window 19634 17408 18432 = 5 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_79_18 : window 19634 18432 19456 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_79_19 : window 19634 19456 19635 = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_79 : c 19634 = 79 := by
  rw [count_eq 19634 (by decide)]
  rw [window_split 19634 0 1024 19635 (by decide) (by decide), block_79_0]
  rw [window_split 19634 1024 2048 19635 (by decide) (by decide), block_79_1]
  rw [window_split 19634 2048 3072 19635 (by decide) (by decide), block_79_2]
  rw [window_split 19634 3072 4096 19635 (by decide) (by decide), block_79_3]
  rw [window_split 19634 4096 5120 19635 (by decide) (by decide), block_79_4]
  rw [window_split 19634 5120 6144 19635 (by decide) (by decide), block_79_5]
  rw [window_split 19634 6144 7168 19635 (by decide) (by decide), block_79_6]
  rw [window_split 19634 7168 8192 19635 (by decide) (by decide), block_79_7]
  rw [window_split 19634 8192 9216 19635 (by decide) (by decide), block_79_8]
  rw [window_split 19634 9216 10240 19635 (by decide) (by decide), block_79_9]
  rw [window_split 19634 10240 11264 19635 (by decide) (by decide), block_79_10]
  rw [window_split 19634 11264 12288 19635 (by decide) (by decide), block_79_11]
  rw [window_split 19634 12288 13312 19635 (by decide) (by decide), block_79_12]
  rw [window_split 19634 13312 14336 19635 (by decide) (by decide), block_79_13]
  rw [window_split 19634 14336 15360 19635 (by decide) (by decide), block_79_14]
  rw [window_split 19634 15360 16384 19635 (by decide) (by decide), block_79_15]
  rw [window_split 19634 16384 17408 19635 (by decide) (by decide), block_79_16]
  rw [window_split 19634 17408 18432 19635 (by decide) (by decide), block_79_17]
  rw [window_split 19634 18432 19456 19635 (by decide) (by decide), block_79_18]
  rw [block_79_19]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_80_0 : window 8610 0 1024 = 12 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_80_1 : window 8610 1024 2048 = 12 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_80_2 : window 8610 2048 3072 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_80_3 : window 8610 3072 4096 = 12 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_80_4 : window 8610 4096 5120 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_80_5 : window 8610 5120 6144 = 10 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_80_6 : window 8610 6144 7168 = 12 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_80_7 : window 8610 7168 8192 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_80_8 : window 8610 8192 8611 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_80 : c 8610 = 80 := by
  rw [count_eq 8610 (by decide)]
  rw [window_split 8610 0 1024 8611 (by decide) (by decide), block_80_0]
  rw [window_split 8610 1024 2048 8611 (by decide) (by decide), block_80_1]
  rw [window_split 8610 2048 3072 8611 (by decide) (by decide), block_80_2]
  rw [window_split 8610 3072 4096 8611 (by decide) (by decide), block_80_3]
  rw [window_split 8610 4096 5120 8611 (by decide) (by decide), block_80_4]
  rw [window_split 8610 5120 6144 8611 (by decide) (by decide), block_80_5]
  rw [window_split 8610 6144 7168 8611 (by decide) (by decide), block_80_6]
  rw [window_split 8610 7168 8192 8611 (by decide) (by decide), block_80_7]
  rw [block_80_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_81_0 : window 16830 0 1024 = 12 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_81_1 : window 16830 1024 2048 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_81_2 : window 16830 2048 3072 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_81_3 : window 16830 3072 4096 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_81_4 : window 16830 4096 5120 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_81_5 : window 16830 5120 6144 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_81_6 : window 16830 6144 7168 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_81_7 : window 16830 7168 8192 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_81_8 : window 16830 8192 9216 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_81_9 : window 16830 9216 10240 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_81_10 : window 16830 10240 11264 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_81_11 : window 16830 11264 12288 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_81_12 : window 16830 12288 13312 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_81_13 : window 16830 13312 14336 = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_81_14 : window 16830 14336 15360 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_81_15 : window 16830 15360 16384 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_81_16 : window 16830 16384 16831 = 5 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_81 : c 16830 = 81 := by
  rw [count_eq 16830 (by decide)]
  rw [window_split 16830 0 1024 16831 (by decide) (by decide), block_81_0]
  rw [window_split 16830 1024 2048 16831 (by decide) (by decide), block_81_1]
  rw [window_split 16830 2048 3072 16831 (by decide) (by decide), block_81_2]
  rw [window_split 16830 3072 4096 16831 (by decide) (by decide), block_81_3]
  rw [window_split 16830 4096 5120 16831 (by decide) (by decide), block_81_4]
  rw [window_split 16830 5120 6144 16831 (by decide) (by decide), block_81_5]
  rw [window_split 16830 6144 7168 16831 (by decide) (by decide), block_81_6]
  rw [window_split 16830 7168 8192 16831 (by decide) (by decide), block_81_7]
  rw [window_split 16830 8192 9216 16831 (by decide) (by decide), block_81_8]
  rw [window_split 16830 9216 10240 16831 (by decide) (by decide), block_81_9]
  rw [window_split 16830 10240 11264 16831 (by decide) (by decide), block_81_10]
  rw [window_split 16830 11264 12288 16831 (by decide) (by decide), block_81_11]
  rw [window_split 16830 12288 13312 16831 (by decide) (by decide), block_81_12]
  rw [window_split 16830 13312 14336 16831 (by decide) (by decide), block_81_13]
  rw [window_split 16830 14336 15360 16831 (by decide) (by decide), block_81_14]
  rw [window_split 16830 15360 16384 16831 (by decide) (by decide), block_81_15]
  rw [block_81_16]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_82_0 : window 9030 0 1024 = 22 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_82_1 : window 9030 1024 2048 = 14 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_82_2 : window 9030 2048 3072 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_82_3 : window 9030 3072 4096 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_82_4 : window 9030 4096 5120 = 10 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_82_5 : window 9030 5120 6144 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_82_6 : window 9030 6144 7168 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_82_7 : window 9030 7168 8192 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_82_8 : window 9030 8192 9031 = 10 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_82 : c 9030 = 82 := by
  rw [count_eq 9030 (by decide)]
  rw [window_split 9030 0 1024 9031 (by decide) (by decide), block_82_0]
  rw [window_split 9030 1024 2048 9031 (by decide) (by decide), block_82_1]
  rw [window_split 9030 2048 3072 9031 (by decide) (by decide), block_82_2]
  rw [window_split 9030 3072 4096 9031 (by decide) (by decide), block_82_3]
  rw [window_split 9030 4096 5120 9031 (by decide) (by decide), block_82_4]
  rw [window_split 9030 5120 6144 9031 (by decide) (by decide), block_82_5]
  rw [window_split 9030 6144 7168 9031 (by decide) (by decide), block_82_6]
  rw [window_split 9030 7168 8192 9031 (by decide) (by decide), block_82_7]
  rw [block_82_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_83_0 : window 29760 0 1024 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_83_1 : window 29760 1024 2048 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_83_2 : window 29760 2048 3072 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_83_3 : window 29760 3072 4096 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_83_4 : window 29760 4096 5120 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_83_5 : window 29760 5120 6144 = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_83_6 : window 29760 6144 7168 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_83_7 : window 29760 7168 8192 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_83_8 : window 29760 8192 9216 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_83_9 : window 29760 9216 10240 = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_83_10 : window 29760 10240 11264 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_83_11 : window 29760 11264 12288 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_83_12 : window 29760 12288 13312 = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_83_13 : window 29760 13312 14336 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_83_14 : window 29760 14336 15360 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_83_15 : window 29760 15360 16384 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_83_16 : window 29760 16384 17408 = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_83_17 : window 29760 17408 18432 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_83_18 : window 29760 18432 19456 = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_83_19 : window 29760 19456 20480 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_83_20 : window 29760 20480 21504 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_83_21 : window 29760 21504 22528 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_83_22 : window 29760 22528 23552 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_83_23 : window 29760 23552 24576 = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_83_24 : window 29760 24576 25600 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_83_25 : window 29760 25600 26624 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_83_26 : window 29760 26624 27648 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_83_27 : window 29760 27648 28672 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_83_28 : window 29760 28672 29696 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_83_29 : window 29760 29696 29761 = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_83 : c 29760 = 83 := by
  rw [count_eq 29760 (by decide)]
  rw [window_split 29760 0 1024 29761 (by decide) (by decide), block_83_0]
  rw [window_split 29760 1024 2048 29761 (by decide) (by decide), block_83_1]
  rw [window_split 29760 2048 3072 29761 (by decide) (by decide), block_83_2]
  rw [window_split 29760 3072 4096 29761 (by decide) (by decide), block_83_3]
  rw [window_split 29760 4096 5120 29761 (by decide) (by decide), block_83_4]
  rw [window_split 29760 5120 6144 29761 (by decide) (by decide), block_83_5]
  rw [window_split 29760 6144 7168 29761 (by decide) (by decide), block_83_6]
  rw [window_split 29760 7168 8192 29761 (by decide) (by decide), block_83_7]
  rw [window_split 29760 8192 9216 29761 (by decide) (by decide), block_83_8]
  rw [window_split 29760 9216 10240 29761 (by decide) (by decide), block_83_9]
  rw [window_split 29760 10240 11264 29761 (by decide) (by decide), block_83_10]
  rw [window_split 29760 11264 12288 29761 (by decide) (by decide), block_83_11]
  rw [window_split 29760 12288 13312 29761 (by decide) (by decide), block_83_12]
  rw [window_split 29760 13312 14336 29761 (by decide) (by decide), block_83_13]
  rw [window_split 29760 14336 15360 29761 (by decide) (by decide), block_83_14]
  rw [window_split 29760 15360 16384 29761 (by decide) (by decide), block_83_15]
  rw [window_split 29760 16384 17408 29761 (by decide) (by decide), block_83_16]
  rw [window_split 29760 17408 18432 29761 (by decide) (by decide), block_83_17]
  rw [window_split 29760 18432 19456 29761 (by decide) (by decide), block_83_18]
  rw [window_split 29760 19456 20480 29761 (by decide) (by decide), block_83_19]
  rw [window_split 29760 20480 21504 29761 (by decide) (by decide), block_83_20]
  rw [window_split 29760 21504 22528 29761 (by decide) (by decide), block_83_21]
  rw [window_split 29760 22528 23552 29761 (by decide) (by decide), block_83_22]
  rw [window_split 29760 23552 24576 29761 (by decide) (by decide), block_83_23]
  rw [window_split 29760 24576 25600 29761 (by decide) (by decide), block_83_24]
  rw [window_split 29760 25600 26624 29761 (by decide) (by decide), block_83_25]
  rw [window_split 29760 26624 27648 29761 (by decide) (by decide), block_83_26]
  rw [window_split 29760 27648 28672 29761 (by decide) (by decide), block_83_27]
  rw [window_split 29760 28672 29696 29761 (by decide) (by decide), block_83_28]
  rw [block_83_29]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_84_0 : window 8085 0 1024 = 18 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_84_1 : window 8085 1024 2048 = 10 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_84_2 : window 8085 2048 3072 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_84_3 : window 8085 3072 4096 = 10 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_84_4 : window 8085 4096 5120 = 10 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_84_5 : window 8085 5120 6144 = 12 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_84_6 : window 8085 6144 7168 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_84_7 : window 8085 7168 8086 = 10 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_84 : c 8085 = 84 := by
  rw [count_eq 8085 (by decide)]
  rw [window_split 8085 0 1024 8086 (by decide) (by decide), block_84_0]
  rw [window_split 8085 1024 2048 8086 (by decide) (by decide), block_84_1]
  rw [window_split 8085 2048 3072 8086 (by decide) (by decide), block_84_2]
  rw [window_split 8085 3072 4096 8086 (by decide) (by decide), block_84_3]
  rw [window_split 8085 4096 5120 8086 (by decide) (by decide), block_84_4]
  rw [window_split 8085 5120 6144 8086 (by decide) (by decide), block_84_5]
  rw [window_split 8085 6144 7168 8086 (by decide) (by decide), block_84_6]
  rw [block_84_7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_85_0 : window 21944 0 1024 = 7 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_85_1 : window 21944 1024 2048 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_85_2 : window 21944 2048 3072 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_85_3 : window 21944 3072 4096 = 5 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_85_4 : window 21944 4096 5120 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_85_5 : window 21944 5120 6144 = 3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_85_6 : window 21944 6144 7168 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_85_7 : window 21944 7168 8192 = 3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_85_8 : window 21944 8192 9216 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_85_9 : window 21944 9216 10240 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_85_10 : window 21944 10240 11264 = 5 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_85_11 : window 21944 11264 12288 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_85_12 : window 21944 12288 13312 = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_85_13 : window 21944 13312 14336 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_85_14 : window 21944 14336 15360 = 3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_85_15 : window 21944 15360 16384 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_85_16 : window 21944 16384 17408 = 5 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_85_17 : window 21944 17408 18432 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_85_18 : window 21944 18432 19456 = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_85_19 : window 21944 19456 20480 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_85_20 : window 21944 20480 21504 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_85_21 : window 21944 21504 21945 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_85 : c 21944 = 85 := by
  rw [count_eq 21944 (by decide)]
  rw [window_split 21944 0 1024 21945 (by decide) (by decide), block_85_0]
  rw [window_split 21944 1024 2048 21945 (by decide) (by decide), block_85_1]
  rw [window_split 21944 2048 3072 21945 (by decide) (by decide), block_85_2]
  rw [window_split 21944 3072 4096 21945 (by decide) (by decide), block_85_3]
  rw [window_split 21944 4096 5120 21945 (by decide) (by decide), block_85_4]
  rw [window_split 21944 5120 6144 21945 (by decide) (by decide), block_85_5]
  rw [window_split 21944 6144 7168 21945 (by decide) (by decide), block_85_6]
  rw [window_split 21944 7168 8192 21945 (by decide) (by decide), block_85_7]
  rw [window_split 21944 8192 9216 21945 (by decide) (by decide), block_85_8]
  rw [window_split 21944 9216 10240 21945 (by decide) (by decide), block_85_9]
  rw [window_split 21944 10240 11264 21945 (by decide) (by decide), block_85_10]
  rw [window_split 21944 11264 12288 21945 (by decide) (by decide), block_85_11]
  rw [window_split 21944 12288 13312 21945 (by decide) (by decide), block_85_12]
  rw [window_split 21944 13312 14336 21945 (by decide) (by decide), block_85_13]
  rw [window_split 21944 14336 15360 21945 (by decide) (by decide), block_85_14]
  rw [window_split 21944 15360 16384 21945 (by decide) (by decide), block_85_15]
  rw [window_split 21944 16384 17408 21945 (by decide) (by decide), block_85_16]
  rw [window_split 21944 17408 18432 21945 (by decide) (by decide), block_85_17]
  rw [window_split 21944 18432 19456 21945 (by decide) (by decide), block_85_18]
  rw [window_split 21944 19456 20480 21945 (by decide) (by decide), block_85_19]
  rw [window_split 21944 20480 21504 21945 (by decide) (by decide), block_85_20]
  rw [block_85_21]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_86_0 : window 11571 0 1024 = 14 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_86_1 : window 11571 1024 2048 = 10 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_86_2 : window 11571 2048 3072 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_86_3 : window 11571 3072 4096 = 14 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_86_4 : window 11571 4096 5120 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_86_5 : window 11571 5120 6144 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_86_6 : window 11571 6144 7168 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_86_7 : window 11571 7168 8192 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_86_8 : window 11571 8192 9216 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_86_9 : window 11571 9216 10240 = 10 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_86_10 : window 11571 10240 11264 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_86_11 : window 11571 11264 11572 = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_86 : c 11571 = 86 := by
  rw [count_eq 11571 (by decide)]
  rw [window_split 11571 0 1024 11572 (by decide) (by decide), block_86_0]
  rw [window_split 11571 1024 2048 11572 (by decide) (by decide), block_86_1]
  rw [window_split 11571 2048 3072 11572 (by decide) (by decide), block_86_2]
  rw [window_split 11571 3072 4096 11572 (by decide) (by decide), block_86_3]
  rw [window_split 11571 4096 5120 11572 (by decide) (by decide), block_86_4]
  rw [window_split 11571 5120 6144 11572 (by decide) (by decide), block_86_5]
  rw [window_split 11571 6144 7168 11572 (by decide) (by decide), block_86_6]
  rw [window_split 11571 7168 8192 11572 (by decide) (by decide), block_86_7]
  rw [window_split 11571 8192 9216 11572 (by decide) (by decide), block_86_8]
  rw [window_split 11571 9216 10240 11572 (by decide) (by decide), block_86_9]
  rw [window_split 11571 10240 11264 11572 (by decide) (by decide), block_86_10]
  rw [block_86_11]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_87_0 : window 9240 0 1024 = 20 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_87_1 : window 9240 1024 2048 = 12 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_87_2 : window 9240 2048 3072 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_87_3 : window 9240 3072 4096 = 10 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_87_4 : window 9240 4096 5120 = 16 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_87_5 : window 9240 5120 6144 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_87_6 : window 9240 6144 7168 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_87_7 : window 9240 7168 8192 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_87_8 : window 9240 8192 9216 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_87_9 : window 9240 9216 9241 = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_87 : c 9240 = 87 := by
  rw [count_eq 9240 (by decide)]
  rw [window_split 9240 0 1024 9241 (by decide) (by decide), block_87_0]
  rw [window_split 9240 1024 2048 9241 (by decide) (by decide), block_87_1]
  rw [window_split 9240 2048 3072 9241 (by decide) (by decide), block_87_2]
  rw [window_split 9240 3072 4096 9241 (by decide) (by decide), block_87_3]
  rw [window_split 9240 4096 5120 9241 (by decide) (by decide), block_87_4]
  rw [window_split 9240 5120 6144 9241 (by decide) (by decide), block_87_5]
  rw [window_split 9240 6144 7168 9241 (by decide) (by decide), block_87_6]
  rw [window_split 9240 7168 8192 9241 (by decide) (by decide), block_87_7]
  rw [window_split 9240 8192 9216 9241 (by decide) (by decide), block_87_8]
  rw [block_87_9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_88_0 : window 6930 0 1024 = 18 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_88_1 : window 6930 1024 2048 = 14 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_88_2 : window 6930 2048 3072 = 16 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_88_3 : window 6930 3072 4096 = 20 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_88_4 : window 6930 4096 5120 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_88_5 : window 6930 5120 6144 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_88_6 : window 6930 6144 6931 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_88 : c 6930 = 88 := by
  rw [count_eq 6930 (by decide)]
  rw [window_split 6930 0 1024 6931 (by decide) (by decide), block_88_0]
  rw [window_split 6930 1024 2048 6931 (by decide) (by decide), block_88_1]
  rw [window_split 6930 2048 3072 6931 (by decide) (by decide), block_88_2]
  rw [window_split 6930 3072 4096 6931 (by decide) (by decide), block_88_3]
  rw [window_split 6930 4096 5120 6931 (by decide) (by decide), block_88_4]
  rw [window_split 6930 5120 6144 6931 (by decide) (by decide), block_88_5]
  rw [block_88_6]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_89_0 : window 35699 0 1024 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_89_1 : window 35699 1024 2048 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_89_2 : window 35699 2048 3072 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_89_3 : window 35699 3072 4096 = 3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_89_4 : window 35699 4096 5120 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_89_5 : window 35699 5120 6144 = 3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_89_6 : window 35699 6144 7168 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_89_7 : window 35699 7168 8192 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_89_8 : window 35699 8192 9216 = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_89_9 : window 35699 9216 10240 = 3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_89_10 : window 35699 10240 11264 = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_89_11 : window 35699 11264 12288 = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_89_12 : window 35699 12288 13312 = 3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_89_13 : window 35699 13312 14336 = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_89_14 : window 35699 14336 15360 = 3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_89_15 : window 35699 15360 16384 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_89_16 : window 35699 16384 17408 = 3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_89_17 : window 35699 17408 18432 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_89_18 : window 35699 18432 19456 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_89_19 : window 35699 19456 20480 = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_89_20 : window 35699 20480 21504 = 3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_89_21 : window 35699 21504 22528 = 3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_89_22 : window 35699 22528 23552 = 3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_89_23 : window 35699 23552 24576 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_89_24 : window 35699 24576 25600 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_89_25 : window 35699 25600 26624 = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_89_26 : window 35699 26624 27648 = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_89_27 : window 35699 27648 28672 = 3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_89_28 : window 35699 28672 29696 = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_89_29 : window 35699 29696 30720 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_89_30 : window 35699 30720 31744 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_89_31 : window 35699 31744 32768 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_89_32 : window 35699 32768 33792 = 5 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_89_33 : window 35699 33792 34816 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_89_34 : window 35699 34816 35700 = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_89 : c 35699 = 89 := by
  rw [count_eq 35699 (by decide)]
  rw [window_split 35699 0 1024 35700 (by decide) (by decide), block_89_0]
  rw [window_split 35699 1024 2048 35700 (by decide) (by decide), block_89_1]
  rw [window_split 35699 2048 3072 35700 (by decide) (by decide), block_89_2]
  rw [window_split 35699 3072 4096 35700 (by decide) (by decide), block_89_3]
  rw [window_split 35699 4096 5120 35700 (by decide) (by decide), block_89_4]
  rw [window_split 35699 5120 6144 35700 (by decide) (by decide), block_89_5]
  rw [window_split 35699 6144 7168 35700 (by decide) (by decide), block_89_6]
  rw [window_split 35699 7168 8192 35700 (by decide) (by decide), block_89_7]
  rw [window_split 35699 8192 9216 35700 (by decide) (by decide), block_89_8]
  rw [window_split 35699 9216 10240 35700 (by decide) (by decide), block_89_9]
  rw [window_split 35699 10240 11264 35700 (by decide) (by decide), block_89_10]
  rw [window_split 35699 11264 12288 35700 (by decide) (by decide), block_89_11]
  rw [window_split 35699 12288 13312 35700 (by decide) (by decide), block_89_12]
  rw [window_split 35699 13312 14336 35700 (by decide) (by decide), block_89_13]
  rw [window_split 35699 14336 15360 35700 (by decide) (by decide), block_89_14]
  rw [window_split 35699 15360 16384 35700 (by decide) (by decide), block_89_15]
  rw [window_split 35699 16384 17408 35700 (by decide) (by decide), block_89_16]
  rw [window_split 35699 17408 18432 35700 (by decide) (by decide), block_89_17]
  rw [window_split 35699 18432 19456 35700 (by decide) (by decide), block_89_18]
  rw [window_split 35699 19456 20480 35700 (by decide) (by decide), block_89_19]
  rw [window_split 35699 20480 21504 35700 (by decide) (by decide), block_89_20]
  rw [window_split 35699 21504 22528 35700 (by decide) (by decide), block_89_21]
  rw [window_split 35699 22528 23552 35700 (by decide) (by decide), block_89_22]
  rw [window_split 35699 23552 24576 35700 (by decide) (by decide), block_89_23]
  rw [window_split 35699 24576 25600 35700 (by decide) (by decide), block_89_24]
  rw [window_split 35699 25600 26624 35700 (by decide) (by decide), block_89_25]
  rw [window_split 35699 26624 27648 35700 (by decide) (by decide), block_89_26]
  rw [window_split 35699 27648 28672 35700 (by decide) (by decide), block_89_27]
  rw [window_split 35699 28672 29696 35700 (by decide) (by decide), block_89_28]
  rw [window_split 35699 29696 30720 35700 (by decide) (by decide), block_89_29]
  rw [window_split 35699 30720 31744 35700 (by decide) (by decide), block_89_30]
  rw [window_split 35699 31744 32768 35700 (by decide) (by decide), block_89_31]
  rw [window_split 35699 32768 33792 35700 (by decide) (by decide), block_89_32]
  rw [window_split 35699 33792 34816 35700 (by decide) (by decide), block_89_33]
  rw [block_89_34]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_90_0 : window 10065 0 1024 = 10 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_90_1 : window 10065 1024 2048 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_90_2 : window 10065 2048 3072 = 14 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_90_3 : window 10065 3072 4096 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_90_4 : window 10065 4096 5120 = 10 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_90_5 : window 10065 5120 6144 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_90_6 : window 10065 6144 7168 = 10 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_90_7 : window 10065 7168 8192 = 10 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_90_8 : window 10065 8192 9216 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_90_9 : window 10065 9216 10066 = 10 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_90 : c 10065 = 90 := by
  rw [count_eq 10065 (by decide)]
  rw [window_split 10065 0 1024 10066 (by decide) (by decide), block_90_0]
  rw [window_split 10065 1024 2048 10066 (by decide) (by decide), block_90_1]
  rw [window_split 10065 2048 3072 10066 (by decide) (by decide), block_90_2]
  rw [window_split 10065 3072 4096 10066 (by decide) (by decide), block_90_3]
  rw [window_split 10065 4096 5120 10066 (by decide) (by decide), block_90_4]
  rw [window_split 10065 5120 6144 10066 (by decide) (by decide), block_90_5]
  rw [window_split 10065 6144 7168 10066 (by decide) (by decide), block_90_6]
  rw [window_split 10065 7168 8192 10066 (by decide) (by decide), block_90_7]
  rw [window_split 10065 8192 9216 10066 (by decide) (by decide), block_90_8]
  rw [block_90_9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_91_0 : window 10710 0 1024 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_91_1 : window 10710 1024 2048 = 14 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_91_2 : window 10710 2048 3072 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_91_3 : window 10710 3072 4096 = 20 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_91_4 : window 10710 4096 5120 = 10 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_91_5 : window 10710 5120 6144 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_91_6 : window 10710 6144 7168 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_91_7 : window 10710 7168 8192 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_91_8 : window 10710 8192 9216 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_91_9 : window 10710 9216 10240 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_91_10 : window 10710 10240 10711 = 5 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_91 : c 10710 = 91 := by
  rw [count_eq 10710 (by decide)]
  rw [window_split 10710 0 1024 10711 (by decide) (by decide), block_91_0]
  rw [window_split 10710 1024 2048 10711 (by decide) (by decide), block_91_1]
  rw [window_split 10710 2048 3072 10711 (by decide) (by decide), block_91_2]
  rw [window_split 10710 3072 4096 10711 (by decide) (by decide), block_91_3]
  rw [window_split 10710 4096 5120 10711 (by decide) (by decide), block_91_4]
  rw [window_split 10710 5120 6144 10711 (by decide) (by decide), block_91_5]
  rw [window_split 10710 6144 7168 10711 (by decide) (by decide), block_91_6]
  rw [window_split 10710 7168 8192 10711 (by decide) (by decide), block_91_7]
  rw [window_split 10710 8192 9216 10711 (by decide) (by decide), block_91_8]
  rw [window_split 10710 9216 10240 10711 (by decide) (by decide), block_91_9]
  rw [block_91_10]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_92_0 : window 8925 0 1024 = 22 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_92_1 : window 8925 1024 2048 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_92_2 : window 8925 2048 3072 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_92_3 : window 8925 3072 4096 = 18 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_92_4 : window 8925 4096 5120 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_92_5 : window 8925 5120 6144 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_92_6 : window 8925 6144 7168 = 12 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_92_7 : window 8925 7168 8192 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_92_8 : window 8925 8192 8926 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_92 : c 8925 = 92 := by
  rw [count_eq 8925 (by decide)]
  rw [window_split 8925 0 1024 8926 (by decide) (by decide), block_92_0]
  rw [window_split 8925 1024 2048 8926 (by decide) (by decide), block_92_1]
  rw [window_split 8925 2048 3072 8926 (by decide) (by decide), block_92_2]
  rw [window_split 8925 3072 4096 8926 (by decide) (by decide), block_92_3]
  rw [window_split 8925 4096 5120 8926 (by decide) (by decide), block_92_4]
  rw [window_split 8925 5120 6144 8926 (by decide) (by decide), block_92_5]
  rw [window_split 8925 6144 7168 8926 (by decide) (by decide), block_92_6]
  rw [window_split 8925 7168 8192 8926 (by decide) (by decide), block_92_7]
  rw [block_92_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_93_0 : window 19890 0 1024 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_93_1 : window 19890 1024 2048 = 10 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_93_2 : window 19890 2048 3072 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_93_3 : window 19890 3072 4096 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_93_4 : window 19890 4096 5120 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_93_5 : window 19890 5120 6144 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_93_6 : window 19890 6144 7168 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_93_7 : window 19890 7168 8192 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_93_8 : window 19890 8192 9216 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_93_9 : window 19890 9216 10240 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_93_10 : window 19890 10240 11264 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_93_11 : window 19890 11264 12288 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_93_12 : window 19890 12288 13312 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_93_13 : window 19890 13312 14336 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_93_14 : window 19890 14336 15360 = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_93_15 : window 19890 15360 16384 = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_93_16 : window 19890 16384 17408 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_93_17 : window 19890 17408 18432 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_93_18 : window 19890 18432 19456 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_93_19 : window 19890 19456 19891 = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_93 : c 19890 = 93 := by
  rw [count_eq 19890 (by decide)]
  rw [window_split 19890 0 1024 19891 (by decide) (by decide), block_93_0]
  rw [window_split 19890 1024 2048 19891 (by decide) (by decide), block_93_1]
  rw [window_split 19890 2048 3072 19891 (by decide) (by decide), block_93_2]
  rw [window_split 19890 3072 4096 19891 (by decide) (by decide), block_93_3]
  rw [window_split 19890 4096 5120 19891 (by decide) (by decide), block_93_4]
  rw [window_split 19890 5120 6144 19891 (by decide) (by decide), block_93_5]
  rw [window_split 19890 6144 7168 19891 (by decide) (by decide), block_93_6]
  rw [window_split 19890 7168 8192 19891 (by decide) (by decide), block_93_7]
  rw [window_split 19890 8192 9216 19891 (by decide) (by decide), block_93_8]
  rw [window_split 19890 9216 10240 19891 (by decide) (by decide), block_93_9]
  rw [window_split 19890 10240 11264 19891 (by decide) (by decide), block_93_10]
  rw [window_split 19890 11264 12288 19891 (by decide) (by decide), block_93_11]
  rw [window_split 19890 12288 13312 19891 (by decide) (by decide), block_93_12]
  rw [window_split 19890 13312 14336 19891 (by decide) (by decide), block_93_13]
  rw [window_split 19890 14336 15360 19891 (by decide) (by decide), block_93_14]
  rw [window_split 19890 15360 16384 19891 (by decide) (by decide), block_93_15]
  rw [window_split 19890 16384 17408 19891 (by decide) (by decide), block_93_16]
  rw [window_split 19890 17408 18432 19891 (by decide) (by decide), block_93_17]
  rw [window_split 19890 18432 19456 19891 (by decide) (by decide), block_93_18]
  rw [block_93_19]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_94_0 : window 8295 0 1024 = 10 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_94_1 : window 8295 1024 2048 = 14 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_94_2 : window 8295 2048 3072 = 14 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_94_3 : window 8295 3072 4096 = 12 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_94_4 : window 8295 4096 5120 = 12 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_94_5 : window 8295 5120 6144 = 12 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_94_6 : window 8295 6144 7168 = 12 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_94_7 : window 8295 7168 8192 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_94_8 : window 8295 8192 8296 = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_94 : c 8295 = 94 := by
  rw [count_eq 8295 (by decide)]
  rw [window_split 8295 0 1024 8296 (by decide) (by decide), block_94_0]
  rw [window_split 8295 1024 2048 8296 (by decide) (by decide), block_94_1]
  rw [window_split 8295 2048 3072 8296 (by decide) (by decide), block_94_2]
  rw [window_split 8295 3072 4096 8296 (by decide) (by decide), block_94_3]
  rw [window_split 8295 4096 5120 8296 (by decide) (by decide), block_94_4]
  rw [window_split 8295 5120 6144 8296 (by decide) (by decide), block_94_5]
  rw [window_split 8295 6144 7168 8296 (by decide) (by decide), block_94_6]
  rw [window_split 8295 7168 8192 8296 (by decide) (by decide), block_94_7]
  rw [block_94_8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_95_0 : window 27929 0 1024 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_95_1 : window 27929 1024 2048 = 3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_95_2 : window 27929 2048 3072 = 7 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_95_3 : window 27929 3072 4096 = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_95_4 : window 27929 4096 5120 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_95_5 : window 27929 5120 6144 = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_95_6 : window 27929 6144 7168 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_95_7 : window 27929 7168 8192 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_95_8 : window 27929 8192 9216 = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_95_9 : window 27929 9216 10240 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_95_10 : window 27929 10240 11264 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_95_11 : window 27929 11264 12288 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_95_12 : window 27929 12288 13312 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_95_13 : window 27929 13312 14336 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_95_14 : window 27929 14336 15360 = 3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_95_15 : window 27929 15360 16384 = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_95_16 : window 27929 16384 17408 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_95_17 : window 27929 17408 18432 = 3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_95_18 : window 27929 18432 19456 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_95_19 : window 27929 19456 20480 = 3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_95_20 : window 27929 20480 21504 = 5 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_95_21 : window 27929 21504 22528 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_95_22 : window 27929 22528 23552 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_95_23 : window 27929 23552 24576 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_95_24 : window 27929 24576 25600 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_95_25 : window 27929 25600 26624 = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_95_26 : window 27929 26624 27648 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_95_27 : window 27929 27648 27930 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_95 : c 27929 = 95 := by
  rw [count_eq 27929 (by decide)]
  rw [window_split 27929 0 1024 27930 (by decide) (by decide), block_95_0]
  rw [window_split 27929 1024 2048 27930 (by decide) (by decide), block_95_1]
  rw [window_split 27929 2048 3072 27930 (by decide) (by decide), block_95_2]
  rw [window_split 27929 3072 4096 27930 (by decide) (by decide), block_95_3]
  rw [window_split 27929 4096 5120 27930 (by decide) (by decide), block_95_4]
  rw [window_split 27929 5120 6144 27930 (by decide) (by decide), block_95_5]
  rw [window_split 27929 6144 7168 27930 (by decide) (by decide), block_95_6]
  rw [window_split 27929 7168 8192 27930 (by decide) (by decide), block_95_7]
  rw [window_split 27929 8192 9216 27930 (by decide) (by decide), block_95_8]
  rw [window_split 27929 9216 10240 27930 (by decide) (by decide), block_95_9]
  rw [window_split 27929 10240 11264 27930 (by decide) (by decide), block_95_10]
  rw [window_split 27929 11264 12288 27930 (by decide) (by decide), block_95_11]
  rw [window_split 27929 12288 13312 27930 (by decide) (by decide), block_95_12]
  rw [window_split 27929 13312 14336 27930 (by decide) (by decide), block_95_13]
  rw [window_split 27929 14336 15360 27930 (by decide) (by decide), block_95_14]
  rw [window_split 27929 15360 16384 27930 (by decide) (by decide), block_95_15]
  rw [window_split 27929 16384 17408 27930 (by decide) (by decide), block_95_16]
  rw [window_split 27929 17408 18432 27930 (by decide) (by decide), block_95_17]
  rw [window_split 27929 18432 19456 27930 (by decide) (by decide), block_95_18]
  rw [window_split 27929 19456 20480 27930 (by decide) (by decide), block_95_19]
  rw [window_split 27929 20480 21504 27930 (by decide) (by decide), block_95_20]
  rw [window_split 27929 21504 22528 27930 (by decide) (by decide), block_95_21]
  rw [window_split 27929 22528 23552 27930 (by decide) (by decide), block_95_22]
  rw [window_split 27929 23552 24576 27930 (by decide) (by decide), block_95_23]
  rw [window_split 27929 24576 25600 27930 (by decide) (by decide), block_95_24]
  rw [window_split 27929 25600 26624 27930 (by decide) (by decide), block_95_25]
  rw [window_split 27929 26624 27648 27930 (by decide) (by decide), block_95_26]
  rw [block_95_27]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_96_0 : window 12285 0 1024 = 12 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_96_1 : window 12285 1024 2048 = 16 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_96_2 : window 12285 2048 3072 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_96_3 : window 12285 3072 4096 = 16 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_96_4 : window 12285 4096 5120 = 10 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_96_5 : window 12285 5120 6144 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_96_6 : window 12285 6144 7168 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_96_7 : window 12285 7168 8192 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_96_8 : window 12285 8192 9216 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_96_9 : window 12285 9216 10240 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_96_10 : window 12285 10240 11264 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_96_11 : window 12285 11264 12286 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_96 : c 12285 = 96 := by
  rw [count_eq 12285 (by decide)]
  rw [window_split 12285 0 1024 12286 (by decide) (by decide), block_96_0]
  rw [window_split 12285 1024 2048 12286 (by decide) (by decide), block_96_1]
  rw [window_split 12285 2048 3072 12286 (by decide) (by decide), block_96_2]
  rw [window_split 12285 3072 4096 12286 (by decide) (by decide), block_96_3]
  rw [window_split 12285 4096 5120 12286 (by decide) (by decide), block_96_4]
  rw [window_split 12285 5120 6144 12286 (by decide) (by decide), block_96_5]
  rw [window_split 12285 6144 7168 12286 (by decide) (by decide), block_96_6]
  rw [window_split 12285 7168 8192 12286 (by decide) (by decide), block_96_7]
  rw [window_split 12285 8192 9216 12286 (by decide) (by decide), block_96_8]
  rw [window_split 12285 9216 10240 12286 (by decide) (by decide), block_96_9]
  rw [window_split 12285 10240 11264 12286 (by decide) (by decide), block_96_10]
  rw [block_96_11]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_97_0 : window 11550 0 1024 = 18 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_97_1 : window 11550 1024 2048 = 10 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_97_2 : window 11550 2048 3072 = 12 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_97_3 : window 11550 3072 4096 = 10 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_97_4 : window 11550 4096 5120 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_97_5 : window 11550 5120 6144 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_97_6 : window 11550 6144 7168 = 12 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_97_7 : window 11550 7168 8192 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_97_8 : window 11550 8192 9216 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_97_9 : window 11550 9216 10240 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_97_10 : window 11550 10240 11264 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_97_11 : window 11550 11264 11551 = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_97 : c 11550 = 97 := by
  rw [count_eq 11550 (by decide)]
  rw [window_split 11550 0 1024 11551 (by decide) (by decide), block_97_0]
  rw [window_split 11550 1024 2048 11551 (by decide) (by decide), block_97_1]
  rw [window_split 11550 2048 3072 11551 (by decide) (by decide), block_97_2]
  rw [window_split 11550 3072 4096 11551 (by decide) (by decide), block_97_3]
  rw [window_split 11550 4096 5120 11551 (by decide) (by decide), block_97_4]
  rw [window_split 11550 5120 6144 11551 (by decide) (by decide), block_97_5]
  rw [window_split 11550 6144 7168 11551 (by decide) (by decide), block_97_6]
  rw [window_split 11550 7168 8192 11551 (by decide) (by decide), block_97_7]
  rw [window_split 11550 8192 9216 11551 (by decide) (by decide), block_97_8]
  rw [window_split 11550 9216 10240 11551 (by decide) (by decide), block_97_9]
  rw [window_split 11550 10240 11264 11551 (by decide) (by decide), block_97_10]
  rw [block_97_11]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_98_0 : window 11235 0 1024 = 16 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_98_1 : window 11235 1024 2048 = 16 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_98_2 : window 11235 2048 3072 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_98_3 : window 11235 3072 4096 = 10 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_98_4 : window 11235 4096 5120 = 16 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_98_5 : window 11235 5120 6144 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_98_6 : window 11235 6144 7168 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_98_7 : window 11235 7168 8192 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_98_8 : window 11235 8192 9216 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_98_9 : window 11235 9216 10240 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_98_10 : window 11235 10240 11236 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_98 : c 11235 = 98 := by
  rw [count_eq 11235 (by decide)]
  rw [window_split 11235 0 1024 11236 (by decide) (by decide), block_98_0]
  rw [window_split 11235 1024 2048 11236 (by decide) (by decide), block_98_1]
  rw [window_split 11235 2048 3072 11236 (by decide) (by decide), block_98_2]
  rw [window_split 11235 3072 4096 11236 (by decide) (by decide), block_98_3]
  rw [window_split 11235 4096 5120 11236 (by decide) (by decide), block_98_4]
  rw [window_split 11235 5120 6144 11236 (by decide) (by decide), block_98_5]
  rw [window_split 11235 6144 7168 11236 (by decide) (by decide), block_98_6]
  rw [window_split 11235 7168 8192 11236 (by decide) (by decide), block_98_7]
  rw [window_split 11235 8192 9216 11236 (by decide) (by decide), block_98_8]
  rw [window_split 11235 9216 10240 11236 (by decide) (by decide), block_98_9]
  rw [block_98_10]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_99_0 : window 26730 0 1024 = 10 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_99_1 : window 26730 1024 2048 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_99_2 : window 26730 2048 3072 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_99_3 : window 26730 3072 4096 = 14 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_99_4 : window 26730 4096 5120 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_99_5 : window 26730 5120 6144 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_99_6 : window 26730 6144 7168 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_99_7 : window 26730 7168 8192 = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_99_8 : window 26730 8192 9216 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_99_9 : window 26730 9216 10240 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_99_10 : window 26730 10240 11264 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_99_11 : window 26730 11264 12288 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_99_12 : window 26730 12288 13312 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_99_13 : window 26730 13312 14336 = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_99_14 : window 26730 14336 15360 = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_99_15 : window 26730 15360 16384 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_99_16 : window 26730 16384 17408 = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_99_17 : window 26730 17408 18432 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_99_18 : window 26730 18432 19456 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_99_19 : window 26730 19456 20480 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_99_20 : window 26730 20480 21504 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_99_21 : window 26730 21504 22528 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_99_22 : window 26730 22528 23552 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_99_23 : window 26730 23552 24576 = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_99_24 : window 26730 24576 25600 = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_99_25 : window 26730 25600 26624 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_99_26 : window 26730 26624 26731 = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_99 : c 26730 = 99 := by
  rw [count_eq 26730 (by decide)]
  rw [window_split 26730 0 1024 26731 (by decide) (by decide), block_99_0]
  rw [window_split 26730 1024 2048 26731 (by decide) (by decide), block_99_1]
  rw [window_split 26730 2048 3072 26731 (by decide) (by decide), block_99_2]
  rw [window_split 26730 3072 4096 26731 (by decide) (by decide), block_99_3]
  rw [window_split 26730 4096 5120 26731 (by decide) (by decide), block_99_4]
  rw [window_split 26730 5120 6144 26731 (by decide) (by decide), block_99_5]
  rw [window_split 26730 6144 7168 26731 (by decide) (by decide), block_99_6]
  rw [window_split 26730 7168 8192 26731 (by decide) (by decide), block_99_7]
  rw [window_split 26730 8192 9216 26731 (by decide) (by decide), block_99_8]
  rw [window_split 26730 9216 10240 26731 (by decide) (by decide), block_99_9]
  rw [window_split 26730 10240 11264 26731 (by decide) (by decide), block_99_10]
  rw [window_split 26730 11264 12288 26731 (by decide) (by decide), block_99_11]
  rw [window_split 26730 12288 13312 26731 (by decide) (by decide), block_99_12]
  rw [window_split 26730 13312 14336 26731 (by decide) (by decide), block_99_13]
  rw [window_split 26730 14336 15360 26731 (by decide) (by decide), block_99_14]
  rw [window_split 26730 15360 16384 26731 (by decide) (by decide), block_99_15]
  rw [window_split 26730 16384 17408 26731 (by decide) (by decide), block_99_16]
  rw [window_split 26730 17408 18432 26731 (by decide) (by decide), block_99_17]
  rw [window_split 26730 18432 19456 26731 (by decide) (by decide), block_99_18]
  rw [window_split 26730 19456 20480 26731 (by decide) (by decide), block_99_19]
  rw [window_split 26730 20480 21504 26731 (by decide) (by decide), block_99_20]
  rw [window_split 26730 21504 22528 26731 (by decide) (by decide), block_99_21]
  rw [window_split 26730 22528 23552 26731 (by decide) (by decide), block_99_22]
  rw [window_split 26730 23552 24576 26731 (by decide) (by decide), block_99_23]
  rw [window_split 26730 24576 25600 26731 (by decide) (by decide), block_99_24]
  rw [window_split 26730 25600 26624 26731 (by decide) (by decide), block_99_25]
  rw [block_99_26]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_100_0 : window 14190 0 1024 = 16 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_100_1 : window 14190 1024 2048 = 10 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_100_2 : window 14190 2048 3072 = 10 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_100_3 : window 14190 3072 4096 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_100_4 : window 14190 4096 5120 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_100_5 : window 14190 5120 6144 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_100_6 : window 14190 6144 7168 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_100_7 : window 14190 7168 8192 = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_100_8 : window 14190 8192 9216 = 12 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_100_9 : window 14190 9216 10240 = 10 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_100_10 : window 14190 10240 11264 = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_100_11 : window 14190 11264 12288 = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_100_12 : window 14190 12288 13312 = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_100_13 : window 14190 13312 14191 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem verify_100 : c 14190 = 100 := by
  rw [count_eq 14190 (by decide)]
  rw [window_split 14190 0 1024 14191 (by decide) (by decide), block_100_0]
  rw [window_split 14190 1024 2048 14191 (by decide) (by decide), block_100_1]
  rw [window_split 14190 2048 3072 14191 (by decide) (by decide), block_100_2]
  rw [window_split 14190 3072 4096 14191 (by decide) (by decide), block_100_3]
  rw [window_split 14190 4096 5120 14191 (by decide) (by decide), block_100_4]
  rw [window_split 14190 5120 6144 14191 (by decide) (by decide), block_100_5]
  rw [window_split 14190 6144 7168 14191 (by decide) (by decide), block_100_6]
  rw [window_split 14190 7168 8192 14191 (by decide) (by decide), block_100_7]
  rw [window_split 14190 8192 9216 14191 (by decide) (by decide), block_100_8]
  rw [window_split 14190 9216 10240 14191 (by decide) (by decide), block_100_9]
  rw [window_split 14190 10240 11264 14191 (by decide) (by decide), block_100_10]
  rw [window_split 14190 11264 12288 14191 (by decide) (by decide), block_100_11]
  rw [window_split 14190 12288 13312 14191 (by decide) (by decide), block_100_12]
  rw [block_100_13]

end A376287Certificate

open A376287Certificate in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem OMA.solution : OMA.R_oeis_a376287_R1.H1 := by
  intro n hn
  interval_cases n
  · exact ⟨1, by decide, verify_0⟩
  · exact ⟨3, by decide, verify_1⟩
  · exact ⟨5, by decide, verify_2⟩
  · exact ⟨11, by decide, verify_3⟩
  · exact ⟨24, by decide, verify_4⟩
  · exact ⟨60, by decide, verify_5⟩
  · exact ⟨57, by decide, verify_6⟩
  · exact ⟨149, by decide, verify_7⟩
  · exact ⟨120, by decide, verify_8⟩
  · exact ⟨270, by decide, verify_9⟩
  · exact ⟨144, by decide, verify_10⟩
  · exact ⟨810, by decide, verify_11⟩
  · exact ⟨105, by decide, verify_12⟩
  · exact ⟨150, by decide, verify_13⟩
  · exact ⟨351, by decide, verify_14⟩
  · exact ⟨420, by decide, verify_15⟩
  · exact ⟨330, by decide, verify_16⟩
  · exact ⟨1156, by decide, verify_17⟩
  · exact ⟨645, by decide, verify_18⟩
  · exact ⟨2142, by decide, verify_19⟩
  · exact ⟨666, by decide, verify_20⟩
  · exact ⟨1290, by decide, verify_21⟩
  · exact ⟨1035, by decide, verify_22⟩
  · exact ⟨1050, by decide, verify_23⟩
  · exact ⟨945, by decide, verify_24⟩
  · exact ⟨2550, by decide, verify_25⟩
  · exact ⟨1170, by decide, verify_26⟩
  · exact ⟨2790, by decide, verify_27⟩
  · exact ⟨1860, by decide, verify_28⟩
  · exact ⟨3330, by decide, verify_29⟩
  · exact ⟨1806, by decide, verify_30⟩
  · exact ⟨3120, by decide, verify_31⟩
  · exact ⟨1155, by decide, verify_32⟩
  · exact ⟨5144, by decide, verify_33⟩
  · exact ⟨1770, by decide, verify_34⟩
  · exact ⟨2340, by decide, verify_35⟩
  · exact ⟨2394, by decide, verify_36⟩
  · exact ⟨2730, by decide, verify_37⟩
  · exact ⟨2205, by decide, verify_38⟩
  · exact ⟨2970, by decide, verify_39⟩
  · exact ⟨3060, by decide, verify_40⟩
  · exact ⟨5100, by decide, verify_41⟩
  · exact ⟨2100, by decide, verify_42⟩
  · exact ⟨2310, by decide, verify_43⟩
  · exact ⟨1785, by decide, verify_44⟩
  · exact ⟨5280, by decide, verify_45⟩
  · exact ⟨2850, by decide, verify_46⟩
  · exact ⟨8294, by decide, verify_47⟩
  · exact ⟨2625, by decide, verify_48⟩
  · exact ⟨11234, by decide, verify_49⟩
  · exact ⟨3990, by decide, verify_50⟩
  · exact ⟨3360, by decide, verify_51⟩
  · exact ⟨2925, by decide, verify_52⟩
  · exact ⟨14279, by decide, verify_53⟩
  · exact ⟨3255, by decide, verify_54⟩
  · exact ⟨8970, by decide, verify_55⟩
  · exact ⟨4200, by decide, verify_56⟩
  · exact ⟨11940, by decide, verify_57⟩
  · exact ⟨5445, by decide, verify_58⟩
  · exact ⟨11339, by decide, verify_59⟩
  · exact ⟨4095, by decide, verify_60⟩
  · exact ⟨16904, by decide, verify_61⟩
  · exact ⟨3465, by decide, verify_62⟩
  · exact ⟨5880, by decide, verify_63⟩
  · exact ⟨5475, by decide, verify_64⟩
  · exact ⟨13680, by decide, verify_65⟩
  · exact ⟨5145, by decide, verify_66⟩
  · exact ⟨10890, by decide, verify_67⟩
  · exact ⟨5985, by decide, verify_68⟩
  · exact ⟨8820, by decide, verify_69⟩
  · exact ⟨5460, by decide, verify_70⟩
  · exact ⟨17490, by decide, verify_71⟩
  · exact ⟨7140, by decide, verify_72⟩
  · exact ⟨19140, by decide, verify_73⟩
  · exact ⟨5775, by decide, verify_74⟩
  · exact ⟨17190, by decide, verify_75⟩
  · exact ⟨8190, by decide, verify_76⟩
  · exact ⟨11700, by decide, verify_77⟩
  · exact ⟨8625, by decide, verify_78⟩
  · exact ⟨19634, by decide, verify_79⟩
  · exact ⟨8610, by decide, verify_80⟩
  · exact ⟨16830, by decide, verify_81⟩
  · exact ⟨9030, by decide, verify_82⟩
  · exact ⟨29760, by decide, verify_83⟩
  · exact ⟨8085, by decide, verify_84⟩
  · exact ⟨21944, by decide, verify_85⟩
  · exact ⟨11571, by decide, verify_86⟩
  · exact ⟨9240, by decide, verify_87⟩
  · exact ⟨6930, by decide, verify_88⟩
  · exact ⟨35699, by decide, verify_89⟩
  · exact ⟨10065, by decide, verify_90⟩
  · exact ⟨10710, by decide, verify_91⟩
  · exact ⟨8925, by decide, verify_92⟩
  · exact ⟨19890, by decide, verify_93⟩
  · exact ⟨8295, by decide, verify_94⟩
  · exact ⟨27929, by decide, verify_95⟩
  · exact ⟨12285, by decide, verify_96⟩
  · exact ⟨11550, by decide, verify_97⟩
  · exact ⟨11235, by decide, verify_98⟩
  · exact ⟨26730, by decide, verify_99⟩
  · exact ⟨14190, by decide, verify_100⟩
