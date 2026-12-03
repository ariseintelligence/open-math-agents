import OMAReductions.R_oeis_a278341_R1

-- Credit: @ariseintelligence
-- Exact finite classification using arithmetic certificates for nonexistence
-- and one checked decomposition for every other positive input in the range.

namespace A278341Finite

open OMA.S_oeis_a278341

def band (p : ℕ) : ℕ :=
  if p < 2 then 0 else if p < 5 then 1 else if p < 14 then 2 else
  if p < 41 then 3 else if p < 122 then 4 else if p < 365 then 5 else
  if p < 1094 then 6 else if p < 3281 then 7 else if p < 9842 then 8 else 9

theorem band_eq {p : ℕ} (hp : p ≤ 27964) : band p = t p := by
  unfold band t
  symm
  split_ifs
  · exact Nat.log_eq_zero_iff.mpr (Or.inl (by omega))
  all_goals apply Nat.log_eq_of_pow_le_of_lt_pow <;> norm_num <;> omega

def divisibleFrom (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, k =>
    if n < k * k then false
    else if n % k = 0 then true
    else divisibleFrom n fuel (k + 1)

theorem divisibleFrom_sound {n fuel k : ℕ} (hk : 2 ≤ k)
    (h : divisibleFrom n fuel k = true) : ¬ n.Prime := by
  induction fuel generalizing k with
  | zero => simp [divisibleFrom] at h
  | succ fuel ih =>
    unfold divisibleFrom at h
    split at h
    · contradiction
    rename_i hlo
    split at h
    · rename_i hd
      intro hprime
      have hmul := Nat.mul_le_mul_left k hk
      exact (Nat.prime_def_lt'.1 hprime).2 k hk (by omega) (Nat.dvd_of_mod_eq_zero hd)
    · exact ih (by omega) h

def composite (n : ℕ) : Bool := decide (n < 2) || divisibleFrom n 200 2

theorem composite_sound {n : ℕ} (h : composite n = true) : ¬ n.Prime := by
  simp only [composite, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · exact fun hp => (not_lt_of_ge hp.two_le) h
  · exact divisibleFrom_sound (by decide) h

def prevents (n c q : ℕ) : Bool :=
  let p := n - c * q
  let i := band q
  let j := band p
  (decide (i + 1 < j) || decide (j + 1 < i)) ||
    ((composite q || composite (2 * 3 ^ i - q)) ||
      (composite p || composite (2 * 3 ^ j - p)))

theorem prevents_sound {n c q : ℕ} (hn : n ≤ 27964) (hq : q ≤ 27964)
    (h : prevents n c q = true) :
    ¬ (InS q ∧ InS (n - c * q) ∧ Close q (n - c * q)) := by
  have hp : n - c * q ≤ 27964 := by omega
  simp only [prevents, band_eq hq, band_eq hp, Bool.or_eq_true, decide_eq_true_eq] at h
  rintro ⟨⟨hqPrime, hqMirror⟩, ⟨hpPrime, hpMirror⟩, hlo, hhi⟩
  rcases h with (h | h) | ((h | h) | (h | h))
  · exact (not_lt_of_ge hhi) h
  · exact (not_lt_of_ge hlo) h
  · exact composite_sound h hqPrime
  · exact composite_sound h hqMirror
  · exact composite_sound h hpPrime
  · exact composite_sound h hpMirror

def check (n c : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | start, k + 1 => prevents n c start && check n c (start + 1) k

theorem check_sound (n c start len q : ℕ) (hn : n ≤ 27964) (hq : q ≤ 27964) (hay : check n c start len = true)
    (hlo : start ≤ q) (hhi : q < start + len) :
    ¬ (InS q ∧ InS (n - c * q) ∧ Close q (n - c * q)) := by
  induction len generalizing start with
  | zero => omega
  | succ len ih =>
    simp only [check, Bool.and_eq_true] at hay
    by_cases h : q = start
    · subst q
      exact prevents_sound hn hq hay.1
    · exact ih (start + 1) hay.2 (by omega) (by omega)

theorem vanishes {n : ℕ} (hn : n ≤ 27964) (ok : check n (if n % 2 = 0 then 1 else 2) 0 (n / 2 + 1) = true) :
    a n = 0 := by
  by_cases he : n % 2 = 0
  · simp only [a, if_pos he, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rw [if_pos he] at ok
    intro q _ hq
    rcases hq with ⟨hq, hs, ht, hl⟩
    exact check_sound n 1 0 (n / 2 + 1) q hn (by omega) ok (by omega) (by omega)
      (by simpa using And.intro hs (And.intro ht hl))
  · simp only [a, if_neg he, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rw [if_neg he] at ok
    intro q _ hq
    rcases hq with ⟨hq, hs, ht, hl⟩
    exact check_sound n 2 0 (n / 2 + 1) q hn (by omega) ok (by omega) (by omega) ⟨hs, ht, hl⟩

theorem check_append (n c start len₁ len₂ : ℕ)
    (left : check n c start len₁ = true)
    (right : check n c (start + len₁) len₂ = true) :
    check n c start (len₁ + len₂) = true := by
  induction len₁ generalizing start with
  | zero => simpa using right
  | succ len ih =>
    simp only [check, Bool.and_eq_true] at left
    rw [Nat.succ_add, check, Bool.and_eq_true]
    exact ⟨left.1, ih (start + 1) left.2 (by
      rw [show start + 1 + len = start + (len + 1) by omega]
      exact right)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem last_chunk : check 27964 1 13000 512 = true := by
  decide +kernel


end A278341Finite

namespace A278341Finite

open OMA.S_oeis_a278341


set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero1 : a 1 = 0 := vanishes (by decide) (by
  change check 1 2 0 1 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero2 : a 2 = 0 := vanishes (by decide) (by
  change check 2 1 0 2 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero3 : a 3 = 0 := vanishes (by decide) (by
  change check 3 2 0 2 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero4 : a 4 = 0 := vanishes (by decide) (by
  change check 4 1 0 3 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero5 : a 5 = 0 := vanishes (by decide) (by
  change check 5 2 0 3 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero7 : a 7 = 0 := vanishes (by decide) (by
  change check 7 2 0 4 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero32 : a 32 = 0 := vanishes (by decide) (by
  change check 32 1 0 17 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero52 : a 52 = 0 := vanishes (by decide) (by
  change check 52 1 0 27 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero55 : a 55 = 0 := vanishes (by decide) (by
  change check 55 2 0 28 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero56 : a 56 = 0 := vanishes (by decide) (by
  change check 56 1 0 29 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero58 : a 58 = 0 := vanishes (by decide) (by
  change check 58 1 0 30 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero61 : a 61 = 0 := vanishes (by decide) (by
  change check 61 2 0 31 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero64 : a 64 = 0 := vanishes (by decide) (by
  change check 64 1 0 33 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero66 : a 66 = 0 := vanishes (by decide) (by
  change check 66 1 0 34 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero72 : a 72 = 0 := vanishes (by decide) (by
  change check 72 1 0 37 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero80 : a 80 = 0 := vanishes (by decide) (by
  change check 80 1 0 41 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero86 : a 86 = 0 := vanishes (by decide) (by
  change check 86 1 0 44 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero88 : a 88 = 0 := vanishes (by decide) (by
  change check 88 1 0 45 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero89 : a 89 = 0 := vanishes (by decide) (by
  change check 89 2 0 45 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero94 : a 94 = 0 := vanishes (by decide) (by
  change check 94 1 0 48 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero101 : a 101 = 0 := vanishes (by decide) (by
  change check 101 2 0 51 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero103 : a 103 = 0 := vanishes (by decide) (by
  change check 103 2 0 52 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero108 : a 108 = 0 := vanishes (by decide) (by
  change check 108 1 0 55 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero109 : a 109 = 0 := vanishes (by decide) (by
  change check 109 2 0 55 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero128 : a 128 = 0 := vanishes (by decide) (by
  change check 128 1 0 65 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero130 : a 130 = 0 := vanishes (by decide) (by
  change check 130 1 0 66 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero131 : a 131 = 0 := vanishes (by decide) (by
  change check 131 2 0 66 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero161 : a 161 = 0 := vanishes (by decide) (by
  change check 161 2 0 81 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero173 : a 173 = 0 := vanishes (by decide) (by
  change check 173 2 0 87 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero187 : a 187 = 0 := vanishes (by decide) (by
  change check 187 2 0 94 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero193 : a 193 = 0 := vanishes (by decide) (by
  change check 193 2 0 97 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero194 : a 194 = 0 := vanishes (by decide) (by
  change check 194 1 0 98 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero213 : a 213 = 0 := vanishes (by decide) (by
  change check 213 2 0 107 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero214 : a 214 = 0 := vanishes (by decide) (by
  change check 214 1 0 108 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero224 : a 224 = 0 := vanishes (by decide) (by
  change check 224 1 0 113 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero244 : a 244 = 0 := vanishes (by decide) (by
  change check 244 1 0 123 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero253 : a 253 = 0 := vanishes (by decide) (by
  change check 253 2 0 127 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero260 : a 260 = 0 := vanishes (by decide) (by
  change check 260 1 0 131 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero270 : a 270 = 0 := vanishes (by decide) (by
  change check 270 1 0 136 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero292 : a 292 = 0 := vanishes (by decide) (by
  change check 292 1 0 147 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero304 : a 304 = 0 := vanishes (by decide) (by
  change check 304 1 0 153 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero314 : a 314 = 0 := vanishes (by decide) (by
  change check 314 1 0 158 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero323 : a 323 = 0 := vanishes (by decide) (by
  change check 323 2 0 162 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero334 : a 334 = 0 := vanishes (by decide) (by
  change check 334 1 0 168 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero344 : a 344 = 0 := vanishes (by decide) (by
  change check 344 1 0 173 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero348 : a 348 = 0 := vanishes (by decide) (by
  change check 348 1 0 175 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero349 : a 349 = 0 := vanishes (by decide) (by
  change check 349 2 0 175 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero365 : a 365 = 0 := vanishes (by decide) (by
  change check 365 2 0 183 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero370 : a 370 = 0 := vanishes (by decide) (by
  change check 370 1 0 186 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero373 : a 373 = 0 := vanishes (by decide) (by
  change check 373 2 0 187 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero388 : a 388 = 0 := vanishes (by decide) (by
  change check 388 1 0 195 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero404 : a 404 = 0 := vanishes (by decide) (by
  change check 404 1 0 203 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero424 : a 424 = 0 := vanishes (by decide) (by
  change check 424 1 0 213 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero454 : a 454 = 0 := vanishes (by decide) (by
  change check 454 1 0 228 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero470 : a 470 = 0 := vanishes (by decide) (by
  change check 470 1 0 236 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero478 : a 478 = 0 := vanishes (by decide) (by
  change check 478 1 0 240 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero482 : a 482 = 0 := vanishes (by decide) (by
  change check 482 1 0 242 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero490 : a 490 = 0 := vanishes (by decide) (by
  change check 490 1 0 246 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero502 : a 502 = 0 := vanishes (by decide) (by
  change check 502 1 0 252 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero512 : a 512 = 0 := vanishes (by decide) (by
  change check 512 1 0 257 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero518 : a 518 = 0 := vanishes (by decide) (by
  change check 518 1 0 260 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero533 : a 533 = 0 := vanishes (by decide) (by
  change check 533 2 0 267 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero544 : a 544 = 0 := vanishes (by decide) (by
  change check 544 1 0 273 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero545 : a 545 = 0 := vanishes (by decide) (by
  change check 545 2 0 273 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero554 : a 554 = 0 := vanishes (by decide) (by
  change check 554 1 0 278 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero557 : a 557 = 0 := vanishes (by decide) (by
  change check 557 2 0 279 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero563 : a 563 = 0 := vanishes (by decide) (by
  change check 563 2 0 282 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero574 : a 574 = 0 := vanishes (by decide) (by
  change check 574 1 0 288 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero580 : a 580 = 0 := vanishes (by decide) (by
  change check 580 1 0 291 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero584 : a 584 = 0 := vanishes (by decide) (by
  change check 584 1 0 293 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero589 : a 589 = 0 := vanishes (by decide) (by
  change check 589 2 0 295 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero608 : a 608 = 0 := vanishes (by decide) (by
  change check 608 1 0 305 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero655 : a 655 = 0 := vanishes (by decide) (by
  change check 655 2 0 328 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero661 : a 661 = 0 := vanishes (by decide) (by
  change check 661 2 0 331 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero677 : a 677 = 0 := vanishes (by decide) (by
  change check 677 2 0 339 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero688 : a 688 = 0 := vanishes (by decide) (by
  change check 688 1 0 345 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero691 : a 691 = 0 := vanishes (by decide) (by
  change check 691 2 0 346 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero692 : a 692 = 0 := vanishes (by decide) (by
  change check 692 1 0 347 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero701 : a 701 = 0 := vanishes (by decide) (by
  change check 701 2 0 351 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero711 : a 711 = 0 := vanishes (by decide) (by
  change check 711 2 0 356 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero731 : a 731 = 0 := vanishes (by decide) (by
  change check 731 2 0 366 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero782 : a 782 = 0 := vanishes (by decide) (by
  change check 782 1 0 392 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero790 : a 790 = 0 := vanishes (by decide) (by
  change check 790 1 0 396 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero802 : a 802 = 0 := vanishes (by decide) (by
  change check 802 1 0 402 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero829 : a 829 = 0 := vanishes (by decide) (by
  change check 829 2 0 415 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero832 : a 832 = 0 := vanishes (by decide) (by
  change check 832 1 0 417 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero841 : a 841 = 0 := vanishes (by decide) (by
  change check 841 2 0 421 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero844 : a 844 = 0 := vanishes (by decide) (by
  change check 844 1 0 423 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero852 : a 852 = 0 := vanishes (by decide) (by
  change check 852 1 0 427 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero859 : a 859 = 0 := vanishes (by decide) (by
  change check 859 2 0 430 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero872 : a 872 = 0 := vanishes (by decide) (by
  change check 872 1 0 437 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero902 : a 902 = 0 := vanishes (by decide) (by
  change check 902 1 0 452 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero969 : a 969 = 0 := vanishes (by decide) (by
  change check 969 2 0 485 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero972 : a 972 = 0 := vanishes (by decide) (by
  change check 972 1 0 487 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero992 : a 992 = 0 := vanishes (by decide) (by
  change check 992 1 0 497 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero1009 : a 1009 = 0 := vanishes (by decide) (by
  change check 1009 2 0 505 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero1022 : a 1022 = 0 := vanishes (by decide) (by
  change check 1022 1 0 512 = true
  exact (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero1039 : a 1039 = 0 := vanishes (by decide) (by
  change check 1039 2 0 520 = true
  exact (check_append 1039 2 0 512 8
    (by decide +kernel)
    (by decide +kernel)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero1069 : a 1069 = 0 := vanishes (by decide) (by
  change check 1069 2 0 535 = true
  exact (check_append 1069 2 0 512 23
    (by decide +kernel)
    (by decide +kernel)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero1072 : a 1072 = 0 := vanishes (by decide) (by
  change check 1072 1 0 537 = true
  exact (check_append 1072 1 0 512 25
    (by decide +kernel)
    (by decide +kernel)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero1079 : a 1079 = 0 := vanishes (by decide) (by
  change check 1079 2 0 540 = true
  exact (check_append 1079 2 0 512 28
    (by decide +kernel)
    (by decide +kernel)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero1099 : a 1099 = 0 := vanishes (by decide) (by
  change check 1099 2 0 550 = true
  exact (check_append 1099 2 0 512 38
    (by decide +kernel)
    (by decide +kernel)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero1112 : a 1112 = 0 := vanishes (by decide) (by
  change check 1112 1 0 557 = true
  exact (check_append 1112 1 0 512 45
    (by decide +kernel)
    (by decide +kernel)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero1126 : a 1126 = 0 := vanishes (by decide) (by
  change check 1126 1 0 564 = true
  exact (check_append 1126 1 0 512 52
    (by decide +kernel)
    (by decide +kernel)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero1129 : a 1129 = 0 := vanishes (by decide) (by
  change check 1129 2 0 565 = true
  exact (check_append 1129 2 0 512 53
    (by decide +kernel)
    (by decide +kernel)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero1139 : a 1139 = 0 := vanishes (by decide) (by
  change check 1139 2 0 570 = true
  exact (check_append 1139 2 0 512 58
    (by decide +kernel)
    (by decide +kernel)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero1149 : a 1149 = 0 := vanishes (by decide) (by
  change check 1149 2 0 575 = true
  exact (check_append 1149 2 0 512 63
    (by decide +kernel)
    (by decide +kernel)))

def batch00 : Finset ℕ := {1, 2, 3, 4, 5, 7, 32, 52, 55, 56, 58, 61, 64, 66, 72, 80, 86, 88, 89, 94, 101, 103, 108, 109, 128, 130, 131, 161, 173, 187, 193, 194, 213, 214, 224, 244, 253, 260, 270, 292, 304, 314, 323, 334, 344, 348, 349, 365, 370, 373, 388, 404, 424, 454, 470, 478, 482, 490, 502, 512, 518, 533, 544, 545, 554, 557, 563, 574, 580, 584, 589, 608, 655, 661, 677, 688, 691, 692, 701, 711, 731, 782, 790, 802, 829, 832, 841, 844, 852, 859, 872, 902, 969, 972, 992, 1009, 1022, 1039, 1069, 1072, 1079, 1099, 1112, 1126, 1129, 1139, 1149}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem batch00_sound (n : ℕ) (h : n ∈ batch00) : 1 ≤ n ∧ a n = 0 := by
  simp only [batch00, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, zero1⟩
  · exact ⟨by decide, zero2⟩
  · exact ⟨by decide, zero3⟩
  · exact ⟨by decide, zero4⟩
  · exact ⟨by decide, zero5⟩
  · exact ⟨by decide, zero7⟩
  · exact ⟨by decide, zero32⟩
  · exact ⟨by decide, zero52⟩
  · exact ⟨by decide, zero55⟩
  · exact ⟨by decide, zero56⟩
  · exact ⟨by decide, zero58⟩
  · exact ⟨by decide, zero61⟩
  · exact ⟨by decide, zero64⟩
  · exact ⟨by decide, zero66⟩
  · exact ⟨by decide, zero72⟩
  · exact ⟨by decide, zero80⟩
  · exact ⟨by decide, zero86⟩
  · exact ⟨by decide, zero88⟩
  · exact ⟨by decide, zero89⟩
  · exact ⟨by decide, zero94⟩
  · exact ⟨by decide, zero101⟩
  · exact ⟨by decide, zero103⟩
  · exact ⟨by decide, zero108⟩
  · exact ⟨by decide, zero109⟩
  · exact ⟨by decide, zero128⟩
  · exact ⟨by decide, zero130⟩
  · exact ⟨by decide, zero131⟩
  · exact ⟨by decide, zero161⟩
  · exact ⟨by decide, zero173⟩
  · exact ⟨by decide, zero187⟩
  · exact ⟨by decide, zero193⟩
  · exact ⟨by decide, zero194⟩
  · exact ⟨by decide, zero213⟩
  · exact ⟨by decide, zero214⟩
  · exact ⟨by decide, zero224⟩
  · exact ⟨by decide, zero244⟩
  · exact ⟨by decide, zero253⟩
  · exact ⟨by decide, zero260⟩
  · exact ⟨by decide, zero270⟩
  · exact ⟨by decide, zero292⟩
  · exact ⟨by decide, zero304⟩
  · exact ⟨by decide, zero314⟩
  · exact ⟨by decide, zero323⟩
  · exact ⟨by decide, zero334⟩
  · exact ⟨by decide, zero344⟩
  · exact ⟨by decide, zero348⟩
  · exact ⟨by decide, zero349⟩
  · exact ⟨by decide, zero365⟩
  · exact ⟨by decide, zero370⟩
  · exact ⟨by decide, zero373⟩
  · exact ⟨by decide, zero388⟩
  · exact ⟨by decide, zero404⟩
  · exact ⟨by decide, zero424⟩
  · exact ⟨by decide, zero454⟩
  · exact ⟨by decide, zero470⟩
  · exact ⟨by decide, zero478⟩
  · exact ⟨by decide, zero482⟩
  · exact ⟨by decide, zero490⟩
  · exact ⟨by decide, zero502⟩
  · exact ⟨by decide, zero512⟩
  · exact ⟨by decide, zero518⟩
  · exact ⟨by decide, zero533⟩
  · exact ⟨by decide, zero544⟩
  · exact ⟨by decide, zero545⟩
  · exact ⟨by decide, zero554⟩
  · exact ⟨by decide, zero557⟩
  · exact ⟨by decide, zero563⟩
  · exact ⟨by decide, zero574⟩
  · exact ⟨by decide, zero580⟩
  · exact ⟨by decide, zero584⟩
  · exact ⟨by decide, zero589⟩
  · exact ⟨by decide, zero608⟩
  · exact ⟨by decide, zero655⟩
  · exact ⟨by decide, zero661⟩
  · exact ⟨by decide, zero677⟩
  · exact ⟨by decide, zero688⟩
  · exact ⟨by decide, zero691⟩
  · exact ⟨by decide, zero692⟩
  · exact ⟨by decide, zero701⟩
  · exact ⟨by decide, zero711⟩
  · exact ⟨by decide, zero731⟩
  · exact ⟨by decide, zero782⟩
  · exact ⟨by decide, zero790⟩
  · exact ⟨by decide, zero802⟩
  · exact ⟨by decide, zero829⟩
  · exact ⟨by decide, zero832⟩
  · exact ⟨by decide, zero841⟩
  · exact ⟨by decide, zero844⟩
  · exact ⟨by decide, zero852⟩
  · exact ⟨by decide, zero859⟩
  · exact ⟨by decide, zero872⟩
  · exact ⟨by decide, zero902⟩
  · exact ⟨by decide, zero969⟩
  · exact ⟨by decide, zero972⟩
  · exact ⟨by decide, zero992⟩
  · exact ⟨by decide, zero1009⟩
  · exact ⟨by decide, zero1022⟩
  · exact ⟨by decide, zero1039⟩
  · exact ⟨by decide, zero1069⟩
  · exact ⟨by decide, zero1072⟩
  · exact ⟨by decide, zero1079⟩
  · exact ⟨by decide, zero1099⟩
  · exact ⟨by decide, zero1112⟩
  · exact ⟨by decide, zero1126⟩
  · exact ⟨by decide, zero1129⟩
  · exact ⟨by decide, zero1139⟩
  · exact ⟨by decide, zero1149⟩


end A278341Finite

namespace A278341Finite

open OMA.S_oeis_a278341


set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero1193 : a 1193 = 0 := vanishes (by decide) (by
  change check 1193 2 0 597 = true
  exact (check_append 1193 2 0 512 85
    (by decide +kernel)
    (by decide +kernel)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero1199 : a 1199 = 0 := vanishes (by decide) (by
  change check 1199 2 0 600 = true
  exact (check_append 1199 2 0 512 88
    (by decide +kernel)
    (by decide +kernel)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero1223 : a 1223 = 0 := vanishes (by decide) (by
  change check 1223 2 0 612 = true
  exact (check_append 1223 2 0 512 100
    (by decide +kernel)
    (by decide +kernel)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero1252 : a 1252 = 0 := vanishes (by decide) (by
  change check 1252 1 0 627 = true
  exact (check_append 1252 1 0 512 115
    (by decide +kernel)
    (by decide +kernel)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero1392 : a 1392 = 0 := vanishes (by decide) (by
  change check 1392 1 0 697 = true
  exact (check_append 1392 1 0 512 185
    (by decide +kernel)
    (by decide +kernel)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero1403 : a 1403 = 0 := vanishes (by decide) (by
  change check 1403 2 0 702 = true
  exact (check_append 1403 2 0 512 190
    (by decide +kernel)
    (by decide +kernel)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero1414 : a 1414 = 0 := vanishes (by decide) (by
  change check 1414 1 0 708 = true
  exact (check_append 1414 1 0 512 196
    (by decide +kernel)
    (by decide +kernel)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero1422 : a 1422 = 0 := vanishes (by decide) (by
  change check 1422 1 0 712 = true
  exact (check_append 1422 1 0 512 200
    (by decide +kernel)
    (by decide +kernel)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero1494 : a 1494 = 0 := vanishes (by decide) (by
  change check 1494 1 0 748 = true
  exact (check_append 1494 1 0 512 236
    (by decide +kernel)
    (by decide +kernel)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero1502 : a 1502 = 0 := vanishes (by decide) (by
  change check 1502 1 0 752 = true
  exact (check_append 1502 1 0 512 240
    (by decide +kernel)
    (by decide +kernel)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero1524 : a 1524 = 0 := vanishes (by decide) (by
  change check 1524 1 0 763 = true
  exact (check_append 1524 1 0 512 251
    (by decide +kernel)
    (by decide +kernel)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero1567 : a 1567 = 0 := vanishes (by decide) (by
  change check 1567 2 0 784 = true
  exact (check_append 1567 2 0 512 272
    (by decide +kernel)
    (by decide +kernel)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero1571 : a 1571 = 0 := vanishes (by decide) (by
  change check 1571 2 0 786 = true
  exact (check_append 1571 2 0 512 274
    (by decide +kernel)
    (by decide +kernel)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero1639 : a 1639 = 0 := vanishes (by decide) (by
  change check 1639 2 0 820 = true
  exact (check_append 1639 2 0 512 308
    (by decide +kernel)
    (by decide +kernel)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero1682 : a 1682 = 0 := vanishes (by decide) (by
  change check 1682 1 0 842 = true
  exact (check_append 1682 1 0 512 330
    (by decide +kernel)
    (by decide +kernel)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero1712 : a 1712 = 0 := vanishes (by decide) (by
  change check 1712 1 0 857 = true
  exact (check_append 1712 1 0 512 345
    (by decide +kernel)
    (by decide +kernel)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero1732 : a 1732 = 0 := vanishes (by decide) (by
  change check 1732 1 0 867 = true
  exact (check_append 1732 1 0 512 355
    (by decide +kernel)
    (by decide +kernel)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero1760 : a 1760 = 0 := vanishes (by decide) (by
  change check 1760 1 0 881 = true
  exact (check_append 1760 1 0 512 369
    (by decide +kernel)
    (by decide +kernel)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero1819 : a 1819 = 0 := vanishes (by decide) (by
  change check 1819 2 0 910 = true
  exact (check_append 1819 2 0 512 398
    (by decide +kernel)
    (by decide +kernel)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero1870 : a 1870 = 0 := vanishes (by decide) (by
  change check 1870 1 0 936 = true
  exact (check_append 1870 1 0 512 424
    (by decide +kernel)
    (by decide +kernel)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero1916 : a 1916 = 0 := vanishes (by decide) (by
  change check 1916 1 0 959 = true
  exact (check_append 1916 1 0 512 447
    (by decide +kernel)
    (by decide +kernel)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero1924 : a 1924 = 0 := vanishes (by decide) (by
  change check 1924 1 0 963 = true
  exact (check_append 1924 1 0 512 451
    (by decide +kernel)
    (by decide +kernel)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero1966 : a 1966 = 0 := vanishes (by decide) (by
  change check 1966 1 0 984 = true
  exact (check_append 1966 1 0 512 472
    (by decide +kernel)
    (by decide +kernel)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero2017 : a 2017 = 0 := vanishes (by decide) (by
  change check 2017 2 0 1009 = true
  exact (check_append 2017 2 0 512 497
    (by decide +kernel)
    (by decide +kernel)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero2147 : a 2147 = 0 := vanishes (by decide) (by
  change check 2147 2 0 1074 = true
  exact (check_append 2147 2 0 512 562
    (by decide +kernel)
    (check_append 2147 2 512 512 50
    (by decide +kernel)
    (by decide +kernel))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero2176 : a 2176 = 0 := vanishes (by decide) (by
  change check 2176 1 0 1089 = true
  exact (check_append 2176 1 0 512 577
    (by decide +kernel)
    (check_append 2176 1 512 512 65
    (by decide +kernel)
    (by decide +kernel))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero2243 : a 2243 = 0 := vanishes (by decide) (by
  change check 2243 2 0 1122 = true
  exact (check_append 2243 2 0 512 610
    (by decide +kernel)
    (check_append 2243 2 512 512 98
    (by decide +kernel)
    (by decide +kernel))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero2357 : a 2357 = 0 := vanishes (by decide) (by
  change check 2357 2 0 1179 = true
  exact (check_append 2357 2 0 512 667
    (by decide +kernel)
    (check_append 2357 2 512 512 155
    (by decide +kernel)
    (by decide +kernel))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero2366 : a 2366 = 0 := vanishes (by decide) (by
  change check 2366 1 0 1184 = true
  exact (check_append 2366 1 0 512 672
    (by decide +kernel)
    (check_append 2366 1 512 512 160
    (by decide +kernel)
    (by decide +kernel))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero2396 : a 2396 = 0 := vanishes (by decide) (by
  change check 2396 1 0 1199 = true
  exact (check_append 2396 1 0 512 687
    (by decide +kernel)
    (check_append 2396 1 512 512 175
    (by decide +kernel)
    (by decide +kernel))))

def batch01 : Finset ℕ := {1193, 1199, 1223, 1252, 1392, 1403, 1414, 1422, 1494, 1502, 1524, 1567, 1571, 1639, 1682, 1712, 1732, 1760, 1819, 1870, 1916, 1924, 1966, 2017, 2147, 2176, 2243, 2357, 2366, 2396}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem batch01_sound (n : ℕ) (h : n ∈ batch01) : 1 ≤ n ∧ a n = 0 := by
  simp only [batch01, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, zero1193⟩
  · exact ⟨by decide, zero1199⟩
  · exact ⟨by decide, zero1223⟩
  · exact ⟨by decide, zero1252⟩
  · exact ⟨by decide, zero1392⟩
  · exact ⟨by decide, zero1403⟩
  · exact ⟨by decide, zero1414⟩
  · exact ⟨by decide, zero1422⟩
  · exact ⟨by decide, zero1494⟩
  · exact ⟨by decide, zero1502⟩
  · exact ⟨by decide, zero1524⟩
  · exact ⟨by decide, zero1567⟩
  · exact ⟨by decide, zero1571⟩
  · exact ⟨by decide, zero1639⟩
  · exact ⟨by decide, zero1682⟩
  · exact ⟨by decide, zero1712⟩
  · exact ⟨by decide, zero1732⟩
  · exact ⟨by decide, zero1760⟩
  · exact ⟨by decide, zero1819⟩
  · exact ⟨by decide, zero1870⟩
  · exact ⟨by decide, zero1916⟩
  · exact ⟨by decide, zero1924⟩
  · exact ⟨by decide, zero1966⟩
  · exact ⟨by decide, zero2017⟩
  · exact ⟨by decide, zero2147⟩
  · exact ⟨by decide, zero2176⟩
  · exact ⟨by decide, zero2243⟩
  · exact ⟨by decide, zero2357⟩
  · exact ⟨by decide, zero2366⟩
  · exact ⟨by decide, zero2396⟩


end A278341Finite

namespace A278341Finite

open OMA.S_oeis_a278341


set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero2551 : a 2551 = 0 := vanishes (by decide) (by
  change check 2551 2 0 1276 = true
  exact (check_append 2551 2 0 512 764
    (by decide +kernel)
    (check_append 2551 2 512 512 252
    (by decide +kernel)
    (by decide +kernel))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero2567 : a 2567 = 0 := vanishes (by decide) (by
  change check 2567 2 0 1284 = true
  exact (check_append 2567 2 0 512 772
    (by decide +kernel)
    (check_append 2567 2 512 512 260
    (by decide +kernel)
    (by decide +kernel))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero2607 : a 2607 = 0 := vanishes (by decide) (by
  change check 2607 2 0 1304 = true
  exact (check_append 2607 2 0 512 792
    (by decide +kernel)
    (check_append 2607 2 512 512 280
    (by decide +kernel)
    (by decide +kernel))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero2627 : a 2627 = 0 := vanishes (by decide) (by
  change check 2627 2 0 1314 = true
  exact (check_append 2627 2 0 512 802
    (by decide +kernel)
    (check_append 2627 2 512 512 290
    (by decide +kernel)
    (by decide +kernel))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero2647 : a 2647 = 0 := vanishes (by decide) (by
  change check 2647 2 0 1324 = true
  exact (check_append 2647 2 0 512 812
    (by decide +kernel)
    (check_append 2647 2 512 512 300
    (by decide +kernel)
    (by decide +kernel))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero2743 : a 2743 = 0 := vanishes (by decide) (by
  change check 2743 2 0 1372 = true
  exact (check_append 2743 2 0 512 860
    (by decide +kernel)
    (check_append 2743 2 512 512 348
    (by decide +kernel)
    (by decide +kernel))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero2846 : a 2846 = 0 := vanishes (by decide) (by
  change check 2846 1 0 1424 = true
  exact (check_append 2846 1 0 512 912
    (by decide +kernel)
    (check_append 2846 1 512 512 400
    (by decide +kernel)
    (by decide +kernel))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero2903 : a 2903 = 0 := vanishes (by decide) (by
  change check 2903 2 0 1452 = true
  exact (check_append 2903 2 0 512 940
    (by decide +kernel)
    (check_append 2903 2 512 512 428
    (by decide +kernel)
    (by decide +kernel))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero2986 : a 2986 = 0 := vanishes (by decide) (by
  change check 2986 1 0 1494 = true
  exact (check_append 2986 1 0 512 982
    (by decide +kernel)
    (check_append 2986 1 512 512 470
    (by decide +kernel)
    (by decide +kernel))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero3266 : a 3266 = 0 := vanishes (by decide) (by
  change check 3266 1 0 1634 = true
  exact (check_append 3266 1 0 512 1122
    (by decide +kernel)
    (check_append 3266 1 512 512 610
    (by decide +kernel)
    (check_append 3266 1 1024 512 98
    (by decide +kernel)
    (by decide +kernel)))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero3327 : a 3327 = 0 := vanishes (by decide) (by
  change check 3327 2 0 1664 = true
  exact (check_append 3327 2 0 512 1152
    (by decide +kernel)
    (check_append 3327 2 512 512 640
    (by decide +kernel)
    (check_append 3327 2 1024 512 128
    (by decide +kernel)
    (by decide +kernel)))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero3373 : a 3373 = 0 := vanishes (by decide) (by
  change check 3373 2 0 1687 = true
  exact (check_append 3373 2 0 512 1175
    (by decide +kernel)
    (check_append 3373 2 512 512 663
    (by decide +kernel)
    (check_append 3373 2 1024 512 151
    (by decide +kernel)
    (by decide +kernel)))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero3466 : a 3466 = 0 := vanishes (by decide) (by
  change check 3466 1 0 1734 = true
  exact (check_append 3466 1 0 512 1222
    (by decide +kernel)
    (check_append 3466 1 512 512 710
    (by decide +kernel)
    (check_append 3466 1 1024 512 198
    (by decide +kernel)
    (by decide +kernel)))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero3479 : a 3479 = 0 := vanishes (by decide) (by
  change check 3479 2 0 1740 = true
  exact (check_append 3479 2 0 512 1228
    (by decide +kernel)
    (check_append 3479 2 512 512 716
    (by decide +kernel)
    (check_append 3479 2 1024 512 204
    (by decide +kernel)
    (by decide +kernel)))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero3811 : a 3811 = 0 := vanishes (by decide) (by
  change check 3811 2 0 1906 = true
  exact (check_append 3811 2 0 512 1394
    (by decide +kernel)
    (check_append 3811 2 512 512 882
    (by decide +kernel)
    (check_append 3811 2 1024 512 370
    (by decide +kernel)
    (by decide +kernel)))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero3832 : a 3832 = 0 := vanishes (by decide) (by
  change check 3832 1 0 1917 = true
  exact (check_append 3832 1 0 512 1405
    (by decide +kernel)
    (check_append 3832 1 512 512 893
    (by decide +kernel)
    (check_append 3832 1 1024 512 381
    (by decide +kernel)
    (by decide +kernel)))))

def batch02 : Finset ℕ := {2551, 2567, 2607, 2627, 2647, 2743, 2846, 2903, 2986, 3266, 3327, 3373, 3466, 3479, 3811, 3832}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem batch02_sound (n : ℕ) (h : n ∈ batch02) : 1 ≤ n ∧ a n = 0 := by
  simp only [batch02, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, zero2551⟩
  · exact ⟨by decide, zero2567⟩
  · exact ⟨by decide, zero2607⟩
  · exact ⟨by decide, zero2627⟩
  · exact ⟨by decide, zero2647⟩
  · exact ⟨by decide, zero2743⟩
  · exact ⟨by decide, zero2846⟩
  · exact ⟨by decide, zero2903⟩
  · exact ⟨by decide, zero2986⟩
  · exact ⟨by decide, zero3266⟩
  · exact ⟨by decide, zero3327⟩
  · exact ⟨by decide, zero3373⟩
  · exact ⟨by decide, zero3466⟩
  · exact ⟨by decide, zero3479⟩
  · exact ⟨by decide, zero3811⟩
  · exact ⟨by decide, zero3832⟩


end A278341Finite

namespace A278341Finite

open OMA.S_oeis_a278341


set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero3980 : a 3980 = 0 := vanishes (by decide) (by
  change check 3980 1 0 1991 = true
  exact (check_append 3980 1 0 512 1479
    (by decide +kernel)
    (check_append 3980 1 512 512 967
    (by decide +kernel)
    (check_append 3980 1 1024 512 455
    (by decide +kernel)
    (by decide +kernel)))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero4016 : a 4016 = 0 := vanishes (by decide) (by
  change check 4016 1 0 2009 = true
  exact (check_append 4016 1 0 512 1497
    (by decide +kernel)
    (check_append 4016 1 512 512 985
    (by decide +kernel)
    (check_append 4016 1 1024 512 473
    (by decide +kernel)
    (by decide +kernel)))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero4072 : a 4072 = 0 := vanishes (by decide) (by
  change check 4072 1 0 2037 = true
  exact (check_append 4072 1 0 512 1525
    (by decide +kernel)
    (check_append 4072 1 512 512 1013
    (by decide +kernel)
    (check_append 4072 1 1024 512 501
    (by decide +kernel)
    (by decide +kernel)))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero4093 : a 4093 = 0 := vanishes (by decide) (by
  change check 4093 2 0 2047 = true
  exact (check_append 4093 2 0 512 1535
    (by decide +kernel)
    (check_append 4093 2 512 512 1023
    (by decide +kernel)
    (check_append 4093 2 1024 512 511
    (by decide +kernel)
    (by decide +kernel)))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero4232 : a 4232 = 0 := vanishes (by decide) (by
  change check 4232 1 0 2117 = true
  exact (check_append 4232 1 0 1024 1093
    (check_append 4232 1 0 512 512
    (by decide +kernel)
    (by decide +kernel))
    (check_append 4232 1 1024 512 581
    (by decide +kernel)
    (check_append 4232 1 1536 512 69
    (by decide +kernel)
    (by decide +kernel)))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero4316 : a 4316 = 0 := vanishes (by decide) (by
  change check 4316 1 0 2159 = true
  exact (check_append 4316 1 0 1024 1135
    (check_append 4316 1 0 512 512
    (by decide +kernel)
    (by decide +kernel))
    (check_append 4316 1 1024 512 623
    (by decide +kernel)
    (check_append 4316 1 1536 512 111
    (by decide +kernel)
    (by decide +kernel)))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero4346 : a 4346 = 0 := vanishes (by decide) (by
  change check 4346 1 0 2174 = true
  exact (check_append 4346 1 0 1024 1150
    (check_append 4346 1 0 512 512
    (by decide +kernel)
    (by decide +kernel))
    (check_append 4346 1 1024 512 638
    (by decide +kernel)
    (check_append 4346 1 1536 512 126
    (by decide +kernel)
    (by decide +kernel)))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero4372 : a 4372 = 0 := vanishes (by decide) (by
  change check 4372 1 0 2187 = true
  exact (check_append 4372 1 0 1024 1163
    (check_append 4372 1 0 512 512
    (by decide +kernel)
    (by decide +kernel))
    (check_append 4372 1 1024 512 651
    (by decide +kernel)
    (check_append 4372 1 1536 512 139
    (by decide +kernel)
    (by decide +kernel)))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero4376 : a 4376 = 0 := vanishes (by decide) (by
  change check 4376 1 0 2189 = true
  exact (check_append 4376 1 0 1024 1165
    (check_append 4376 1 0 512 512
    (by decide +kernel)
    (by decide +kernel))
    (check_append 4376 1 1024 512 653
    (by decide +kernel)
    (check_append 4376 1 1536 512 141
    (by decide +kernel)
    (by decide +kernel)))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero4402 : a 4402 = 0 := vanishes (by decide) (by
  change check 4402 1 0 2202 = true
  exact (check_append 4402 1 0 1024 1178
    (check_append 4402 1 0 512 512
    (by decide +kernel)
    (by decide +kernel))
    (check_append 4402 1 1024 512 666
    (by decide +kernel)
    (check_append 4402 1 1536 512 154
    (by decide +kernel)
    (by decide +kernel)))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero4432 : a 4432 = 0 := vanishes (by decide) (by
  change check 4432 1 0 2217 = true
  exact (check_append 4432 1 0 1024 1193
    (check_append 4432 1 0 512 512
    (by decide +kernel)
    (by decide +kernel))
    (check_append 4432 1 1024 512 681
    (by decide +kernel)
    (check_append 4432 1 1536 512 169
    (by decide +kernel)
    (by decide +kernel)))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero4482 : a 4482 = 0 := vanishes (by decide) (by
  change check 4482 1 0 2242 = true
  exact (check_append 4482 1 0 1024 1218
    (check_append 4482 1 0 512 512
    (by decide +kernel)
    (by decide +kernel))
    (check_append 4482 1 1024 512 706
    (by decide +kernel)
    (check_append 4482 1 1536 512 194
    (by decide +kernel)
    (by decide +kernel)))))

def batch03 : Finset ℕ := {3980, 4016, 4072, 4093, 4232, 4316, 4346, 4372, 4376, 4402, 4432, 4482}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem batch03_sound (n : ℕ) (h : n ∈ batch03) : 1 ≤ n ∧ a n = 0 := by
  simp only [batch03, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, zero3980⟩
  · exact ⟨by decide, zero4016⟩
  · exact ⟨by decide, zero4072⟩
  · exact ⟨by decide, zero4093⟩
  · exact ⟨by decide, zero4232⟩
  · exact ⟨by decide, zero4316⟩
  · exact ⟨by decide, zero4346⟩
  · exact ⟨by decide, zero4372⟩
  · exact ⟨by decide, zero4376⟩
  · exact ⟨by decide, zero4402⟩
  · exact ⟨by decide, zero4432⟩
  · exact ⟨by decide, zero4482⟩


end A278341Finite

namespace A278341Finite

open OMA.S_oeis_a278341


set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero4516 : a 4516 = 0 := vanishes (by decide) (by
  change check 4516 1 0 2259 = true
  exact (check_append 4516 1 0 1024 1235
    (check_append 4516 1 0 512 512
    (by decide +kernel)
    (by decide +kernel))
    (check_append 4516 1 1024 512 723
    (by decide +kernel)
    (check_append 4516 1 1536 512 211
    (by decide +kernel)
    (by decide +kernel)))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero4552 : a 4552 = 0 := vanishes (by decide) (by
  change check 4552 1 0 2277 = true
  exact (check_append 4552 1 0 1024 1253
    (check_append 4552 1 0 512 512
    (by decide +kernel)
    (by decide +kernel))
    (check_append 4552 1 1024 512 741
    (by decide +kernel)
    (check_append 4552 1 1536 512 229
    (by decide +kernel)
    (by decide +kernel)))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero4642 : a 4642 = 0 := vanishes (by decide) (by
  change check 4642 1 0 2322 = true
  exact (check_append 4642 1 0 1024 1298
    (check_append 4642 1 0 512 512
    (by decide +kernel)
    (by decide +kernel))
    (check_append 4642 1 1024 512 786
    (by decide +kernel)
    (check_append 4642 1 1536 512 274
    (by decide +kernel)
    (by decide +kernel)))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero4646 : a 4646 = 0 := vanishes (by decide) (by
  change check 4646 1 0 2324 = true
  exact (check_append 4646 1 0 1024 1300
    (check_append 4646 1 0 512 512
    (by decide +kernel)
    (by decide +kernel))
    (check_append 4646 1 1024 512 788
    (by decide +kernel)
    (check_append 4646 1 1536 512 276
    (by decide +kernel)
    (by decide +kernel)))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero4676 : a 4676 = 0 := vanishes (by decide) (by
  change check 4676 1 0 2339 = true
  exact (check_append 4676 1 0 1024 1315
    (check_append 4676 1 0 512 512
    (by decide +kernel)
    (by decide +kernel))
    (check_append 4676 1 1024 512 803
    (by decide +kernel)
    (check_append 4676 1 1536 512 291
    (by decide +kernel)
    (by decide +kernel)))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero4691 : a 4691 = 0 := vanishes (by decide) (by
  change check 4691 2 0 2346 = true
  exact (check_append 4691 2 0 1024 1322
    (check_append 4691 2 0 512 512
    (by decide +kernel)
    (by decide +kernel))
    (check_append 4691 2 1024 512 810
    (by decide +kernel)
    (check_append 4691 2 1536 512 298
    (by decide +kernel)
    (by decide +kernel)))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero4732 : a 4732 = 0 := vanishes (by decide) (by
  change check 4732 1 0 2367 = true
  exact (check_append 4732 1 0 1024 1343
    (check_append 4732 1 0 512 512
    (by decide +kernel)
    (by decide +kernel))
    (check_append 4732 1 1024 512 831
    (by decide +kernel)
    (check_append 4732 1 1536 512 319
    (by decide +kernel)
    (by decide +kernel)))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero4807 : a 4807 = 0 := vanishes (by decide) (by
  change check 4807 2 0 2404 = true
  exact (check_append 4807 2 0 1024 1380
    (check_append 4807 2 0 512 512
    (by decide +kernel)
    (by decide +kernel))
    (check_append 4807 2 1024 512 868
    (by decide +kernel)
    (check_append 4807 2 1536 512 356
    (by decide +kernel)
    (by decide +kernel)))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero4856 : a 4856 = 0 := vanishes (by decide) (by
  change check 4856 1 0 2429 = true
  exact (check_append 4856 1 0 1024 1405
    (check_append 4856 1 0 512 512
    (by decide +kernel)
    (by decide +kernel))
    (check_append 4856 1 1024 512 893
    (by decide +kernel)
    (check_append 4856 1 1536 512 381
    (by decide +kernel)
    (by decide +kernel)))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero4886 : a 4886 = 0 := vanishes (by decide) (by
  change check 4886 1 0 2444 = true
  exact (check_append 4886 1 0 1024 1420
    (check_append 4886 1 0 512 512
    (by decide +kernel)
    (by decide +kernel))
    (check_append 4886 1 1024 512 908
    (by decide +kernel)
    (check_append 4886 1 1536 512 396
    (by decide +kernel)
    (by decide +kernel)))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero4910 : a 4910 = 0 := vanishes (by decide) (by
  change check 4910 1 0 2456 = true
  exact (check_append 4910 1 0 1024 1432
    (check_append 4910 1 0 512 512
    (by decide +kernel)
    (by decide +kernel))
    (check_append 4910 1 1024 512 920
    (by decide +kernel)
    (check_append 4910 1 1536 512 408
    (by decide +kernel)
    (by decide +kernel)))))

def batch04 : Finset ℕ := {4516, 4552, 4642, 4646, 4676, 4691, 4732, 4807, 4856, 4886, 4910}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem batch04_sound (n : ℕ) (h : n ∈ batch04) : 1 ≤ n ∧ a n = 0 := by
  simp only [batch04, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, zero4516⟩
  · exact ⟨by decide, zero4552⟩
  · exact ⟨by decide, zero4642⟩
  · exact ⟨by decide, zero4646⟩
  · exact ⟨by decide, zero4676⟩
  · exact ⟨by decide, zero4691⟩
  · exact ⟨by decide, zero4732⟩
  · exact ⟨by decide, zero4807⟩
  · exact ⟨by decide, zero4856⟩
  · exact ⟨by decide, zero4886⟩
  · exact ⟨by decide, zero4910⟩


end A278341Finite

namespace A278341Finite

open OMA.S_oeis_a278341


set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero4936 : a 4936 = 0 := vanishes (by decide) (by
  change check 4936 1 0 2469 = true
  exact (check_append 4936 1 0 1024 1445
    (check_append 4936 1 0 512 512
    (by decide +kernel)
    (by decide +kernel))
    (check_append 4936 1 1024 512 933
    (by decide +kernel)
    (check_append 4936 1 1536 512 421
    (by decide +kernel)
    (by decide +kernel)))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero4942 : a 4942 = 0 := vanishes (by decide) (by
  change check 4942 1 0 2472 = true
  exact (check_append 4942 1 0 1024 1448
    (check_append 4942 1 0 512 512
    (by decide +kernel)
    (by decide +kernel))
    (check_append 4942 1 1024 512 936
    (by decide +kernel)
    (check_append 4942 1 1536 512 424
    (by decide +kernel)
    (by decide +kernel)))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero4958 : a 4958 = 0 := vanishes (by decide) (by
  change check 4958 1 0 2480 = true
  exact (check_append 4958 1 0 1024 1456
    (check_append 4958 1 0 512 512
    (by decide +kernel)
    (by decide +kernel))
    (check_append 4958 1 1024 512 944
    (by decide +kernel)
    (check_append 4958 1 1536 512 432
    (by decide +kernel)
    (by decide +kernel)))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero5050 : a 5050 = 0 := vanishes (by decide) (by
  change check 5050 1 0 2526 = true
  exact (check_append 5050 1 0 1024 1502
    (check_append 5050 1 0 512 512
    (by decide +kernel)
    (by decide +kernel))
    (check_append 5050 1 1024 512 990
    (by decide +kernel)
    (check_append 5050 1 1536 512 478
    (by decide +kernel)
    (by decide +kernel)))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero5066 : a 5066 = 0 := vanishes (by decide) (by
  change check 5066 1 0 2534 = true
  exact (check_append 5066 1 0 1024 1510
    (check_append 5066 1 0 512 512
    (by decide +kernel)
    (by decide +kernel))
    (check_append 5066 1 1024 512 998
    (by decide +kernel)
    (check_append 5066 1 1536 512 486
    (by decide +kernel)
    (by decide +kernel)))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero5167 : a 5167 = 0 := vanishes (by decide) (by
  change check 5167 2 0 2584 = true
  exact (check_append 5167 2 0 1024 1560
    (check_append 5167 2 0 512 512
    (by decide +kernel)
    (by decide +kernel))
    (check_append 5167 2 1024 512 1048
    (by decide +kernel)
    (check_append 5167 2 1536 512 536
    (by decide +kernel)
    (check_append 5167 2 2048 512 24
    (by decide +kernel)
    (by decide +kernel))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero5300 : a 5300 = 0 := vanishes (by decide) (by
  change check 5300 1 0 2651 = true
  exact (check_append 5300 1 0 1024 1627
    (check_append 5300 1 0 512 512
    (by decide +kernel)
    (by decide +kernel))
    (check_append 5300 1 1024 512 1115
    (by decide +kernel)
    (check_append 5300 1 1536 512 603
    (by decide +kernel)
    (check_append 5300 1 2048 512 91
    (by decide +kernel)
    (by decide +kernel))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero5420 : a 5420 = 0 := vanishes (by decide) (by
  change check 5420 1 0 2711 = true
  exact (check_append 5420 1 0 1024 1687
    (check_append 5420 1 0 512 512
    (by decide +kernel)
    (by decide +kernel))
    (check_append 5420 1 1024 512 1175
    (by decide +kernel)
    (check_append 5420 1 1536 512 663
    (by decide +kernel)
    (check_append 5420 1 2048 512 151
    (by decide +kernel)
    (by decide +kernel))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero5428 : a 5428 = 0 := vanishes (by decide) (by
  change check 5428 1 0 2715 = true
  exact (check_append 5428 1 0 1024 1691
    (check_append 5428 1 0 512 512
    (by decide +kernel)
    (by decide +kernel))
    (check_append 5428 1 1024 512 1179
    (by decide +kernel)
    (check_append 5428 1 1536 512 667
    (by decide +kernel)
    (check_append 5428 1 2048 512 155
    (by decide +kernel)
    (by decide +kernel))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero5486 : a 5486 = 0 := vanishes (by decide) (by
  change check 5486 1 0 2744 = true
  exact (check_append 5486 1 0 1024 1720
    (check_append 5486 1 0 512 512
    (by decide +kernel)
    (by decide +kernel))
    (check_append 5486 1 1024 512 1208
    (by decide +kernel)
    (check_append 5486 1 1536 512 696
    (by decide +kernel)
    (check_append 5486 1 2048 512 184
    (by decide +kernel)
    (by decide +kernel))))))

def batch05 : Finset ℕ := {4936, 4942, 4958, 5050, 5066, 5167, 5300, 5420, 5428, 5486}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem batch05_sound (n : ℕ) (h : n ∈ batch05) : 1 ≤ n ∧ a n = 0 := by
  simp only [batch05, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, zero4936⟩
  · exact ⟨by decide, zero4942⟩
  · exact ⟨by decide, zero4958⟩
  · exact ⟨by decide, zero5050⟩
  · exact ⟨by decide, zero5066⟩
  · exact ⟨by decide, zero5167⟩
  · exact ⟨by decide, zero5300⟩
  · exact ⟨by decide, zero5420⟩
  · exact ⟨by decide, zero5428⟩
  · exact ⟨by decide, zero5486⟩


end A278341Finite

namespace A278341Finite

open OMA.S_oeis_a278341


set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero5851 : a 5851 = 0 := vanishes (by decide) (by
  change check 5851 2 0 2926 = true
  exact (check_append 5851 2 0 1024 1902
    (check_append 5851 2 0 512 512
    (by decide +kernel)
    (by decide +kernel))
    (check_append 5851 2 1024 512 1390
    (by decide +kernel)
    (check_append 5851 2 1536 512 878
    (by decide +kernel)
    (check_append 5851 2 2048 512 366
    (by decide +kernel)
    (by decide +kernel))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero5911 : a 5911 = 0 := vanishes (by decide) (by
  change check 5911 2 0 2956 = true
  exact (check_append 5911 2 0 1024 1932
    (check_append 5911 2 0 512 512
    (by decide +kernel)
    (by decide +kernel))
    (check_append 5911 2 1024 512 1420
    (by decide +kernel)
    (check_append 5911 2 1536 512 908
    (by decide +kernel)
    (check_append 5911 2 2048 512 396
    (by decide +kernel)
    (by decide +kernel))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero6326 : a 6326 = 0 := vanishes (by decide) (by
  change check 6326 1 0 3164 = true
  exact (check_append 6326 1 0 1536 1628
    (check_append 6326 1 0 512 1024
    (by decide +kernel)
    (check_append 6326 1 512 512 512
    (by decide +kernel)
    (by decide +kernel)))
    (check_append 6326 1 1536 512 1116
    (by decide +kernel)
    (check_append 6326 1 2048 512 604
    (by decide +kernel)
    (check_append 6326 1 2560 512 92
    (by decide +kernel)
    (by decide +kernel))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero6448 : a 6448 = 0 := vanishes (by decide) (by
  change check 6448 1 0 3225 = true
  exact (check_append 6448 1 0 1536 1689
    (check_append 6448 1 0 512 1024
    (by decide +kernel)
    (check_append 6448 1 512 512 512
    (by decide +kernel)
    (by decide +kernel)))
    (check_append 6448 1 1536 512 1177
    (by decide +kernel)
    (check_append 6448 1 2048 512 665
    (by decide +kernel)
    (check_append 6448 1 2560 512 153
    (by decide +kernel)
    (by decide +kernel))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero7058 : a 7058 = 0 := vanishes (by decide) (by
  change check 7058 1 0 3530 = true
  exact (check_append 7058 1 0 1536 1994
    (check_append 7058 1 0 512 1024
    (by decide +kernel)
    (check_append 7058 1 512 512 512
    (by decide +kernel)
    (by decide +kernel)))
    (check_append 7058 1 1536 512 1482
    (by decide +kernel)
    (check_append 7058 1 2048 512 970
    (by decide +kernel)
    (check_append 7058 1 2560 512 458
    (by decide +kernel)
    (by decide +kernel))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero7331 : a 7331 = 0 := vanishes (by decide) (by
  change check 7331 2 0 3666 = true
  exact (check_append 7331 2 0 1536 2130
    (check_append 7331 2 0 512 1024
    (by decide +kernel)
    (check_append 7331 2 512 512 512
    (by decide +kernel)
    (by decide +kernel)))
    (check_append 7331 2 1536 1024 1106
    (check_append 7331 2 1536 512 512
    (by decide +kernel)
    (by decide +kernel))
    (check_append 7331 2 2560 512 594
    (by decide +kernel)
    (check_append 7331 2 3072 512 82
    (by decide +kernel)
    (by decide +kernel))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero7811 : a 7811 = 0 := vanishes (by decide) (by
  change check 7811 2 0 3906 = true
  exact (check_append 7811 2 0 1536 2370
    (check_append 7811 2 0 512 1024
    (by decide +kernel)
    (check_append 7811 2 512 512 512
    (by decide +kernel)
    (by decide +kernel)))
    (check_append 7811 2 1536 1024 1346
    (check_append 7811 2 1536 512 512
    (by decide +kernel)
    (by decide +kernel))
    (check_append 7811 2 2560 512 834
    (by decide +kernel)
    (check_append 7811 2 3072 512 322
    (by decide +kernel)
    (by decide +kernel))))))

def batch06 : Finset ℕ := {5851, 5911, 6326, 6448, 7058, 7331, 7811}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem batch06_sound (n : ℕ) (h : n ∈ batch06) : 1 ≤ n ∧ a n = 0 := by
  simp only [batch06, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, zero5851⟩
  · exact ⟨by decide, zero5911⟩
  · exact ⟨by decide, zero6326⟩
  · exact ⟨by decide, zero6448⟩
  · exact ⟨by decide, zero7058⟩
  · exact ⟨by decide, zero7331⟩
  · exact ⟨by decide, zero7811⟩


end A278341Finite

namespace A278341Finite

open OMA.S_oeis_a278341


set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero8051 : a 8051 = 0 := vanishes (by decide) (by
  change check 8051 2 0 4026 = true
  exact (check_append 8051 2 0 1536 2490
    (check_append 8051 2 0 512 1024
    (by decide +kernel)
    (check_append 8051 2 512 512 512
    (by decide +kernel)
    (by decide +kernel)))
    (check_append 8051 2 1536 1024 1466
    (check_append 8051 2 1536 512 512
    (by decide +kernel)
    (by decide +kernel))
    (check_append 8051 2 2560 512 954
    (by decide +kernel)
    (check_append 8051 2 3072 512 442
    (by decide +kernel)
    (by decide +kernel))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero8171 : a 8171 = 0 := vanishes (by decide) (by
  change check 8171 2 0 4086 = true
  exact (check_append 8171 2 0 1536 2550
    (check_append 8171 2 0 512 1024
    (by decide +kernel)
    (check_append 8171 2 512 512 512
    (by decide +kernel)
    (by decide +kernel)))
    (check_append 8171 2 1536 1024 1526
    (check_append 8171 2 1536 512 512
    (by decide +kernel)
    (by decide +kernel))
    (check_append 8171 2 2560 512 1014
    (by decide +kernel)
    (check_append 8171 2 3072 512 502
    (by decide +kernel)
    (by decide +kernel))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero8179 : a 8179 = 0 := vanishes (by decide) (by
  change check 8179 2 0 4090 = true
  exact (check_append 8179 2 0 1536 2554
    (check_append 8179 2 0 512 1024
    (by decide +kernel)
    (check_append 8179 2 512 512 512
    (by decide +kernel)
    (by decide +kernel)))
    (check_append 8179 2 1536 1024 1530
    (check_append 8179 2 1536 512 512
    (by decide +kernel)
    (by decide +kernel))
    (check_append 8179 2 2560 512 1018
    (by decide +kernel)
    (check_append 8179 2 3072 512 506
    (by decide +kernel)
    (by decide +kernel))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero11171 : a 11171 = 0 := vanishes (by decide) (by
  change check 11171 2 0 5586 = true
  exact (check_append 11171 2 0 2560 3026
    (check_append 11171 2 0 1024 1536
    (check_append 11171 2 0 512 512
    (by decide +kernel)
    (by decide +kernel))
    (check_append 11171 2 1024 512 1024
    (by decide +kernel)
    (check_append 11171 2 1536 512 512
    (by decide +kernel)
    (by decide +kernel))))
    (check_append 11171 2 2560 1024 2002
    (check_append 11171 2 2560 512 512
    (by decide +kernel)
    (by decide +kernel))
    (check_append 11171 2 3584 512 1490
    (by decide +kernel)
    (check_append 11171 2 4096 512 978
    (by decide +kernel)
    (check_append 11171 2 4608 512 466
    (by decide +kernel)
    (by decide +kernel)))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero12011 : a 12011 = 0 := vanishes (by decide) (by
  change check 12011 2 0 6006 = true
  exact (check_append 12011 2 0 2560 3446
    (check_append 12011 2 0 1024 1536
    (check_append 12011 2 0 512 512
    (by decide +kernel)
    (by decide +kernel))
    (check_append 12011 2 1024 512 1024
    (by decide +kernel)
    (check_append 12011 2 1536 512 512
    (by decide +kernel)
    (by decide +kernel))))
    (check_append 12011 2 2560 1536 1910
    (check_append 12011 2 2560 512 1024
    (by decide +kernel)
    (check_append 12011 2 3072 512 512
    (by decide +kernel)
    (by decide +kernel)))
    (check_append 12011 2 4096 512 1398
    (by decide +kernel)
    (check_append 12011 2 4608 512 886
    (by decide +kernel)
    (check_append 12011 2 5120 512 374
    (by decide +kernel)
    (by decide +kernel)))))))

def batch07 : Finset ℕ := {8051, 8171, 8179, 11171, 12011}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem batch07_sound (n : ℕ) (h : n ∈ batch07) : 1 ≤ n ∧ a n = 0 := by
  simp only [batch07, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, zero8051⟩
  · exact ⟨by decide, zero8171⟩
  · exact ⟨by decide, zero8179⟩
  · exact ⟨by decide, zero11171⟩
  · exact ⟨by decide, zero12011⟩


end A278341Finite

namespace A278341Finite

open OMA.S_oeis_a278341


set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero12056 : a 12056 = 0 := vanishes (by decide) (by
  change check 12056 1 0 6029 = true
  exact (check_append 12056 1 0 2560 3469
    (check_append 12056 1 0 1024 1536
    (check_append 12056 1 0 512 512
    (by decide +kernel)
    (by decide +kernel))
    (check_append 12056 1 1024 512 1024
    (by decide +kernel)
    (check_append 12056 1 1536 512 512
    (by decide +kernel)
    (by decide +kernel))))
    (check_append 12056 1 2560 1536 1933
    (check_append 12056 1 2560 512 1024
    (by decide +kernel)
    (check_append 12056 1 3072 512 512
    (by decide +kernel)
    (by decide +kernel)))
    (check_append 12056 1 4096 512 1421
    (by decide +kernel)
    (check_append 12056 1 4608 512 909
    (by decide +kernel)
    (check_append 12056 1 5120 512 397
    (by decide +kernel)
    (by decide +kernel)))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero12058 : a 12058 = 0 := vanishes (by decide) (by
  change check 12058 1 0 6030 = true
  exact (check_append 12058 1 0 2560 3470
    (check_append 12058 1 0 1024 1536
    (check_append 12058 1 0 512 512
    (by decide +kernel)
    (by decide +kernel))
    (check_append 12058 1 1024 512 1024
    (by decide +kernel)
    (check_append 12058 1 1536 512 512
    (by decide +kernel)
    (by decide +kernel))))
    (check_append 12058 1 2560 1536 1934
    (check_append 12058 1 2560 512 1024
    (by decide +kernel)
    (check_append 12058 1 3072 512 512
    (by decide +kernel)
    (by decide +kernel)))
    (check_append 12058 1 4096 512 1422
    (by decide +kernel)
    (check_append 12058 1 4608 512 910
    (by decide +kernel)
    (check_append 12058 1 5120 512 398
    (by decide +kernel)
    (by decide +kernel)))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero12278 : a 12278 = 0 := vanishes (by decide) (by
  change check 12278 1 0 6140 = true
  exact (check_append 12278 1 0 2560 3580
    (check_append 12278 1 0 1024 1536
    (check_append 12278 1 0 512 512
    (by decide +kernel)
    (by decide +kernel))
    (check_append 12278 1 1024 512 1024
    (by decide +kernel)
    (check_append 12278 1 1536 512 512
    (by decide +kernel)
    (by decide +kernel))))
    (check_append 12278 1 2560 1536 2044
    (check_append 12278 1 2560 512 1024
    (by decide +kernel)
    (check_append 12278 1 3072 512 512
    (by decide +kernel)
    (by decide +kernel)))
    (check_append 12278 1 4096 512 1532
    (by decide +kernel)
    (check_append 12278 1 4608 512 1020
    (by decide +kernel)
    (check_append 12278 1 5120 512 508
    (by decide +kernel)
    (by decide +kernel)))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero12538 : a 12538 = 0 := vanishes (by decide) (by
  change check 12538 1 0 6270 = true
  exact (check_append 12538 1 0 3072 3198
    (check_append 12538 1 0 1536 1536
    (check_append 12538 1 0 512 1024
    (by decide +kernel)
    (check_append 12538 1 512 512 512
    (by decide +kernel)
    (by decide +kernel)))
    (check_append 12538 1 1536 512 1024
    (by decide +kernel)
    (check_append 12538 1 2048 512 512
    (by decide +kernel)
    (by decide +kernel))))
    (check_append 12538 1 3072 1536 1662
    (check_append 12538 1 3072 512 1024
    (by decide +kernel)
    (check_append 12538 1 3584 512 512
    (by decide +kernel)
    (by decide +kernel)))
    (check_append 12538 1 4608 512 1150
    (by decide +kernel)
    (check_append 12538 1 5120 512 638
    (by decide +kernel)
    (check_append 12538 1 5632 512 126
    (by decide +kernel)
    (by decide +kernel)))))))

def batch08 : Finset ℕ := {12056, 12058, 12278, 12538}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem batch08_sound (n : ℕ) (h : n ∈ batch08) : 1 ≤ n ∧ a n = 0 := by
  simp only [batch08, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨by decide, zero12056⟩
  · exact ⟨by decide, zero12058⟩
  · exact ⟨by decide, zero12278⟩
  · exact ⟨by decide, zero12538⟩


end A278341Finite

namespace A278341Finite

open OMA.S_oeis_a278341


set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero13396 : a 13396 = 0 := vanishes (by decide) (by
  change check 13396 1 0 6699 = true
  exact (check_append 13396 1 0 3072 3627
    (check_append 13396 1 0 1536 1536
    (check_append 13396 1 0 512 1024
    (by decide +kernel)
    (check_append 13396 1 512 512 512
    (by decide +kernel)
    (by decide +kernel)))
    (check_append 13396 1 1536 512 1024
    (by decide +kernel)
    (check_append 13396 1 2048 512 512
    (by decide +kernel)
    (by decide +kernel))))
    (check_append 13396 1 3072 1536 2091
    (check_append 13396 1 3072 512 1024
    (by decide +kernel)
    (check_append 13396 1 3584 512 512
    (by decide +kernel)
    (by decide +kernel)))
    (check_append 13396 1 4608 1024 1067
    (check_append 13396 1 4608 512 512
    (by decide +kernel)
    (by decide +kernel))
    (check_append 13396 1 5632 512 555
    (by decide +kernel)
    (check_append 13396 1 6144 512 43
    (by decide +kernel)
    (by decide +kernel)))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero13966 : a 13966 = 0 := vanishes (by decide) (by
  change check 13966 1 0 6984 = true
  exact (check_append 13966 1 0 3072 3912
    (check_append 13966 1 0 1536 1536
    (check_append 13966 1 0 512 1024
    (by decide +kernel)
    (check_append 13966 1 512 512 512
    (by decide +kernel)
    (by decide +kernel)))
    (check_append 13966 1 1536 512 1024
    (by decide +kernel)
    (check_append 13966 1 2048 512 512
    (by decide +kernel)
    (by decide +kernel))))
    (check_append 13966 1 3072 1536 2376
    (check_append 13966 1 3072 512 1024
    (by decide +kernel)
    (check_append 13966 1 3584 512 512
    (by decide +kernel)
    (by decide +kernel)))
    (check_append 13966 1 4608 1024 1352
    (check_append 13966 1 4608 512 512
    (by decide +kernel)
    (by decide +kernel))
    (check_append 13966 1 5632 512 840
    (by decide +kernel)
    (check_append 13966 1 6144 512 328
    (by decide +kernel)
    (by decide +kernel)))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero14348 : a 14348 = 0 := vanishes (by decide) (by
  change check 14348 1 0 7175 = true
  exact (check_append 14348 1 0 3584 3591
    (check_append 14348 1 0 1536 2048
    (check_append 14348 1 0 512 1024
    (by decide +kernel)
    (check_append 14348 1 512 512 512
    (by decide +kernel)
    (by decide +kernel)))
    (check_append 14348 1 1536 1024 1024
    (check_append 14348 1 1536 512 512
    (by decide +kernel)
    (by decide +kernel))
    (check_append 14348 1 2560 512 512
    (by decide +kernel)
    (by decide +kernel))))
    (check_append 14348 1 3584 1536 2055
    (check_append 14348 1 3584 512 1024
    (by decide +kernel)
    (check_append 14348 1 4096 512 512
    (by decide +kernel)
    (by decide +kernel)))
    (check_append 14348 1 5120 1024 1031
    (check_append 14348 1 5120 512 512
    (by decide +kernel)
    (by decide +kernel))
    (check_append 14348 1 6144 512 519
    (by decide +kernel)
    (check_append 14348 1 6656 512 7
    (by decide +kernel)
    (by decide +kernel)))))))

def batch09 : Finset ℕ := {13396, 13966, 14348}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem batch09_sound (n : ℕ) (h : n ∈ batch09) : 1 ≤ n ∧ a n = 0 := by
  simp only [batch09, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl
  · exact ⟨by decide, zero13396⟩
  · exact ⟨by decide, zero13966⟩
  · exact ⟨by decide, zero14348⟩


end A278341Finite

namespace A278341Finite

open OMA.S_oeis_a278341


set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero21764 : a 21764 = 0 := vanishes (by decide) (by
  change check 21764 1 0 10883 = true
  exact (check_append 21764 1 0 5120 5763
    (check_append 21764 1 0 2560 2560
    (check_append 21764 1 0 1024 1536
    (check_append 21764 1 0 512 512
    (by decide +kernel)
    (by decide +kernel))
    (check_append 21764 1 1024 512 1024
    (by decide +kernel)
    (check_append 21764 1 1536 512 512
    (by decide +kernel)
    (by decide +kernel))))
    (check_append 21764 1 2560 1024 1536
    (check_append 21764 1 2560 512 512
    (by decide +kernel)
    (by decide +kernel))
    (check_append 21764 1 3584 512 1024
    (by decide +kernel)
    (check_append 21764 1 4096 512 512
    (by decide +kernel)
    (by decide +kernel)))))
    (check_append 21764 1 5120 2560 3203
    (check_append 21764 1 5120 1024 1536
    (check_append 21764 1 5120 512 512
    (by decide +kernel)
    (by decide +kernel))
    (check_append 21764 1 6144 512 1024
    (by decide +kernel)
    (check_append 21764 1 6656 512 512
    (by decide +kernel)
    (by decide +kernel))))
    (check_append 21764 1 7680 1536 1667
    (check_append 21764 1 7680 512 1024
    (by decide +kernel)
    (check_append 21764 1 8192 512 512
    (by decide +kernel)
    (by decide +kernel)))
    (check_append 21764 1 9216 512 1155
    (by decide +kernel)
    (check_append 21764 1 9728 512 643
    (by decide +kernel)
    (check_append 21764 1 10240 512 131
    (by decide +kernel)
    (by decide +kernel))))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero26203 : a 26203 = 0 := vanishes (by decide) (by
  change check 26203 2 0 13102 = true
  exact (check_append 26203 2 0 6144 6958
    (check_append 26203 2 0 3072 3072
    (check_append 26203 2 0 1536 1536
    (check_append 26203 2 0 512 1024
    (by decide +kernel)
    (check_append 26203 2 512 512 512
    (by decide +kernel)
    (by decide +kernel)))
    (check_append 26203 2 1536 512 1024
    (by decide +kernel)
    (check_append 26203 2 2048 512 512
    (by decide +kernel)
    (by decide +kernel))))
    (check_append 26203 2 3072 1536 1536
    (check_append 26203 2 3072 512 1024
    (by decide +kernel)
    (check_append 26203 2 3584 512 512
    (by decide +kernel)
    (by decide +kernel)))
    (check_append 26203 2 4608 512 1024
    (by decide +kernel)
    (check_append 26203 2 5120 512 512
    (by decide +kernel)
    (by decide +kernel)))))
    (check_append 26203 2 6144 3072 3886
    (check_append 26203 2 6144 1536 1536
    (check_append 26203 2 6144 512 1024
    (by decide +kernel)
    (check_append 26203 2 6656 512 512
    (by decide +kernel)
    (by decide +kernel)))
    (check_append 26203 2 7680 512 1024
    (by decide +kernel)
    (check_append 26203 2 8192 512 512
    (by decide +kernel)
    (by decide +kernel))))
    (check_append 26203 2 9216 1536 2350
    (check_append 26203 2 9216 512 1024
    (by decide +kernel)
    (check_append 26203 2 9728 512 512
    (by decide +kernel)
    (by decide +kernel)))
    (check_append 26203 2 10752 1024 1326
    (check_append 26203 2 10752 512 512
    (by decide +kernel)
    (by decide +kernel))
    (check_append 26203 2 11776 512 814
    (by decide +kernel)
    (check_append 26203 2 12288 512 302
    (by decide +kernel)
    (by decide +kernel))))))))

def batch10 : Finset ℕ := {21764, 26203}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem batch10_sound (n : ℕ) (h : n ∈ batch10) : 1 ≤ n ∧ a n = 0 := by
  simp only [batch10, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl
  · exact ⟨by decide, zero21764⟩
  · exact ⟨by decide, zero26203⟩


end A278341Finite

namespace A278341Finite

open OMA.S_oeis_a278341


set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem zero27964 : a 27964 = 0 := vanishes (by decide) (by
  change check 27964 1 0 13983 = true
  exact (check_append 27964 1 0 6656 7327
    (check_append 27964 1 0 3072 3584
    (check_append 27964 1 0 1536 1536
    (check_append 27964 1 0 512 1024
    (by decide +kernel)
    (check_append 27964 1 512 512 512
    (by decide +kernel)
    (by decide +kernel)))
    (check_append 27964 1 1536 512 1024
    (by decide +kernel)
    (check_append 27964 1 2048 512 512
    (by decide +kernel)
    (by decide +kernel))))
    (check_append 27964 1 3072 1536 2048
    (check_append 27964 1 3072 512 1024
    (by decide +kernel)
    (check_append 27964 1 3584 512 512
    (by decide +kernel)
    (by decide +kernel)))
    (check_append 27964 1 4608 1024 1024
    (check_append 27964 1 4608 512 512
    (by decide +kernel)
    (by decide +kernel))
    (check_append 27964 1 5632 512 512
    (by decide +kernel)
    (by decide +kernel)))))
    (check_append 27964 1 6656 3584 3743
    (check_append 27964 1 6656 1536 2048
    (check_append 27964 1 6656 512 1024
    (by decide +kernel)
    (check_append 27964 1 7168 512 512
    (by decide +kernel)
    (by decide +kernel)))
    (check_append 27964 1 8192 1024 1024
    (check_append 27964 1 8192 512 512
    (by decide +kernel)
    (by decide +kernel))
    (check_append 27964 1 9216 512 512
    (by decide +kernel)
    (by decide +kernel))))
    (check_append 27964 1 10240 1536 2207
    (check_append 27964 1 10240 512 1024
    (by decide +kernel)
    (check_append 27964 1 10752 512 512
    (by decide +kernel)
    (by decide +kernel)))
    (check_append 27964 1 11776 1024 1183
    (check_append 27964 1 11776 512 512
    (by decide +kernel)
    (by decide +kernel))
    (check_append 27964 1 12800 512 671
    (by decide +kernel)
    (check_append 27964 1 13312 512 159
    (by decide +kernel)
    (by decide +kernel))))))))

def batch11 : Finset ℕ := {27964}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem batch11_sound (n : ℕ) (h : n ∈ batch11) : 1 ≤ n ∧ a n = 0 := by
  simp only [batch11, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl
  · exact ⟨by decide, zero27964⟩


end A278341Finite

namespace A278341Finite

open OMA.S_oeis_a278341

def listed : Finset ℕ := batch00 ∪ (batch01 ∪ (batch02 ∪ (batch03 ∪ (batch04 ∪ (batch05 ∪ (batch06 ∪ (batch07 ∪ (batch08 ∪ (batch09 ∪ (batch10 ∪ (batch11)))))))))))

theorem listed_card : listed.card = 208 := by decide +kernel

theorem listed_sound (n : ℕ) (h : n ∈ listed) : 1 ≤ n ∧ a n = 0 := by
  simp only [listed, Finset.mem_union] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · exact batch00_sound n h
  · exact batch01_sound n h
  · exact batch02_sound n h
  · exact batch03_sound n h
  · exact batch04_sound n h
  · exact batch05_sound n h
  · exact batch06_sound n h
  · exact batch07_sound n h
  · exact batch08_sound n h
  · exact batch09_sound n h
  · exact batch10_sound n h
  · exact batch11_sound n h

theorem at_least_208 : (208 : ℕ∞) ≤ Set.encard {n : ℕ | 1 ≤ n ∧ a n = 0} := by
  have hs : (listed : Set ℕ) ⊆ {n : ℕ | 1 ≤ n ∧ a n = 0} :=
    fun n hn => listed_sound n hn
  simpa [listed_card] using Set.encard_le_encard hs

theorem exact_iff_no_other_zero : (type_of% @OMA.S_oeis_a278341.main) ↔
    ∀ n : ℕ, 1 ≤ n → n ∉ listed → a n ≠ 0 := by
  let allZeros : Set ℕ := {n | 1 ≤ n ∧ a n = 0}
  have hcard : (listed : Set ℕ).ncard = 208 := by simp [listed_card]
  have hincl : (listed : Set ℕ) ⊆ allZeros := fun n hn => listed_sound n hn
  change allZeros.ncard = 208 ↔ _
  constructor
  · intro h
    have hfin := Set.finite_of_ncard_ne_zero (s := allZeros) (by omega)
    have heq := Set.eq_of_subset_of_ncard_le hincl (by omega) hfin
    intro n hn hl hz
    apply hl
    change n ∈ (listed : Set ℕ)
    rw [heq]
    exact ⟨hn, hz⟩
  · intro h
    have heq : (listed : Set ℕ) = allZeros := by
      apply Set.Subset.antisymm hincl
      intro n hn
      by_contra hl
      exact h n hn.1 hl hn.2
    rw [← heq, hcard]


end A278341Finite

namespace A278341Finite

open OMA.S_oeis_a278341

theorem divisibleFrom_false {n fuel start d : ℕ}
    (h : divisibleFrom n fuel start = false)
    (hlo : start ≤ d) (hhi : d < start + fuel) (hsmall : d * d ≤ n) : ¬ d ∣ n := by
  induction fuel generalizing start with
  | zero => omega
  | succ fuel ih =>
    unfold divisibleFrom at h
    split at h
    · rename_i hlarge
      have hmul := Nat.mul_le_mul hlo hlo
      omega
    split at h
    · contradiction
    rename_i hnd
    by_cases he : d = start
    · subst d
      exact fun hd => hnd (Nat.mod_eq_zero_of_dvd hd)
    · exact ih h (by omega) (by omega)

theorem prime_of_composite_false {n : ℕ} (hn : n ≤ 39366)
    (h : composite n = false) : n.Prime := by
  simp only [composite, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
  apply Nat.prime_def_le_sqrt.2
  refine ⟨by omega, ?_⟩
  intro d hd hs
  have hsq : d * d ≤ n := Nat.le_sqrt.mp hs
  have hl : d < 200 := by
    by_contra hc
    have hm := Nat.mul_le_mul (by omega : 200 ≤ d) (by omega : 200 ≤ d)
    omega
  exact divisibleFrom_false h.2 hd (by omega) hsq

def represented (n q : ℕ) : Bool :=
  let c := if n % 2 = 0 then 1 else 2
  decide (2 * q ≤ n) && !prevents n c q

theorem represented_sound {n q : ℕ} (hn : n ≤ 27964) (h : represented n q = true) :
    a n ≠ 0 := by
  let c := if n % 2 = 0 then 1 else 2
  let p := n - c * q
  change (decide (2 * q ≤ n) && !prevents n c q) = true at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  have hq : q ≤ 27964 := by omega
  have hp : p ≤ 27964 := by dsimp [p]; omega
  have bmax (x : ℕ) : band x ≤ 9 := by unfold band; split_ifs <;> decide
  have bounded (x : ℕ) : 2 * 3 ^ band x - x ≤ 39366 := by
    have hle := Nat.pow_le_pow_right (n := 3) (by decide) (bmax x)
    omega
  have htest := h.2
  change prevents n c q = false at htest
  simp only [prevents, ← show p = n - c * q by rfl, Bool.or_eq_false_iff,
    decide_eq_false_iff_not] at htest
  rcases htest with ⟨⟨hlo, hhi⟩, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩⟩
  have hc : Close q p := by
    change t q ≤ t p + 1 ∧ t p ≤ t q + 1
    rw [← band_eq hq, ← band_eq hp]
    omega
  have hs : InS q := ⟨prime_of_composite_false (by omega) h1,
    (band_eq hq) ▸ prime_of_composite_false (bounded q) h2⟩
  have ht : InS p := ⟨prime_of_composite_false (by omega) h3,
    (band_eq hp) ▸ prime_of_composite_false (bounded p) h4⟩
  have hr : q ∈ Finset.range (n + 1) := Finset.mem_range.2 (by omega)
  by_cases he : n % 2 = 0
  · have heq : p = n - q := by simp [p, c, he]
    rw [heq] at hc ht
    rw [a, if_pos he]
    exact (Finset.card_pos.mpr ⟨q, Finset.mem_filter.2 ⟨hr, h.1, hs, ht, hc⟩⟩).ne'
  · have heq : p = n - 2 * q := by simp [p, c, he]
    rw [heq] at hc ht
    rw [a, if_neg he]
    exact (Finset.card_pos.mpr ⟨q, Finset.mem_filter.2 ⟨hr, h.1, hs, ht, hc⟩⟩).ne'


end A278341Finite

namespace A278341Finite

open OMA.S_oeis_a278341

private theorem band_le (x : ℕ) : band x ≤ 9 := by unfold band; split_ifs <;> decide

private theorem mirror_bound (x : ℕ) : 2 * 3 ^ band x - x ≤ 39366 := by
  have hle := Nat.pow_le_pow_right (n := 3) (by decide) (band_le x)
  omega

def inSCheck (x : ℕ) : Bool := !composite x && !composite (2 * 3 ^ band x - x)

theorem inSCheck_sound {x : ℕ} (hx : x ≤ 27964) (h : inSCheck x = true) : InS x := by
  simp only [inSCheck, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨prime_of_composite_false (by omega) h.1,
    (band_eq hx) ▸ prime_of_composite_false (mirror_bound x) h.2⟩

def rangeCheck (test : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => true
  | lo, n + 1 => test lo && rangeCheck test (lo + 1) n

theorem rangeCheck_at {test : ℕ → Bool} {lo len x : ℕ}
    (h : rangeCheck test lo len = true) (hx₀ : lo ≤ x) (hx₁ : x < lo + len) :
    test x = true := by
  induction len generalizing lo with
  | zero => omega
  | succ len ih =>
    simp only [rangeCheck, Bool.and_eq_true] at h
    by_cases he : x = lo
    · exact he ▸ h.1
    · exact ih h.2 (by omega) (by omega)

theorem rangeCheck_join (test : ℕ → Bool) (lo n m : ℕ)
    (hleft : rangeCheck test lo n = true) (hright : rangeCheck test (lo + n) m = true) :
    rangeCheck test lo (n + m) = true := by
  induction n generalizing lo with
  | zero => simpa using hright
  | succ n ih =>
    simp only [rangeCheck, Bool.and_eq_true] at hleft
    rw [Nat.succ_add, rangeCheck, Bool.and_eq_true]
    exact ⟨hleft.1, ih (lo + 1) hleft.2 (by
      rw [show lo + 1 + n = lo + (n + 1) by omega]
      exact hright)⟩

def admissibleBit (mask x : ℕ) : Bool := !mask.testBit x || inSCheck x

theorem member_from_bit {mask x : ℕ}
    (h : rangeCheck (admissibleBit mask) 0 27965 = true)
    (hx : x ≤ 27964) (hb : mask.testBit x = true) : InS x := by
  have htest := rangeCheck_at h (Nat.zero_le _) (by omega : x < 0 + 27965)
  rw [admissibleBit, hb] at htest
  exact inSCheck_sound hx (by simpa using htest)

def maskWitness (mask n q : ℕ) : Bool :=
  let p := n - (if n % 2 = 0 then 1 else 2) * q
  decide (2 * q ≤ n) && mask.testBit q && mask.testBit p &&
    (decide (band q ≤ band p + 1) && decide (band p ≤ band q + 1))

theorem maskWitness_sound {mask n q : ℕ}
    (hmask : rangeCheck (admissibleBit mask) 0 27965 = true)
    (hn : n ≤ 27964) (h : maskWitness mask n q = true) : a n ≠ 0 := by
  let p := n - (if n % 2 = 0 then 1 else 2) * q
  change (decide (2 * q ≤ n) && mask.testBit q && mask.testBit p &&
    (decide (band q ≤ band p + 1) && decide (band p ≤ band q + 1))) = true at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hq, hqb⟩, hpb⟩, hlow, hhigh⟩ := h
  have hq' : q ≤ 27964 := by omega
  have hp : p ≤ 27964 := by dsimp [p]; omega
  have hs := member_from_bit hmask hq' hqb
  have ht := member_from_bit hmask hp hpb
  have hc : Close q p := ⟨by simpa [← band_eq hq', ← band_eq hp] using hlow,
    by simpa [← band_eq hq', ← band_eq hp] using hhigh⟩
  have hr : q ∈ Finset.range (n + 1) := Finset.mem_range.2 (by omega)
  by_cases he : n % 2 = 0
  · have heq : p = n - q := by simp [p, he]
    rw [heq] at hc ht
    rw [a, if_pos he]
    exact (Finset.card_pos.mpr ⟨q, Finset.mem_filter.2 ⟨hr, hq, hs, ht, hc⟩⟩).ne'
  · have heq : p = n - 2 * q := by simp [p, he]
    rw [heq] at hc ht
    rw [a, if_neg he]
    exact (Finset.card_pos.mpr ⟨q, Finset.mem_filter.2 ⟨hr, hq, hs, ht, hc⟩⟩).ne'

def witnessCheck (mask : ℕ) (exceptions : List ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | n, q :: qs =>
    (if q = 0 then exceptions.contains n else maskWitness mask n q) &&
      witnessCheck mask exceptions (n + 1) qs

theorem witnessCheck_sound {mask lo n : ℕ} {exceptions qs : List ℕ}
    (hmask : rangeCheck (admissibleBit mask) 0 27965 = true)
    (h : witnessCheck mask exceptions lo qs = true)
    (hn : n ≤ 27964) (hn₀ : lo ≤ n) (hn₁ : n < lo + qs.length)
    (hne : n ∉ exceptions) : a n ≠ 0 := by
  induction qs generalizing lo with
  | nil => simp at hn₁; omega
  | cons q qs ih =>
    simp only [witnessCheck, Bool.and_eq_true] at h
    by_cases he : n = lo
    · subst n
      by_cases hq : q = 0
      · have hmem : lo ∈ exceptions := List.contains_iff_mem.mp (by simpa [hq] using h.1)
        exact (hne hmem).elim
      · exact maskWitness_sound hmask hn (by simpa [hq] using h.1)
    · exact ih h.2 (by omega) (by simp only [List.length_cons] at hn₁; omega)


end A278341Finite

namespace A278341Finite

def certifiedMask : ℕ := 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000008000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000800000000000000000000800000000000000000000000008000020000000000020000000000000000000000000000000000000000000000800000000000000000000000000020000000000000000800000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000820000000020000000000028000000000000000020000000800200000000000000000000000000000000000000000000000000008000000000000008000000000000000000800020000000000000000020200000000000000000000000000000000000000000000000000000000000000000000000800200000000000000000000800020000008000000200000000000008000000000200800220000000020000000000000000000000000000000800000000000000000000020208000000200000000a00000000000000800000000000000800000000000000000000000000000200000208000000000000000000000020008000000000000000020000208800000200000000000800000000000200000000000000000000000000000000000000000000000800000000000200000008000000000000000000000000000000000000000000000800000200000200000000000000000020000000008000000200000000028000008000000028000000000000000000000020000000000200000000000020000200000000000000000000000000000200000000000200000000000000000000000200800000000000000000200000000020000008200000000800200020800000000200020008000000000000800000000000000008000020008000000000000000200000008000000200000200000000000808000000000000000000800008000000000000008800000000000200000000020000000820808000000000200800000000000020000000000200000000000000000800000000020000000000200020000000000020800000020000008020008000800000000000000000200000000820000000000008000000020000008000008000000000000000000000000000000208000000000000000020000000000000000200800008000000200000800000000000800800000000008000000000000000800000000020000000000200020000020800000000200000008000000008000000008000008000008000800200000000000000000000008000020008000000000000000000000000000000000000008800200a00800000000000000008200020000200000000800200000800200000000000000000000000000008000800200000000000800000000000208000000000008000000200000008008000000200000200000000000000000020008020000000800200000000000800000000000200000000800000000000000000008020000000800000000000000000800000000208000000000800000000000000000008008000000000200020000000000200000020000000808000000000000000008008000000000008008000800000008020200800000000000000800000800000000000000000020000000008800000000000000020000020800000000000020800200000000000000208000000000000000020000000a00200800000000000008000000000000800020008000200000000020020000200800000200000000800000000200000000000000800800800000020000008000000020000000008000000000000020008000000800808000000000008008020000000000000000000000200000000000000800020000000000000000000000200000000000020000000000020000800008008020200000008800020000800800000008020200000000008000200000000000200000800000000000000000008020020000008000000200800000800000000000000000000000000000000008020000008000000000200800008008020000000008000000000000000000000800000020008000a00000020000000000000020000200000000000000000000a00028000000000000000000020000200000020000000200000028000800200000008000000000000000000000800000000200800800000020000000000800000200800000000000000000000000000000000008000008020000000800000200200800000000000000000008000020000000000020000800000000020200800000008008000200008800000020200800800008000200000000000200000000000020000000000000000000000200008000000000000020000000000000000000000200800800000000000808008000000800200000000000000800000000200000000800000200000008008008000000000000020000000008000000020000008020000200200000000020000800200008000000000000800000000000008020028000000200000000000000000820000000000800020008200000000000008200000200000000000000008800000000200000000000000000008000008000000000000008020200800000008000800800000000000800800000000000000000808000000200000020000000000200020000000000800800000000000800208000000200008000820000000000200000000000008000800000000000000020000000000000000008000008000800000000808000000000800800200800200000000008800000020000000000200200000008000000000808000000000800000020800000200008000000000220800200800000000800020800000000008200020200000000000020200020800000000008200008000000008020008220000000000800020000008200000008000000000808000000000800000020020000000000200000008800000000020008020008008000000000808000000008000800000800000000000000000200000000000000008000800000000000020000000000208000800020000000820008008000020200200800008020020800008800000020000008000008200000a00008008000800200000000020000800008000200000000020008000800800028000020800000800000200000008800008200200800008020020200000808028020000020800200000008200000020800000020008200000200a00800020a00208820028200020808228a8

def zeroList : List ℕ := [1, 2, 3, 4, 5, 7, 32, 52, 55, 56, 58, 61, 64, 66, 72, 80, 86, 88, 89, 94, 101, 103, 108, 109,
    128, 130, 131, 161, 173, 187, 193, 194, 213, 214, 224, 244, 253, 260, 270, 292, 304, 314, 323, 334, 344, 348, 349, 365,
    370, 373, 388, 404, 424, 454, 470, 478, 482, 490, 502, 512, 518, 533, 544, 545, 554, 557, 563, 574, 580, 584, 589, 608,
    655, 661, 677, 688, 691, 692, 701, 711, 731, 782, 790, 802, 829, 832, 841, 844, 852, 859, 872, 902, 969, 972, 992, 1009,
    1022, 1039, 1069, 1072, 1079, 1099, 1112, 1126, 1129, 1139, 1149, 1193, 1199, 1223, 1252, 1392, 1403, 1414, 1422, 1494, 1502, 1524, 1567, 1571,
    1639, 1682, 1712, 1732, 1760, 1819, 1870, 1916, 1924, 1966, 2017, 2147, 2176, 2243, 2357, 2366, 2396, 2551, 2567, 2607, 2627, 2647, 2743, 2846,
    2903, 2986, 3266, 3327, 3373, 3466, 3479, 3811, 3832, 3980, 4016, 4072, 4093, 4232, 4316, 4346, 4372, 4376, 4402, 4432, 4482, 4516, 4552, 4642,
    4646, 4676, 4691, 4732, 4807, 4856, 4886, 4910, 4936, 4942, 4958, 5050, 5066, 5167, 5300, 5420, 5428, 5486, 5851, 5911, 6326, 6448, 7058, 7331,
    7811, 8051, 8171, 8179, 11171, 12011, 12056, 12058, 12278, 12538, 13396, 13966, 14348, 21764, 26203, 27964]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem mask_checked : rangeCheck (admissibleBit certifiedMask) 0 27965 = true := by
  exact (rangeCheck_join (admissibleBit certifiedMask) 0 13824 14141
    (rangeCheck_join (admissibleBit certifiedMask) 0 6912 6912
    (rangeCheck_join (admissibleBit certifiedMask) 0 3328 3584
    (rangeCheck_join (admissibleBit certifiedMask) 0 1536 1792
    (rangeCheck_join (admissibleBit certifiedMask) 0 768 768
    (rangeCheck_join (admissibleBit certifiedMask) 0 256 512
    (by decide +kernel)
    (rangeCheck_join (admissibleBit certifiedMask) 256 256 256
    (by decide +kernel)
    (by decide +kernel)))
    (rangeCheck_join (admissibleBit certifiedMask) 768 256 512
    (by decide +kernel)
    (rangeCheck_join (admissibleBit certifiedMask) 1024 256 256
    (by decide +kernel)
    (by decide +kernel))))
    (rangeCheck_join (admissibleBit certifiedMask) 1536 768 1024
    (rangeCheck_join (admissibleBit certifiedMask) 1536 256 512
    (by decide +kernel)
    (rangeCheck_join (admissibleBit certifiedMask) 1792 256 256
    (by decide +kernel)
    (by decide +kernel)))
    (rangeCheck_join (admissibleBit certifiedMask) 2304 512 512
    (rangeCheck_join (admissibleBit certifiedMask) 2304 256 256
    (by decide +kernel)
    (by decide +kernel))
    (rangeCheck_join (admissibleBit certifiedMask) 2816 256 256
    (by decide +kernel)
    (by decide +kernel)))))
    (rangeCheck_join (admissibleBit certifiedMask) 3328 1792 1792
    (rangeCheck_join (admissibleBit certifiedMask) 3328 768 1024
    (rangeCheck_join (admissibleBit certifiedMask) 3328 256 512
    (by decide +kernel)
    (rangeCheck_join (admissibleBit certifiedMask) 3584 256 256
    (by decide +kernel)
    (by decide +kernel)))
    (rangeCheck_join (admissibleBit certifiedMask) 4096 512 512
    (rangeCheck_join (admissibleBit certifiedMask) 4096 256 256
    (by decide +kernel)
    (by decide +kernel))
    (rangeCheck_join (admissibleBit certifiedMask) 4608 256 256
    (by decide +kernel)
    (by decide +kernel))))
    (rangeCheck_join (admissibleBit certifiedMask) 5120 768 1024
    (rangeCheck_join (admissibleBit certifiedMask) 5120 256 512
    (by decide +kernel)
    (rangeCheck_join (admissibleBit certifiedMask) 5376 256 256
    (by decide +kernel)
    (by decide +kernel)))
    (rangeCheck_join (admissibleBit certifiedMask) 5888 512 512
    (rangeCheck_join (admissibleBit certifiedMask) 5888 256 256
    (by decide +kernel)
    (by decide +kernel))
    (rangeCheck_join (admissibleBit certifiedMask) 6400 256 256
    (by decide +kernel)
    (by decide +kernel))))))
    (rangeCheck_join (admissibleBit certifiedMask) 6912 3328 3584
    (rangeCheck_join (admissibleBit certifiedMask) 6912 1536 1792
    (rangeCheck_join (admissibleBit certifiedMask) 6912 768 768
    (rangeCheck_join (admissibleBit certifiedMask) 6912 256 512
    (by decide +kernel)
    (rangeCheck_join (admissibleBit certifiedMask) 7168 256 256
    (by decide +kernel)
    (by decide +kernel)))
    (rangeCheck_join (admissibleBit certifiedMask) 7680 256 512
    (by decide +kernel)
    (rangeCheck_join (admissibleBit certifiedMask) 7936 256 256
    (by decide +kernel)
    (by decide +kernel))))
    (rangeCheck_join (admissibleBit certifiedMask) 8448 768 1024
    (rangeCheck_join (admissibleBit certifiedMask) 8448 256 512
    (by decide +kernel)
    (rangeCheck_join (admissibleBit certifiedMask) 8704 256 256
    (by decide +kernel)
    (by decide +kernel)))
    (rangeCheck_join (admissibleBit certifiedMask) 9216 512 512
    (rangeCheck_join (admissibleBit certifiedMask) 9216 256 256
    (by decide +kernel)
    (by decide +kernel))
    (rangeCheck_join (admissibleBit certifiedMask) 9728 256 256
    (by decide +kernel)
    (by decide +kernel)))))
    (rangeCheck_join (admissibleBit certifiedMask) 10240 1792 1792
    (rangeCheck_join (admissibleBit certifiedMask) 10240 768 1024
    (rangeCheck_join (admissibleBit certifiedMask) 10240 256 512
    (by decide +kernel)
    (rangeCheck_join (admissibleBit certifiedMask) 10496 256 256
    (by decide +kernel)
    (by decide +kernel)))
    (rangeCheck_join (admissibleBit certifiedMask) 11008 512 512
    (rangeCheck_join (admissibleBit certifiedMask) 11008 256 256
    (by decide +kernel)
    (by decide +kernel))
    (rangeCheck_join (admissibleBit certifiedMask) 11520 256 256
    (by decide +kernel)
    (by decide +kernel))))
    (rangeCheck_join (admissibleBit certifiedMask) 12032 768 1024
    (rangeCheck_join (admissibleBit certifiedMask) 12032 256 512
    (by decide +kernel)
    (rangeCheck_join (admissibleBit certifiedMask) 12288 256 256
    (by decide +kernel)
    (by decide +kernel)))
    (rangeCheck_join (admissibleBit certifiedMask) 12800 512 512
    (rangeCheck_join (admissibleBit certifiedMask) 12800 256 256
    (by decide +kernel)
    (by decide +kernel))
    (rangeCheck_join (admissibleBit certifiedMask) 13312 256 256
    (by decide +kernel)
    (by decide +kernel)))))))
    (rangeCheck_join (admissibleBit certifiedMask) 13824 6912 7229
    (rangeCheck_join (admissibleBit certifiedMask) 13824 3328 3584
    (rangeCheck_join (admissibleBit certifiedMask) 13824 1536 1792
    (rangeCheck_join (admissibleBit certifiedMask) 13824 768 768
    (rangeCheck_join (admissibleBit certifiedMask) 13824 256 512
    (by decide +kernel)
    (rangeCheck_join (admissibleBit certifiedMask) 14080 256 256
    (by decide +kernel)
    (by decide +kernel)))
    (rangeCheck_join (admissibleBit certifiedMask) 14592 256 512
    (by decide +kernel)
    (rangeCheck_join (admissibleBit certifiedMask) 14848 256 256
    (by decide +kernel)
    (by decide +kernel))))
    (rangeCheck_join (admissibleBit certifiedMask) 15360 768 1024
    (rangeCheck_join (admissibleBit certifiedMask) 15360 256 512
    (by decide +kernel)
    (rangeCheck_join (admissibleBit certifiedMask) 15616 256 256
    (by decide +kernel)
    (by decide +kernel)))
    (rangeCheck_join (admissibleBit certifiedMask) 16128 512 512
    (rangeCheck_join (admissibleBit certifiedMask) 16128 256 256
    (by decide +kernel)
    (by decide +kernel))
    (rangeCheck_join (admissibleBit certifiedMask) 16640 256 256
    (by decide +kernel)
    (by decide +kernel)))))
    (rangeCheck_join (admissibleBit certifiedMask) 17152 1792 1792
    (rangeCheck_join (admissibleBit certifiedMask) 17152 768 1024
    (rangeCheck_join (admissibleBit certifiedMask) 17152 256 512
    (by decide +kernel)
    (rangeCheck_join (admissibleBit certifiedMask) 17408 256 256
    (by decide +kernel)
    (by decide +kernel)))
    (rangeCheck_join (admissibleBit certifiedMask) 17920 512 512
    (rangeCheck_join (admissibleBit certifiedMask) 17920 256 256
    (by decide +kernel)
    (by decide +kernel))
    (rangeCheck_join (admissibleBit certifiedMask) 18432 256 256
    (by decide +kernel)
    (by decide +kernel))))
    (rangeCheck_join (admissibleBit certifiedMask) 18944 768 1024
    (rangeCheck_join (admissibleBit certifiedMask) 18944 256 512
    (by decide +kernel)
    (rangeCheck_join (admissibleBit certifiedMask) 19200 256 256
    (by decide +kernel)
    (by decide +kernel)))
    (rangeCheck_join (admissibleBit certifiedMask) 19712 512 512
    (rangeCheck_join (admissibleBit certifiedMask) 19712 256 256
    (by decide +kernel)
    (by decide +kernel))
    (rangeCheck_join (admissibleBit certifiedMask) 20224 256 256
    (by decide +kernel)
    (by decide +kernel))))))
    (rangeCheck_join (admissibleBit certifiedMask) 20736 3584 3645
    (rangeCheck_join (admissibleBit certifiedMask) 20736 1792 1792
    (rangeCheck_join (admissibleBit certifiedMask) 20736 768 1024
    (rangeCheck_join (admissibleBit certifiedMask) 20736 256 512
    (by decide +kernel)
    (rangeCheck_join (admissibleBit certifiedMask) 20992 256 256
    (by decide +kernel)
    (by decide +kernel)))
    (rangeCheck_join (admissibleBit certifiedMask) 21504 512 512
    (rangeCheck_join (admissibleBit certifiedMask) 21504 256 256
    (by decide +kernel)
    (by decide +kernel))
    (rangeCheck_join (admissibleBit certifiedMask) 22016 256 256
    (by decide +kernel)
    (by decide +kernel))))
    (rangeCheck_join (admissibleBit certifiedMask) 22528 768 1024
    (rangeCheck_join (admissibleBit certifiedMask) 22528 256 512
    (by decide +kernel)
    (rangeCheck_join (admissibleBit certifiedMask) 22784 256 256
    (by decide +kernel)
    (by decide +kernel)))
    (rangeCheck_join (admissibleBit certifiedMask) 23296 512 512
    (rangeCheck_join (admissibleBit certifiedMask) 23296 256 256
    (by decide +kernel)
    (by decide +kernel))
    (rangeCheck_join (admissibleBit certifiedMask) 23808 256 256
    (by decide +kernel)
    (by decide +kernel)))))
    (rangeCheck_join (admissibleBit certifiedMask) 24320 1792 1853
    (rangeCheck_join (admissibleBit certifiedMask) 24320 768 1024
    (rangeCheck_join (admissibleBit certifiedMask) 24320 256 512
    (by decide +kernel)
    (rangeCheck_join (admissibleBit certifiedMask) 24576 256 256
    (by decide +kernel)
    (by decide +kernel)))
    (rangeCheck_join (admissibleBit certifiedMask) 25088 512 512
    (rangeCheck_join (admissibleBit certifiedMask) 25088 256 256
    (by decide +kernel)
    (by decide +kernel))
    (rangeCheck_join (admissibleBit certifiedMask) 25600 256 256
    (by decide +kernel)
    (by decide +kernel))))
    (rangeCheck_join (admissibleBit certifiedMask) 26112 768 1085
    (rangeCheck_join (admissibleBit certifiedMask) 26112 256 512
    (by decide +kernel)
    (rangeCheck_join (admissibleBit certifiedMask) 26368 256 256
    (by decide +kernel)
    (by decide +kernel)))
    (rangeCheck_join (admissibleBit certifiedMask) 26880 512 573
    (rangeCheck_join (admissibleBit certifiedMask) 26880 256 256
    (by decide +kernel)
    (by decide +kernel))
    (rangeCheck_join (admissibleBit certifiedMask) 27392 256 317
    (by decide +kernel)
    (rangeCheck_join (admissibleBit certifiedMask) 27648 256 61
    (by decide +kernel)
    (by decide +kernel)))))))))

theorem zeroList_eq : zeroList.toFinset = listed := by decide +kernel

theorem no_zeroList_of_not_listed {n : ℕ} (h : n ∉ listed) : n ∉ zeroList := by
  intro hm
  exact h (by simpa [← zeroList_eq] using List.mem_toFinset.mpr hm)


end A278341Finite

namespace A278341Finite

open OMA.S_oeis_a278341


set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values1 : List ℕ := [0, 0, 0, 0, 0, 3, 0, 3, 3, 5, 3, 5, 3, 7, 5, 5, 3, 7, 7, 7, 5, 11, 5, 11,
    7, 13, 7, 11, 11, 13, 7, 0, 11, 17, 11, 13, 7, 7, 11, 17, 5, 11, 13, 13, 7, 23, 17, 17,
    13, 13, 7, 0, 11, 17, 0, 0, 13, 0, 11, 23, 0, 31, 13, 0, 17, 0, 31, 31, 23, 17, 17, 0,
    31, 37, 31, 23, 23, 17, 31, 0, 37, 23, 23, 23, 31, 0, 17, 0, 0, 31, 37, 31, 17, 0, 17, 37,
    37, 37, 23, 17, 0, 23, 0, 31, 23, 23, 17, 0, 0, 31, 37, 53, 17, 31, 31, 37, 17, 59, 23, 37,
    31, 61, 31, 23, 23, 53, 37, 0, 23, 0, 0, 31, 37, 61, 17, 53, 53, 37, 61, 61, 31, 59, 53, 61,
    31, 73, 23, 59, 59, 61, 31, 73, 37, 53, 59, 73, 37, 79, 53, 59, 0, 61, 31, 61, 31, 83, 53, 79,
    73, 61, 31, 83, 0, 73, 37, 73, 37, 89, 53, 79, 61, 73, 37, 83, 53, 83, 0, 79, 53, 89, 59, 83,
    0, 0, 53, 59, 59, 61, 73, 73, 59, 101, 83, 101, 61, 79, 53, 59, 53, 61, 61, 103, 0, 0, 53, 79,
    79, 109, 59, 83, 59, 73, 61, 0, 61, 89, 59, 79, 73, 103, 61, 83, 53, 61, 73, 109, 79, 89, 83, 103,
    79, 103, 53, 0, 53, 73, 73, 109, 61, 101, 89, 79, 0, 127, 53, 83]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check1 : witnessCheck certifiedMask zeroList 1 values1 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window1 (n : ℕ) (hlo : 1 ≤ n) (hhi : n < 257)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check1 (by omega) hlo (by simpa [values1] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values257 : List ℕ := [59, 109, 61, 0, 61, 89, 101, 127, 103, 127, 59, 89, 83, 0, 61, 79, 73, 101, 83, 83, 109, 139, 53, 101,
    89, 89, 73, 61, 53, 137, 89, 109, 103, 61, 59, 0, 83, 101, 61, 73, 59, 149, 53, 127, 61, 73, 83, 0,
    83, 83, 79, 79, 103, 137, 59, 83, 127, 0, 61, 137, 89, 89, 73, 127, 109, 149, 0, 101, 73, 103, 89, 149,
    53, 101, 79, 103, 103, 0, 53, 79, 79, 109, 73, 83, 59, 149, 103, 0, 61, 89, 59, 0, 0, 127, 61, 173,
    137, 61, 103, 127, 89, 101, 83, 103, 139, 139, 53, 101, 0, 73, 109, 139, 53, 0, 89, 79, 0, 61, 59, 83,
    137, 149, 61, 73, 59, 89, 137, 127, 61, 73, 79, 0, 83, 83, 109, 79, 127, 101, 83, 83, 109, 61, 53, 137,
    89, 89, 73, 0, 139, 149, 89, 101, 73, 73, 59, 149, 53, 101, 61, 79, 139, 59, 53, 61, 79, 109, 83, 0,
    59, 89, 127, 79, 61, 137, 59, 73, 127, 127, 61, 173, 149, 79, 73, 103, 89, 83, 53, 137, 193, 109, 109, 89,
    173, 101, 79, 103, 73, 0, 53, 149, 139, 109, 61, 101, 179, 103, 103, 127, 53, 173, 59, 109, 103, 0, 61, 179,
    83, 137, 109, 127, 59, 0, 83, 173, 61, 0, 73, 137, 89, 127, 193, 139, 193, 0, 89, 179, 73, 127, 73, 137,
    137, 139, 103, 193, 139, 0, 83, 137, 73, 139, 79, 149, 101, 173, 109, 0]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check257 : witnessCheck certifiedMask zeroList 257 values257 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window257 (n : ℕ) (hlo : 257 ≤ n) (hhi : n < 513)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check257 (by omega) hlo (by simpa [values257] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values513 : List ℕ := [83, 257, 83, 149, 79, 0, 103, 173, 149, 173, 193, 127, 83, 179, 89, 179, 223, 193, 109, 173, 0, 137, 139, 139,
    89, 179, 101, 173, 139, 193, 103, 0, 0, 149, 127, 139, 101, 257, 101, 193, 103, 0, 103, 263, 0, 149, 193, 193,
    101, 173, 0, 257, 103, 229, 109, 179, 173, 173, 139, 223, 223, 0, 173, 179, 109, 229, 193, 0, 137, 173, 223, 0,
    139, 293, 137, 179, 0, 193, 127, 173, 257, 257, 223, 229, 229, 179, 263, 263, 127, 193, 127, 257, 149, 257, 229, 0,
    173, 263, 137, 193, 127, 307, 139, 257, 257, 229, 223, 223, 127, 263, 137, 257, 139, 229, 139, 179, 263, 263, 229, 223,
    137, 173, 149, 149, 139, 229, 173, 179, 137, 193, 127, 307, 139, 257, 149, 229, 193, 313, 127, 263, 173, 193, 0, 307,
    149, 137, 173, 139, 0, 313, 127, 173, 149, 179, 139, 229, 223, 149, 137, 223, 127, 307, 139, 257, 0, 229, 193, 193,
    229, 263, 137, 193, 313, 337, 139, 0, 293, 229, 0, 0, 127, 173, 149, 257, 139, 349, 193, 179, 0, 263, 127, 307,
    173, 257, 149, 349, 223, 223, 0, 263, 137, 193, 127, 229, 139, 257, 263, 229, 229, 313, 137, 263, 179, 307, 139, 127,
    313, 263, 0, 293, 193, 337, 137, 347, 149, 137, 139, 139, 127, 293, 173, 223, 127, 307, 149, 257, 263, 149, 229, 313,
    193, 263, 173, 307, 337, 349, 149, 293, 137, 313, 307, 367, 137, 347, 179, 307]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check513 : witnessCheck certifiedMask zeroList 513 values513 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window513 (n : ℕ) (hlo : 513 ≤ n) (hhi : n < 769)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check513 (by omega) hlo (by simpa [values513] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values769 : List ℕ := [139, 223, 229, 173, 347, 173, 127, 229, 179, 179, 293, 179, 349, 0, 193, 263, 149, 337, 307, 349, 149, 0, 359, 193,
    223, 193, 137, 347, 179, 307, 139, 313, 127, 0, 347, 257, 193, 367, 173, 347, 293, 263, 337, 193, 173, 293, 293, 349,
    229, 409, 149, 359, 137, 223, 337, 223, 139, 359, 257, 229, 0, 229, 347, 0, 173, 313, 193, 349, 173, 347, 263, 293,
    0, 223, 223, 0, 149, 359, 193, 229, 179, 359, 257, 0, 127, 307, 127, 257, 359, 257, 0, 313, 257, 263, 257, 263,
    223, 127, 173, 347, 149, 349, 307, 0, 127, 173, 137, 137, 139, 139, 139, 179, 257, 263, 313, 313, 223, 419, 347, 149,
    313, 313, 349, 293, 137, 193, 223, 349, 139, 449, 149, 409, 127, 0, 257, 257, 179, 307, 193, 307, 139, 263, 257, 173,
    223, 313, 263, 449, 149, 179, 229, 349, 137, 461, 173, 223, 139, 307, 307, 461, 149, 229, 337, 193, 193, 467, 179, 337,
    223, 307, 313, 293, 359, 223, 397, 313, 149, 347, 173, 229, 229, 349, 307, 461, 257, 307, 127, 337, 179, 257, 179, 313,
    307, 223, 193, 263, 173, 347, 223, 229, 0, 449, 389, 0, 127, 397, 137, 257, 173, 347, 139, 349, 257, 263, 293, 337,
    193, 367, 193, 389, 179, 359, 349, 0, 127, 293, 293, 257, 139, 367, 149, 173, 257, 263, 307, 193, 179, 179, 347, 307,
    0, 409, 307, 293, 137, 313, 313, 397, 139, 419, 179, 193, 337, 0, 223, 137]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check769 : witnessCheck certifiedMask zeroList 769 values769 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window769 (n : ℕ) (hlo : 769 ≤ n) (hhi : n < 1025)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check769 (by omega) hlo (by simpa [values769] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values1025 : List ℕ := [293, 139, 367, 367, 229, 173, 347, 293, 193, 223, 229, 149, 149, 337, 0, 229, 337, 521, 347, 397, 223, 307, 173, 347,
    461, 193, 397, 313, 293, 257, 359, 229, 229, 397, 179, 173, 257, 461, 307, 487, 127, 179, 359, 257, 0, 409, 137, 0,
    263, 263, 139, 337, 179, 359, 0, 193, 127, 223, 337, 257, 137, 229, 193, 229, 139, 263, 257, 461, 223, 547, 149, 449,
    179, 359, 0, 439, 137, 263, 263, 293, 139, 367, 223, 389, 149, 223, 127, 0, 127, 257, 257, 229, 139, 307, 229, 263,
    449, 263, 337, 313, 149, 0, 263, 389, 0, 193, 137, 293, 137, 307, 139, 397, 139, 419, 0, 313, 127, 571, 173, 257,
    257, 307, 223, 337, 0, 263, 419, 293, 367, 577, 149, 359, 149, 347, 229, 223, 137, 461, 293, 307, 139, 229, 359, 449,
    179, 313, 439, 313, 173, 347, 257, 337, 229, 367, 359, 293, 347, 521, 193, 193, 149, 347, 263, 349, 349, 571, 127, 491,
    0, 257, 337, 337, 179, 359, 0, 263, 367, 571, 173, 347, 173, 347, 409, 349, 359, 491, 137, 193, 193, 223, 139, 359,
    179, 359, 349, 229, 337, 521, 0, 337, 193, 367, 263, 389, 461, 293, 487, 571, 173, 347, 149, 349, 409, 577, 359, 521,
    347, 223, 193, 307, 127, 359, 293, 229, 139, 313, 337, 0, 257, 263, 229, 397, 223, 419, 461, 449, 307, 601, 127, 293,
    137, 257, 409, 409, 139, 389, 347, 263, 127, 337, 307, 257, 419, 307, 409, 619]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check1025 : witnessCheck certifiedMask zeroList 1025 values1025 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window1025 (n : ℕ) (hlo : 1025 ≤ n) (hhi : n < 1281)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check1025 (by omega) hlo (by simpa [values1025] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values1281 : List ℕ := [367, 263, 137, 293, 223, 349, 139, 449, 149, 409, 571, 631, 137, 467, 179, 359, 139, 307, 349, 419, 467, 293, 223, 313,
    223, 419, 149, 337, 409, 571, 257, 293, 347, 487, 229, 307, 149, 347, 359, 349, 337, 313, 193, 467, 257, 307, 223, 337,
    179, 359, 461, 313, 223, 397, 337, 449, 173, 347, 229, 349, 257, 461, 467, 487, 229, 337, 449, 461, 179, 359, 547, 313,
    257, 467, 173, 337, 193, 349, 349, 389, 461, 661, 487, 397, 173, 347, 179, 349, 439, 631, 257, 491, 257, 487, 337, 337,
    179, 359, 359, 389, 367, 571, 223, 293, 173, 347, 547, 349, 149, 419, 491, 0, 337, 397, 193, 599, 179, 307, 349, 409,
    257, 521, 0, 313, 193, 367, 263, 389, 389, 419, 307, 601, 223, 0, 419, 397, 223, 409, 359, 449, 467, 0, 313, 487,
    193, 599, 599, 337, 229, 439, 491, 461, 347, 467, 367, 397, 173, 347, 389, 349, 307, 631, 223, 647, 293, 449, 577, 409,
    179, 359, 257, 461, 307, 487, 223, 599, 359, 367, 601, 601, 487, 491, 263, 467, 223, 397, 229, 449, 419, 461, 307, 661,
    293, 647, 449, 467, 193, 409, 389, 389, 257, 491, 313, 487, 223, 467, 647, 397, 571, 631, 347, 521, 263, 0, 307, 487,
    229, 701, 419, 409, 307, 0, 491, 647, 257, 467, 313, 439, 349, 419, 257, 521, 313, 547, 223, 719, 263, 449, 409, 661,
    347, 461, 257, 0, 349, 487, 229, 467, 359, 439, 337, 409, 257, 647, 263, 467]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check1281 : witnessCheck certifiedMask zeroList 1281 values1281 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window1281 (n : ℕ) (hlo : 1281 ≤ n) (hhi : n < 1537)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check1281 (by omega) hlo (by simpa [values1281] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values1537 : List ℕ := [223, 547, 419, 449, 461, 419, 547, 547, 263, 719, 599, 487, 229, 739, 307, 461, 257, 757, 337, 487, 293, 467, 449, 491,
    337, 439, 313, 461, 263, 547, 0, 571, 461, 467, 0, 449, 367, 577, 257, 719, 293, 487, 349, 571, 307, 491, 257, 461,
    307, 547, 263, 701, 389, 467, 367, 601, 313, 491, 263, 577, 313, 601, 359, 719, 491, 631, 571, 487, 257, 719, 599, 491,
    571, 487, 307, 521, 491, 491, 367, 547, 263, 599, 521, 601, 367, 631, 307, 521, 293, 739, 619, 619, 409, 719, 347, 571,
    307, 397, 313, 797, 389, 521, 0, 571, 337, 449, 491, 521, 313, 409, 293, 599, 419, 547, 397, 661, 307, 461, 293, 419,
    409, 619, 389, 467, 347, 571, 307, 547, 313, 647, 719, 577, 349, 547, 337, 701, 467, 571, 307, 439, 293, 797, 461, 487,
    397, 0, 307, 491, 347, 449, 313, 571, 349, 599, 347, 601, 337, 571, 313, 647, 419, 461, 409, 577, 367, 599, 347, 467,
    307, 739, 349, 647, 359, 619, 631, 0, 337, 521, 359, 599, 313, 601, 419, 701, 491, 599, 337, 487, 367, 839, 359, 491,
    409, 661, 367, 0, 347, 631, 337, 619, 349, 647, 491, 547, 547, 619, 337, 857, 389, 859, 349, 631, 389, 647, 701, 661,
    367, 631, 347, 449, 359, 521, 349, 0, 397, 701, 347, 571, 337, 757, 349, 461, 389, 577, 487, 619, 367, 467, 389, 757,
    757, 661, 359, 719, 461, 811, 367, 547, 347, 599, 359, 601, 349, 619, 397, 599]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check1537 : witnessCheck certifiedMask zeroList 1537 values1537 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window1537 (n : ℕ) (hlo : 1537 ≤ n) (hhi : n < 1793)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check1537 (by omega) hlo (by simpa [values1537] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values1793 : List ℕ := [467, 487, 367, 757, 389, 491, 521, 647, 487, 631, 367, 701, 419, 619, 757, 571, 359, 719, 701, 619, 397, 577, 409, 797,
    389, 631, 0, 811, 467, 719, 797, 631, 367, 757, 389, 521, 419, 739, 487, 661, 397, 647, 419, 599, 367, 601, 389, 647,
    491, 719, 397, 397, 439, 797, 389, 661, 439, 811, 367, 881, 521, 547, 397, 409, 367, 797, 461, 757, 487, 739, 397, 491,
    449, 419, 409, 631, 389, 0, 467, 701, 577, 757, 439, 827, 419, 571, 409, 757, 389, 911, 827, 577, 397, 439, 367, 701,
    449, 719, 547, 739, 461, 521, 389, 449, 397, 661, 419, 797, 389, 811, 601, 937, 367, 599, 419, 461, 409, 739, 397, 719,
    461, 467, 811, 0, 397, 827, 461, 547, 367, 631, 521, 0, 467, 619, 367, 757, 419, 827, 389, 739, 547, 487, 409, 887,
    449, 491, 439, 409, 409, 839, 467, 571, 487, 937, 397, 857, 389, 419, 547, 661, 467, 647, 419, 719, 619, 967, 449, 857,
    419, 839, 631, 811, 389, 0, 449, 521, 439, 439, 367, 599, 467, 601, 547, 739, 619, 887, 491, 449, 397, 811, 461, 797,
    719, 937, 397, 991, 409, 797, 419, 461, 487, 547, 439, 389, 887, 467, 571, 991, 439, 911, 467, 397, 409, 937, 857, 701,
    419, 719, 409, 859, 461, 827, 389, 409, 0, 487, 631, 647, 449, 491, 487, 577, 367, 419, 839, 857, 571, 739, 397, 839,
    521, 661, 487, 967, 467, 1019, 461, 887, 367, 571, 487, 857, 461, 439, 937, 577]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check1793 : witnessCheck certifiedMask zeroList 1793 values1793 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window1793 (n : ℕ) (hlo : 1793 ≤ n) (hhi : n < 2049)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check1793 (by omega) hlo (by simpa [values1793] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values2049 : List ℕ := [439, 857, 449, 521, 571, 937, 409, 449, 467, 887, 601, 937, 521, 971, 701, 757, 439, 619, 839, 461, 389, 599, 439, 601,
    491, 467, 419, 839, 487, 547, 571, 887, 521, 911, 601, 967, 389, 599, 467, 601, 601, 619, 449, 719, 461, 487, 619, 859,
    487, 491, 491, 997, 397, 571, 521, 797, 467, 619, 367, 577, 409, 1019, 521, 739, 547, 991, 439, 449, 839, 631, 619, 967,
    467, 1019, 857, 887, 409, 1009, 467, 461, 419, 599, 937, 601, 521, 467, 449, 1019, 859, 967, 571, 1049, 701, 971, 547, 991,
    419, 839, 0, 661, 619, 619, 389, 1049, 491, 487, 547, 1039, 719, 491, 461, 967, 487, 631, 547, 857, 521, 719, 397, 997,
    439, 797, 467, 701, 577, 937, 491, 0, 719, 571, 661, 1009, 367, 1091, 887, 577, 439, 739, 937, 521, 449, 719, 409, 661,
    577, 887, 521, 1009, 547, 601, 601, 827, 827, 911, 571, 757, 367, 599, 599, 601, 619, 739, 419, 839, 461, 547, 577, 619,
    547, 911, 491, 1049, 367, 1069, 577, 701, 389, 619, 967, 631, 461, 857, 647, 701, 571, 997, 521, 1049, 599, 571, 859, 1069,
    397, 719, 0, 577, 571, 1009, 547, 1061, 389, 719, 439, 631, 631, 647, 797, 1019, 367, 661, 571, 887, 647, 739, 601, 601,
    367, 599, 599, 601, 811, 739, 449, 701, 491, 827, 739, 1039, 577, 971, 521, 757, 397, 619, 701, 797, 419, 619, 547, 757,
    409, 719, 647, 461, 601, 631, 461, 1103, 719, 467, 619, 1009, 389, 719, 647, 857]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check2049 : witnessCheck certifiedMask zeroList 2049 values2049 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window2049 (n : ℕ) (hlo : 2049 ≤ n) (hhi : n < 2305)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check2049 (by omega) hlo (by simpa [values2049] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values2305 : List ℕ := [367, 859, 467, 701, 389, 647, 631, 571, 571, 647, 599, 719, 367, 487, 601, 797, 599, 491, 631, 661, 397, 719, 1049, 661,
    571, 859, 367, 461, 521, 811, 571, 739, 739, 467, 701, 599, 367, 601, 647, 857, 449, 739, 487, 397, 389, 827, 599, 521,
    631, 757, 367, 1049, 0, 487, 739, 409, 389, 491, 647, 701, 397, 0, 1009, 701, 419, 419, 661, 631, 601, 887, 389, 1069,
    397, 547, 571, 797, 467, 719, 661, 937, 389, 719, 1019, 647, 409, 439, 397, 521, 461, 797, 601, 0, 367, 827, 389, 449,
    367, 571, 971, 797, 467, 739, 1009, 577, 419, 827, 647, 461, 661, 967, 397, 719, 647, 467, 811, 757, 419, 839, 881, 757,
    409, 409, 1009, 857, 449, 599, 367, 601, 571, 827, 419, 419, 859, 487, 409, 857, 389, 491, 991, 997, 389, 839, 647, 577,
    439, 619, 701, 881, 461, 757, 631, 439, 397, 887, 419, 719, 397, 631, 701, 797, 467, 449, 547, 937, 449, 599, 701, 521,
    937, 811, 367, 1103, 719, 461, 811, 739, 409, 911, 911, 467, 409, 1039, 647, 881, 521, 619, 397, 661, 461, 797, 449, 1009,
    487, 547, 439, 1193, 419, 631, 811, 487, 419, 839, 719, 491, 601, 1039, 757, 449, 491, 991, 409, 1069, 467, 647, 389, 857,
    937, 571, 757, 461, 701, 859, 577, 577, 461, 467, 467, 661, 757, 937, 397, 839, 839, 521, 739, 1009, 439, 971, 461, 881,
    439, 409, 739, 881, 1091, 487, 0, 601, 491, 491, 467, 419, 487, 937, 409, 1187]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check2305 : witnessCheck certifiedMask zeroList 2305 values2305 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window2305 (n : ℕ) (hlo : 2305 ≤ n) (hhi : n < 2561)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check2305 (by omega) hlo (by simpa [values2305] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem positivebatch00_sound (n : ℕ) (hlo : 1 ≤ n) (hhi : n < 2561)
    (hn : n ∉ listed) : a n ≠ 0 := by
  by_cases h257 : n < 257
  · exact window1 n (by omega) (by omega) hn
  by_cases h513 : n < 513
  · exact window257 n (by omega) (by omega) hn
  by_cases h769 : n < 769
  · exact window513 n (by omega) (by omega) hn
  by_cases h1025 : n < 1025
  · exact window769 n (by omega) (by omega) hn
  by_cases h1281 : n < 1281
  · exact window1025 n (by omega) (by omega) hn
  by_cases h1537 : n < 1537
  · exact window1281 n (by omega) (by omega) hn
  by_cases h1793 : n < 1793
  · exact window1537 n (by omega) (by omega) hn
  by_cases h2049 : n < 2049
  · exact window1793 n (by omega) (by omega) hn
  by_cases h2305 : n < 2305
  · exact window2049 n (by omega) (by omega) hn
  exact window2305 n (by omega) (by omega) hn


end A278341Finite

namespace A278341Finite

open OMA.S_oeis_a278341


set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values2561 : List ℕ := [449, 991, 757, 547, 367, 1193, 0, 827, 631, 619, 487, 701, 521, 911, 439, 439, 859, 881, 419, 839, 487, 631, 757, 521,
    461, 449, 1069, 571, 461, 719, 719, 971, 811, 577, 449, 599, 467, 461, 859, 859, 467, 1019, 491, 467, 367, 1009, 0, 911,
    389, 547, 619, 661, 521, 1091, 839, 599, 547, 601, 439, 1049, 827, 881, 1117, 487, 397, 1019, 0, 491, 571, 967, 467, 1049,
    797, 571, 631, 619, 487, 971, 449, 577, 487, 811, 797, 647, 491, 1039, 0, 631, 389, 827, 827, 701, 967, 991, 797, 1049,
    1019, 521, 1069, 997, 419, 599, 461, 601, 397, 1069, 647, 797, 419, 719, 487, 1009, 571, 1091, 467, 1009, 547, 661, 491, 857,
    857, 619, 811, 547, 367, 1019, 839, 857, 409, 739, 547, 449, 701, 631, 661, 409, 797, 701, 881, 1103, 439, 1039, 827, 461,
    521, 419, 757, 571, 419, 467, 797, 881, 571, 577, 487, 719, 797, 701, 1009, 1123, 449, 719, 491, 661, 571, 439, 839, 857,
    389, 487, 367, 991, 601, 491, 491, 449, 367, 601, 521, 839, 647, 739, 0, 991, 397, 1049, 797, 461, 439, 997, 367, 881,
    461, 467, 937, 619, 467, 857, 881, 757, 547, 811, 571, 521, 467, 1069, 859, 631, 409, 1103, 827, 1019, 601, 487, 389, 1193,
    827, 491, 439, 1039, 389, 719, 521, 647, 601, 1123, 797, 887, 419, 547, 397, 1039, 461, 797, 389, 449, 367, 661, 449, 797,
    839, 739, 1171, 811, 467, 719, 827, 461, 571, 859, 397, 911, 491, 467, 409, 1153]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check2561 : witnessCheck certifiedMask zeroList 2561 values2561 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window2561 (n : ℕ) (hlo : 2561 ≤ n) (hhi : n < 2817)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check2561 (by omega) hlo (by simpa [values2561] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values2817 : List ℕ := [577, 911, 599, 577, 367, 991, 461, 827, 647, 739, 1153, 811, 439, 827, 419, 839, 631, 487, 409, 839, 857, 491, 571, 1009,
    389, 599, 887, 601, 487, 0, 547, 491, 449, 857, 577, 859, 491, 857, 419, 719, 397, 571, 619, 797, 599, 619, 991, 577,
    389, 839, 857, 521, 601, 1039, 367, 971, 461, 631, 439, 739, 647, 521, 881, 887, 397, 661, 491, 797, 467, 599, 757, 601,
    491, 647, 449, 991, 661, 547, 439, 1373, 887, 811, 601, 1069, 419, 839, 0, 547, 409, 619, 577, 881, 719, 1009, 859, 1171,
    521, 827, 389, 1009, 547, 571, 461, 857, 1091, 701, 937, 577, 419, 839, 467, 571, 631, 937, 397, 1061, 491, 577, 619, 1153,
    467, 911, 461, 719, 439, 991, 521, 701, 827, 599, 1123, 601, 461, 887, 467, 1019, 967, 937, 367, 599, 647, 601, 631, 739,
    449, 719, 1103, 827, 439, 619, 487, 881, 719, 967, 487, 1039, 571, 887, 419, 619, 367, 631, 491, 1373, 599, 739, 967, 967,
    449, 0, 1193, 631, 661, 997, 487, 1091, 521, 647, 547, 859, 467, 911, 389, 757, 487, 1009, 631, 647, 857, 719, 1153, 661,
    461, 1103, 887, 1009, 571, 997, 397, 1019, 1103, 661, 661, 1069, 367, 1019, 701, 887, 577, 739, 547, 647, 599, 967, 991, 811,
    601, 971, 449, 1009, 397, 661, 409, 797, 797, 661, 571, 757, 491, 1019, 647, 701, 571, 1117, 839, 1049, 881, 811, 577, 1039,
    967, 701, 419, 839, 409, 1069, 661, 1061, 389, 719, 937, 1117, 491, 827, 467, 1009]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check2817 : witnessCheck certifiedMask zeroList 2817 values2817 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window2817 (n : ℕ) (hlo : 2817 ≤ n) (hhi : n < 3073)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check2817 (by omega) hlo (by simpa [values2817] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values3073 : List ℕ := [601, 937, 571, 719, 647, 701, 1009, 859, 367, 701, 461, 797, 631, 739, 547, 1061, 1049, 1307, 367, 1471, 571, 1091, 467, 719,
    547, 811, 439, 719, 719, 859, 601, 757, 409, 1019, 1019, 887, 601, 1117, 367, 1049, 911, 757, 367, 739, 647, 1091, 449, 739,
    439, 1171, 521, 881, 389, 839, 967, 967, 521, 887, 599, 911, 631, 757, 389, 1049, 1049, 757, 571, 1123, 397, 1061, 461, 797,
    571, 859, 577, 1061, 599, 1069, 397, 991, 601, 797, 389, 1019, 547, 811, 389, 719, 857, 1291, 631, 1171, 409, 1103, 1049, 811,
    571, 1009, 397, 1091, 1091, 797, 367, 1039, 467, 797, 521, 739, 547, 811, 1061, 827, 419, 839, 997, 811, 409, 1103, 599, 811,
    661, 1531, 409, 839, 1103, 757, 409, 1039, 599, 1049, 491, 827, 571, 859, 1069, 827, 419, 839, 757, 991, 631, 857, 419, 839,
    487, 997, 389, 839, 467, 1061, 571, 937, 439, 449, 647, 857, 571, 859, 547, 1019, 701, 857, 397, 859, 827, 461, 1061, 859,
    577, 1291, 811, 467, 449, 1583, 547, 1117, 439, 1187, 827, 811, 1117, 967, 439, 1103, 797, 881, 409, 1039, 487, 881, 521, 487,
    601, 0, 757, 491, 449, 1049, 1039, 1531, 571, 1061, 449, 1123, 1153, 991, 419, 839, 467, 911, 601, 937, 521, 1049, 647, 911,
    601, 1069, 467, 911, 461, 937, 571, 1009, 647, 521, 461, 859, 619, 1171, 461, 1061, 467, 1019, 547, 937, 701, 1307, 467, 1069,
    1171, 937, 467, 1103, 827, 937, 439, 1009, 487, 881, 1103, 547, 619, 1039, 0, 887]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check3073 : witnessCheck certifiedMask zeroList 3073 values3073 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window3073 (n : ℕ) (hlo : 3073 ≤ n) (hhi : n < 3329)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check3073 (by omega) hlo (by simpa [values3073] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values3329 : List ℕ := [491, 1019, 487, 1171, 601, 1091, 599, 1049, 547, 967, 449, 1103, 839, 971, 631, 967, 487, 1103, 797, 571, 631, 1039, 487, 911,
    491, 577, 487, 1009, 647, 1487, 491, 1049, 937, 991, 461, 1667, 1187, 1009, 577, 991, 619, 1307, 719, 991, 0, 997, 467, 599,
    797, 601, 571, 1009, 547, 839, 881, 1171, 571, 1009, 1117, 1307, 521, 1009, 577, 1171, 631, 1307, 701, 619, 577, 1237, 521, 857,
    467, 859, 661, 937, 547, 1049, 827, 631, 661, 1039, 599, 971, 521, 1103, 487, 1039, 797, 1061, 521, 1039, 439, 1291, 491, 647,
    647, 1049, 1117, 1117, 571, 887, 647, 991, 1123, 967, 599, 1193, 827, 661, 601, 1069, 449, 1061, 911, 1291, 601, 1069, 647, 1091,
    491, 1009, 547, 1291, 571, 911, 647, 1523, 937, 991, 619, 1019, 839, 1091, 1291, 997, 461, 0, 857, 1091, 991, 1123, 547, 1091,
    971, 1103, 547, 1009, 467, 701, 0, 937, 619, 1171, 521, 1103, 599, 1019, 367, 1117, 571, 1049, 1187, 739, 811, 1117, 739, 719,
    857, 1117, 571, 1123, 577, 1061, 881, 1123, 631, 1039, 647, 1607, 521, 757, 367, 1291, 571, 971, 647, 739, 487, 1171, 571, 1307,
    1487, 1571, 571, 1153, 491, 1373, 797, 1061, 811, 1153, 389, 1091, 701, 757, 547, 1069, 647, 1667, 701, 997, 739, 1171, 661, 1103,
    599, 1123, 397, 1171, 601, 797, 1307, 1009, 991, 1621, 389, 419, 887, 1091, 601, 1009, 547, 1019, 701, 811, 571, 1783, 1187, 1187,
    599, 1019, 397, 1621, 601, 797, 599, 439, 577, 1291, 599, 827, 647, 1039, 571, 1117]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check3329 : witnessCheck certifiedMask zeroList 3329 values3329 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window3329 (n : ℕ) (hlo : 3329 ≤ n) (hhi : n < 3585)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check3329 (by omega) hlo (by simpa [values3329] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values3585 : List ℕ := [521, 449, 797, 811, 859, 1039, 419, 839, 521, 1153, 409, 1663, 797, 461, 719, 1049, 757, 1291, 991, 467, 647, 1783, 1117, 1237,
    571, 857, 797, 859, 1153, 1237, 419, 839, 1523, 1237, 619, 1069, 577, 911, 701, 487, 601, 1153, 577, 491, 839, 1697, 439, 1471,
    461, 857, 1019, 859, 547, 1171, 599, 887, 647, 1091, 601, 1171, 467, 1103, 827, 937, 811, 859, 449, 1571, 911, 1103, 439, 1663,
    797, 521, 719, 1117, 619, 1291, 881, 887, 599, 1123, 757, 1117, 439, 1583, 599, 881, 1291, 1123, 449, 1523, 1103, 887, 619, 1663,
    719, 971, 971, 547, 487, 1753, 467, 911, 449, 937, 739, 1471, 491, 1607, 839, 1153, 577, 991, 461, 1487, 1019, 911, 631, 997,
    577, 449, 857, 571, 811, 1237, 467, 1091, 461, 577, 547, 1009, 647, 461, 1049, 967, 739, 1171, 911, 467, 467, 1019, 487, 937,
    631, 1019, 797, 1291, 1123, 1447, 491, 599, 1103, 601, 1471, 1447, 599, 1871, 1061, 487, 601, 1039, 797, 491, 521, 997, 487, 1531,
    521, 1373, 797, 619, 757, 967, 491, 1049, 647, 971, 571, 1291, 487, 1523, 647, 631, 1123, 1753, 739, 1019, 491, 997, 577, 1069,
    857, 521, 701, 1069, 619, 991, 701, 647, 719, 1009, 1663, 997, 619, 887, 827, 1039, 1153, 1447, 521, 1019, 1583, 661, 859, 1009,
    449, 1049, 1091, 547, 547, 1039, 757, 1187, 521, 1019, 0, 1009, 631, 911, 719, 1039, 997, 1447, 521, 1583, 1019, 1019, 601, 1117,
    461, 1049, 1103, 571, 1123, 1039, 797, 0, 521, 577, 739, 1069, 467, 701, 839, 937]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check3585 : witnessCheck certifiedMask zeroList 3585 values3585 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window3585 (n : ℕ) (hlo : 3585 ≤ n) (hhi : n < 3841)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check3585 (by omega) hlo (by simpa [values3585] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values3841 : List ℕ := [967, 1039, 701, 1091, 521, 1069, 547, 1471, 571, 1307, 857, 1049, 571, 967, 739, 599, 1193, 601, 619, 1069, 487, 1019, 1061, 1061,
    577, 1933, 827, 1091, 491, 967, 367, 1069, 661, 971, 701, 619, 487, 991, 719, 1103, 797, 1039, 631, 997, 491, 1823, 797, 631,
    991, 1123, 757, 1049, 881, 757, 571, 1009, 547, 1187, 839, 997, 739, 1531, 911, 647, 599, 1019, 577, 1117, 571, 1487, 719, 1009,
    601, 1123, 389, 1373, 1193, 661, 571, 1117, 577, 1019, 881, 1171, 1009, 1039, 857, 1307, 521, 1153, 397, 1621, 571, 797, 857, 1049,
    547, 1171, 859, 1187, 797, 1039, 661, 1153, 521, 1103, 827, 811, 619, 1663, 599, 1049, 701, 1187, 409, 1069, 577, 701, 911, 1117,
    859, 1171, 1171, 827, 599, 1123, 1753, 1597, 601, 1193, 797, 1069, 631, 1171, 419, 719, 1583, 1091, 601, 0, 547, 1901, 881, 1193,
    571, 1993, 757, 1607, 599, 1103, 367, 1621, 601, 857, 887, 739, 547, 1291, 811, 1997, 599, 1291, 811, 1117, 601, 1103, 857, 1697,
    991, 1123, 827, 1571, 1091, 757, 439, 0, 797, 881, 419, 839, 739, 1471, 701, 887, 827, 1123, 937, 1237, 571, 1187, 827, 1871,
    661, 1663, 389, 1193, 1103, 857, 631, 859, 577, 839, 911, 1291, 571, 1753, 647, 911, 839, 1583, 397, 1741, 631, 797, 839, 1153,
    577, 1171, 439, 857, 647, 859, 811, 1597, 631, 1523, 797, 811, 991, 1597, 467, 0, 881, 937, 409, 1783, 827, 1697, 449, 1193,
    439, 1291, 1091, 827, 599, 1663, 937, 1621, 601, 887, 857, 911, 0, 1291, 419, 839]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check3841 : witnessCheck certifiedMask zeroList 3841 values3841 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window3841 (n : ℕ) (hlo : 3841 ≤ n) (hhi : n < 4097)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check3841 (by omega) hlo (by simpa [values3841] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values4097 : List ℕ := [647, 1307, 661, 1753, 449, 1019, 461, 967, 601, 1039, 1103, 971, 521, 1307, 487, 1741, 661, 857, 467, 859, 937, 937, 491, 1697,
    827, 1039, 1531, 1237, 461, 1373, 827, 991, 1153, 1663, 887, 1049, 881, 997, 439, 1069, 467, 881, 881, 937, 619, 1831, 881, 887,
    719, 1009, 967, 967, 631, 1307, 839, 971, 1123, 1447, 449, 1019, 1103, 1091, 859, 1783, 547, 2081, 491, 1373, 631, 1663, 937, 911,
    701, 967, 967, 991, 811, 971, 1019, 1039, 487, 997, 461, 1823, 647, 1471, 1663, 1117, 491, 1049, 857, 1831, 739, 1009, 467, 1571,
    701, 937, 991, 1009, 647, 1061, 911, 997, 1069, 1831, 881, 1583, 701, 1019, 997, 1741, 571, 1307, 1307, 1009, 1153, 1447, 719, 1373,
    857, 1597, 991, 1039, 577, 1019, 521, 967, 571, 1039, 967, 971, 521, 1049, 487, 0, 1103, 1523, 881, 1049, 577, 1171, 491, 1103,
    719, 1039, 811, 1741, 521, 1823, 887, 991, 1123, 1069, 937, 1049, 971, 997, 739, 1069, 857, 1901, 1019, 1123, 859, 1471, 911, 1061,
    599, 1009, 757, 2131, 601, 1187, 1667, 1069, 1123, 1471, 547, 1019, 887, 1091, 571, 1933, 547, 1571, 1061, 1103, 601, 1783, 997, 1667,
    701, 1103, 577, 1741, 991, 1091, 911, 1039, 547, 1117, 521, 1523, 797, 2081, 1153, 1117, 619, 1049, 1187, 1171, 1123, 1123, 967, 1871,
    881, 1471, 937, 0, 757, 1061, 971, 1117, 619, 1531, 571, 1187, 719, 1069, 1123, 1621, 571, 1193, 1019, 1621, 811, 1153, 577, 1583,
    1103, 1571, 601, 1153, 577, 1901, 1061, 1871, 571, 0, 797, 1091, 1019, 1447, 547, 1171]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check4097 : witnessCheck certifiedMask zeroList 4097 values4097 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window4097 (n : ℕ) (hlo : 4097 ≤ n) (hhi : n < 4353)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check4097 (by omega) hlo (by simpa [values4097] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values4353 : List ℕ := [991, 1997, 1307, 1153, 577, 1171, 991, 1103, 647, 1571, 991, 1597, 739, 1523, 1103, 1187, 1153, 1663, 797, 0, 911, 1117, 619, 0,
    647, 1667, 599, 1123, 739, 1831, 601, 1607, 599, 1583, 1117, 1597, 601, 1187, 1049, 1951, 1153, 2017, 887, 1193, 797, 1607, 571, 1597,
    599, 0, 1091, 1697, 601, 1933, 827, 1697, 971, 1153, 577, 1621, 811, 1571, 971, 1663, 757, 1237, 619, 1667, 827, 1871, 991, 1237,
    619, 1523, 1103, 1171, 859, 1663, 647, 0, 1061, 1531, 997, 1933, 797, 1997, 881, 1237, 619, 2131, 631, 1187, 827, 2153, 1117, 1741,
    631, 1193, 887, 1741, 1291, 1663, 599, 1373, 827, 1571, 601, 1753, 997, 2081, 1697, 1621, 631, 1663, 857, 2027, 701, 1583, 859, 1291,
    881, 1571, 647, 1933, 967, 1291, 1019, 2237, 647, 0, 1123, 1597, 701, 1583, 1373, 1307, 1123, 1783, 857, 1871, 971, 1237, 619, 1993,
    647, 1907, 911, 1597, 1039, 1951, 661, 2063, 719, 1663, 1993, 1621, 661, 1307, 1019, 2131, 1471, 1447, 881, 0, 857, 1741, 631, 1753,
    719, 1901, 1193, 1621, 661, 1153, 887, 1907, 881, 1447, 1741, 1741, 911, 1823, 1187, 1783, 997, 1471, 701, 1697, 827, 1831, 1153, 1171,
    739, 2003, 1193, 1291, 1153, 1663, 647, 0, 881, 1373, 967, 1753, 827, 1307, 1091, 1187, 739, 1291, 971, 1307, 647, 1193, 1597, 2017,
    1009, 1487, 1049, 1951, 661, 1783, 719, 1373, 887, 1307, 661, 2287, 757, 1871, 701, 1447, 937, 1783, 1103, 1997, 701, 1523, 1117, 2221,
    661, 2003, 1061, 1753, 757, 1531, 911, 1697, 857, 2161, 991, 2131, 701, 1523, 1193, 1471]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check4353 : witnessCheck certifiedMask zeroList 4353 values4353 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window4353 (n : ℕ) (hlo : 4353 ≤ n) (hhi : n < 4609)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check4353 (by omega) hlo (by simpa [values4353] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values4609 : List ℕ := [1009, 1237, 967, 1901, 911, 1531, 739, 1117, 857, 1907, 719, 2153, 859, 1123, 1091, 1373, 719, 1783, 937, 1447, 1019, 1373, 1307, 2081,
    1531, 1447, 1171, 2213, 1487, 1571, 1009, 1753, 719, 0, 1523, 1373, 967, 0, 1103, 1871, 881, 1447, 757, 1153, 701, 1571, 1091, 1753,
    1117, 1471, 701, 1523, 797, 1871, 1153, 1291, 739, 1583, 1187, 1487, 1039, 1171, 997, 2081, 701, 1471, 1117, 0, 797, 1901, 1103, 1307,
    739, 2131, 1153, 1907, 1091, 1187, 967, 1621, 719, 1487, 0, 1193, 991, 2017, 719, 2153, 1193, 1447, 1039, 1933, 757, 2081, 2063, 1447,
    811, 1123, 1117, 1571, 719, 1523, 967, 1531, 1061, 1871, 1019, 2213, 757, 1447, 971, 1583, 827, 1471, 1171, 1933, 911, 1523, 1487, 1471,
    739, 1663, 797, 0, 971, 1531, 739, 1153, 827, 1487, 1373, 2063, 1951, 1471, 1061, 1487, 839, 1373, 997, 2371, 739, 1667, 1187, 1571,
    1783, 1171, 1039, 2003, 1103, 1487, 811, 1993, 839, 2381, 1193, 1583, 757, 2293, 1193, 1307, 1823, 1187, 757, 2221, 991, 1523, 797, 1193,
    937, 1597, 1153, 1523, 797, 1531, 1171, 1597, 757, 1583, 1523, 1531, 1039, 1291, 827, 2081, 1901, 1523, 1009, 1993, 797, 2087, 1061, 1597,
    859, 1531, 811, 1667, 1019, 1307, 0, 1621, 811, 1607, 1607, 2221, 1471, 2137, 839, 2063, 1823, 2027, 1291, 1237, 967, 1571, 1907, 1621,
    811, 1117, 1103, 1571, 881, 2027, 1039, 1123, 1061, 1373, 827, 1753, 967, 1951, 1571, 1583, 827, 1571, 1471, 1471, 797, 2003, 1187, 1597,
    1069, 1663, 797, 1193, 1193, 1583, 859, 0, 827, 1607, 839, 1487, 1009, 1153, 1583, 1607]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check4609 : witnessCheck certifiedMask zeroList 4609 values4609 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window4609 (n : ℕ) (hlo : 4609 ≤ n) (hhi : n < 4865)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check4609 (by omega) hlo (by simpa [values4609] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values4865 : List ℕ := [797, 1663, 1123, 1597, 991, 1667, 1901, 1373, 811, 1291, 1049, 2243, 1187, 1607, 811, 1171, 839, 2441, 1103, 1697, 991, 0, 1447, 1667,
    911, 1307, 1069, 1621, 811, 1193, 857, 1187, 997, 1831, 839, 1697, 857, 1193, 2221, 1531, 827, 1823, 1307, 1447, 1621, 0, 827, 1523,
    1061, 1663, 1069, 1597, 857, 1667, 1583, 1531, 859, 1741, 1123, 1667, 827, 1607, 1153, 1741, 839, 2027, 1667, 1471, 1171, 1663, 839, 0,
    1193, 1237, 859, 1621, 937, 0, 881, 1571, 1117, 1237, 1237, 1487, 839, 1291, 1951, 2161, 1123, 1697, 887, 1373, 937, 0, 911, 1571,
    887, 1741, 1171, 1783, 857, 1307, 1373, 1697, 859, 1471, 857, 1583, 1091, 1753, 859, 2473, 887, 2357, 1523, 1607, 1039, 1663, 881, 1523,
    857, 1487, 1117, 2221, 859, 1907, 1307, 1291, 1663, 1621, 887, 1607, 1103, 1741, 1123, 1291, 967, 2381, 911, 1753, 1291, 2503, 1187, 1307,
    911, 1621, 937, 1741, 881, 2237, 1697, 1307, 967, 1831, 881, 2243, 2027, 1523, 1123, 1753, 887, 1823, 2213, 2237, 1471, 1447, 887, 1373,
    881, 1783, 1831, 1663, 1117, 1901, 1373, 1667, 1069, 1471, 911, 1583, 887, 2243, 1447, 2161, 991, 0, 1187, 1663, 1171, 1471, 937, 1667,
    1373, 1487, 1153, 1741, 937, 2441, 1193, 1997, 991, 0, 1583, 1607, 1091, 1487, 967, 1753, 911, 1373, 1571, 1993, 937, 2287, 911, 1823,
    1187, 1373, 1153, 2017, 1009, 1697, 1307, 1831, 1123, 2287, 1697, 1871, 911, 1523, 937, 1597, 1153, 1607, 1583, 2017, 1009, 1531, 1373, 1901,
    1019, 1447, 1237, 2221, 1103, 1907, 1487, 1621, 1621, 1531, 967, 2213, 1307, 2441, 991, 1621]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check4865 : witnessCheck certifiedMask zeroList 4865 values4865 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window4865 (n : ℕ) (hlo : 4865 ≤ n) (hhi : n < 5121)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check4865 (by omega) hlo (by simpa [values4865] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem positivebatch01_sound (n : ℕ) (hlo : 2561 ≤ n) (hhi : n < 5121)
    (hn : n ∉ listed) : a n ≠ 0 := by
  by_cases h2817 : n < 2817
  · exact window2561 n (by omega) (by omega) hn
  by_cases h3073 : n < 3073
  · exact window2817 n (by omega) (by omega) hn
  by_cases h3329 : n < 3329
  · exact window3073 n (by omega) (by omega) hn
  by_cases h3585 : n < 3585
  · exact window3329 n (by omega) (by omega) hn
  by_cases h3841 : n < 3841
  · exact window3585 n (by omega) (by omega) hn
  by_cases h4097 : n < 4097
  · exact window3841 n (by omega) (by omega) hn
  by_cases h4353 : n < 4353
  · exact window4097 n (by omega) (by omega) hn
  by_cases h4609 : n < 4609
  · exact window4353 n (by omega) (by omega) hn
  by_cases h4865 : n < 4865
  · exact window4609 n (by omega) (by omega) hn
  exact window4865 n (by omega) (by omega) hn


end A278341Finite

namespace A278341Finite

open OMA.S_oeis_a278341


set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values5121 : List ℕ := [967, 1871, 971, 1663, 937, 1753, 1187, 1667, 971, 1471, 937, 1951, 1123, 1997, 1487, 1933, 967, 1951, 1193, 2003, 1187, 1571, 1531, 2377,
    937, 1487, 1607, 1447, 1123, 1831, 1187, 1901, 1193, 1571, 967, 1447, 1307, 1667, 1571, 2357, 1039, 1663, 971, 1907, 1049, 1583, 0, 1597,
    991, 2087, 2027, 1471, 1291, 1993, 997, 2423, 1187, 1607, 1471, 1471, 997, 1523, 1523, 1933, 967, 1753, 1373, 1487, 1061, 1531, 967, 1621,
    971, 2441, 1487, 1487, 997, 2017, 971, 1997, 2081, 1741, 991, 1621, 967, 2003, 1523, 1951, 1153, 2503, 1487, 1823, 971, 1753, 997, 1783,
    1187, 1997, 1019, 1831, 1009, 1951, 1531, 1523, 1019, 1907, 1237, 2161, 1171, 1571, 1607, 1523, 991, 1663, 1049, 2153, 2213, 1667, 991, 1531,
    1019, 1583, 1823, 1753, 997, 1663, 1307, 1997, 1091, 1667, 997, 1753, 991, 1997, 2423, 1597, 1597, 2371, 1019, 1871, 1187, 2081, 1783, 1831,
    997, 1607, 1487, 1697, 1009, 1951, 1447, 1571, 1103, 1783, 1009, 2473, 1187, 2027, 1049, 1571, 1039, 1783, 1523, 1583, 1049, 1193, 2293, 2017,
    1009, 1901, 1307, 1583, 1291, 2503, 1019, 1907, 1373, 1597, 1039, 0, 1049, 2081, 1061, 1871, 1531, 1597, 1783, 1607, 1019, 2243, 2131, 1741,
    1123, 1823, 2081, 1607, 1117, 2131, 1049, 2063, 1307, 1621, 1471, 1741, 1061, 1667, 1583, 2441, 1039, 1237, 1487, 1871, 1523, 1901, 1039, 1753,
    1373, 2081, 1523, 1907, 1069, 2161, 1061, 2087, 1487, 2027, 1597, 2161, 1039, 2213, 1487, 2081, 1663, 1783, 1049, 1697, 1523, 2087, 1069, 2293,
    1237, 1871, 1091, 1663, 1471, 1783, 1307, 1667, 1049, 1871, 1117, 1663, 1061, 2153, 1607, 1667]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check5121 : witnessCheck certifiedMask zeroList 5121 values5121 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window5121 (n : ℕ) (hlo : 5121 ≤ n) (hhi : n < 5377)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check5121 (by omega) hlo (by simpa [values5121] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values5377 : List ℕ := [1237, 2311, 1061, 2243, 1307, 1993, 1123, 1291, 1091, 1997, 1103, 2131, 1069, 2017, 1307, 1901, 1061, 1823, 1069, 1753, 1447, 1697, 1823, 1307,
    2287, 1831, 1091, 2153, 1307, 1697, 1597, 2137, 1069, 2153, 1697, 1753, 1663, 1831, 1117, 2027, 1307, 2161, 1531, 0, 1117, 2711, 1373, 1933,
    1171, 1783, 1103, 0, 1571, 1997, 1597, 1933, 1091, 2213, 1571, 2003, 1117, 2371, 1091, 2237, 1187, 1741, 1153, 2377, 1447, 2243, 1487, 2311,
    1123, 1741, 1607, 2063, 1091, 1753, 1117, 2137, 1103, 1997, 1583, 2027, 2137, 1753, 1103, 2003, 1667, 1373, 1123, 2287, 1193, 2081, 1667, 1901,
    1783, 1831, 1697, 2087, 1103, 1907, 1171, 2161, 1597, 1823, 1871, 1783, 1117, 0, 1153, 1997, 1571, 1831, 1117, 1783, 1153, 2003, 1667, 1997,
    1123, 2311, 1373, 2243, 1307, 2003, 1123, 1933, 1117, 2423, 1607, 2017, 1153, 2137, 1187, 1523, 1373, 1871, 1447, 1933, 1123, 2027, 1523, 1531,
    2017, 1951, 1171, 1823, 1103, 2027, 1153, 2347, 1171, 1871, 1697, 1823, 1471, 1951, 1531, 2633, 1373, 2287, 1663, 1447, 1237, 2081, 1583, 1901,
    1171, 1123, 1583, 2087, 1373, 1907, 1597, 2371, 1117, 2063, 1187, 2237, 1153, 2287, 1783, 1571, 1187, 2063, 1153, 1471, 1123, 1907, 1193, 1997,
    1663, 2137, 1447, 1583, 1193, 2003, 1471, 1153, 1153, 2087, 1103, 1487, 2137, 2311, 1571, 2381, 1607, 1597, 1753, 2017, 1193, 1871, 1607, 1933,
    1171, 1171, 1103, 1607, 1523, 2027, 1171, 2017, 1447, 1901, 2003, 2347, 1447, 2287, 1117, 1907, 1571, 1187, 1237, 2293, 1171, 2153, 1571, 1193,
    1597, 2347, 1123, 1901, 1667, 2131, 1117, 1531, 1153, 1907, 1667, 2137, 1783, 2131, 1187, 2243]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check5377 : witnessCheck certifiedMask zeroList 5377 values5377 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window5377 (n : ℕ) (hlo : 5377 ≤ n) (hhi : n < 5633)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check5377 (by omega) hlo (by simpa [values5377] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values5633 : List ℕ := [1373, 1933, 1123, 1993, 1193, 2381, 1103, 1997, 2017, 1933, 1193, 2153, 1187, 2003, 1447, 2377, 1291, 1871, 1487, 1663, 1471, 2221, 1237, 1667,
    1193, 2087, 1753, 1237, 1171, 2003, 1823, 1571, 1291, 2293, 1103, 1187, 1583, 1951, 1447, 1753, 1663, 1193, 1871, 1583, 1237, 2791, 1123, 1901,
    1307, 2221, 1531, 2311, 1447, 1697, 1607, 2467, 1831, 1597, 1667, 2441, 1187, 1993, 1117, 2377, 1103, 1997, 2381, 1607, 2017, 1783, 1663, 2003,
    1103, 1997, 1123, 2137, 1471, 1907, 1667, 1933, 2311, 1291, 1171, 1997, 1583, 1237, 1291, 2137, 1907, 2003, 1523, 2081, 1117, 2017, 1487, 2027,
    2381, 1307, 1171, 2161, 1117, 2243, 1871, 1933, 1123, 2467, 1153, 2081, 1487, 1753, 1753, 2161, 1123, 2027, 1187, 2287, 1663, 1831, 1307, 1871,
    1523, 1951, 2347, 1663, 1523, 2621, 1193, 1667, 2137, 2131, 1187, 2063, 1487, 2377, 1153, 2137, 1291, 2381, 1697, 1291, 1531, 2131, 1171, 1997,
    1103, 2287, 1783, 2137, 1447, 1901, 1823, 2153, 1291, 2287, 1583, 1307, 1103, 1697, 2371, 2161, 1237, 2543, 1307, 1373, 1153, 2467, 1523, 1997,
    1307, 2311, 1171, 2161, 1117, 2003, 1187, 2237, 1783, 2311, 1907, 1823, 1373, 1933, 1531, 1663, 1117, 2357, 1193, 1667, 2467, 2503, 1523, 2621,
    1997, 1907, 1597, 2137, 1123, 2027, 1907, 1951, 1171, 1741, 1187, 2633, 1103, 2137, 1291, 2131, 1171, 2063, 1583, 2153, 1471, 1753, 1193, 2357,
    1103, 1697, 0, 1933, 1291, 1373, 2423, 2137, 1993, 2287, 1741, 1871, 1487, 2153, 1237, 2221, 1103, 2063, 1697, 2237, 1663, 1447, 1307, 2153,
    1187, 1993, 1621, 1783, 1117, 1997, 1871, 2161, 2137, 2311, 1373, 2003, 1193, 2243, 1753, 2707]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check5633 : witnessCheck certifiedMask zeroList 5633 values5633 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window5633 (n : ℕ) (hlo : 5633 ≤ n) (hhi : n < 5889)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check5633 (by omega) hlo (by simpa [values5633] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values5889 : List ℕ := [1123, 1901, 1607, 2503, 1117, 1471, 1571, 1907, 1103, 2017, 1831, 2467, 1291, 2243, 1871, 2213, 1123, 1753, 1103, 2027, 1571, 1487, 0, 1993,
    1171, 2213, 1103, 1823, 1663, 2287, 1571, 1997, 1607, 1933, 1741, 1831, 1103, 2003, 1373, 1447, 1753, 2221, 2347, 2153, 1307, 2131, 1117, 1783,
    1123, 2237, 1823, 1951, 2017, 2311, 1117, 2063, 1187, 1523, 1123, 2377, 1153, 2027, 1907, 1471, 1117, 1531, 1123, 2153, 1187, 2467, 1663, 2377,
    1447, 2081, 1871, 1871, 1123, 2467, 1373, 1487, 1193, 2311, 1291, 2473, 1171, 2753, 1907, 1823, 1447, 2287, 1753, 2591, 1607, 1993, 1951, 1831,
    1103, 1997, 1307, 2287, 1783, 2347, 1607, 2003, 1823, 1571, 1621, 2287, 1153, 2777, 2003, 1907, 1171, 2293, 1307, 1523, 1187, 1583, 1153, 2377,
    1103, 2087, 1667, 1531, 1117, 2371, 1153, 2027, 1187, 2137, 1621, 1597, 1997, 2243, 1823, 1871, 1123, 1933, 1697, 2777, 1193, 1607, 1447, 2851,
    1171, 2153, 1871, 2377, 1117, 2347, 1783, 2237, 1487, 2161, 1171, 1621, 1193, 2243, 1307, 2347, 1123, 2131, 1171, 1571, 1583, 1901, 1951, 2137,
    1237, 2357, 2063, 1907, 1171, 2371, 1951, 1583, 1187, 2287, 1993, 2377, 1583, 2081, 1697, 2153, 1291, 2503, 1187, 2087, 1193, 1597, 1471, 2161,
    1291, 2381, 1187, 2161, 1153, 1663, 1103, 1607, 1871, 1667, 2851, 1933, 1187, 2213, 1193, 2003, 1447, 2467, 1871, 2381, 1607, 1621, 1663, 1951,
    1193, 2903, 1907, 2777, 1153, 1951, 1487, 2621, 1307, 2311, 1117, 2473, 1237, 2237, 1373, 1697, 1171, 2551, 1471, 2243, 1103, 2137, 1123, 2017,
    1103, 2927, 1997, 2213, 1237, 2503, 1373, 2213, 1667, 2027, 1753, 2221, 1607, 2153, 2003, 1663]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check5889 : witnessCheck certifiedMask zeroList 5889 values5889 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window5889 (n : ℕ) (hlo : 5889 ≤ n) (hhi : n < 6145)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check5889 (by omega) hlo (by simpa [values5889] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values6145 : List ℕ := [1171, 1993, 1697, 1667, 1823, 1997, 1447, 1993, 1117, 2903, 1487, 1997, 1117, 2467, 1741, 2237, 1487, 2003, 1471, 1741, 1123, 2243, 2003, 2287,
    1123, 2017, 1697, 2711, 1901, 2063, 1237, 1753, 1187, 1697, 1373, 2027, 2137, 2473, 1237, 2381, 1307, 2027, 1153, 3001, 1193, 1907, 1907, 2081,
    1237, 2503, 1103, 1307, 1307, 2087, 1471, 2767, 2087, 2213, 2543, 2503, 1831, 1783, 1373, 1187, 1571, 2221, 2677, 2293, 1291, 1193, 1607, 1933,
    1753, 2887, 2003, 2441, 1667, 1741, 1117, 2131, 1153, 2237, 1523, 2347, 1153, 2137, 1487, 2243, 1523, 1753, 1123, 2803, 1373, 2357, 2153, 2081,
    1291, 2131, 1531, 2441, 1307, 1823, 1933, 2137, 1523, 2591, 2591, 2371, 1237, 1831, 1187, 2243, 1307, 1237, 1123, 2551, 1171, 1373, 2063, 1783,
    1171, 2347, 1193, 2777, 1901, 2347, 2017, 2161, 1291, 3137, 1901, 1993, 1237, 2707, 1571, 1997, 1607, 2293, 1291, 2131, 1741, 2003, 1907, 3067,
    1933, 2131, 1291, 2591, 1187, 1871, 1153, 2137, 1187, 1907, 1103, 2017, 1291, 2803, 1523, 1823, 1193, 2153, 1933, 2677, 1193, 2027, 2087, 1291,
    1531, 2161, 1307, 2927, 1103, 3067, 1153, 2161, 1697, 2441, 1307, 1901, 1621, 0, 1117, 1307, 1373, 1907, 1171, 2221, 1307, 2633, 1667, 1447,
    2137, 2707, 1123, 2621, 1997, 1951, 1783, 1831, 1117, 2063, 1487, 2237, 1753, 2707, 1607, 1871, 1583, 2243, 1171, 1933, 1123, 3137, 1103, 1471,
    1291, 2791, 1187, 2081, 1103, 2213, 1993, 2677, 1583, 2087, 1997, 2213, 1831, 1951, 1193, 1487, 1373, 2677, 1621, 2221, 1531, 1901, 2003, 1871,
    1291, 2293, 1117, 1907, 1373, 2237, 2017, 2473, 1117, 1373, 1607, 2237, 1237, 2287, 1123, 2621]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check6145 : witnessCheck certifiedMask zeroList 6145 values6145 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window6145 (n : ℕ) (hlo : 6145 ≤ n) (hhi : n < 6401)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check6145 (by omega) hlo (by simpa [values6145] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values6401 : List ℕ := [1607, 2243, 1471, 2293, 1123, 3203, 1487, 2017, 1663, 2767, 2017, 1523, 1571, 1901, 1597, 1993, 1153, 2027, 1523, 1531, 2377, 2311, 1583, 2543,
    2027, 2003, 1993, 1597, 1621, 2441, 2027, 1951, 1471, 2791, 1171, 2153, 1373, 1607, 1831, 2017, 1471, 3221, 2153, 2161, 1597, 1933, 1373, 0,
    1823, 2027, 1531, 1621, 1171, 2063, 1373, 2467, 1933, 2347, 1153, 1571, 1571, 2473, 1237, 1951, 1153, 2543, 1187, 1447, 1783, 2311, 1607, 1583,
    1487, 1993, 2017, 2767, 1447, 1997, 1193, 2467, 2287, 2371, 1741, 2003, 1187, 1597, 1237, 2377, 1103, 2711, 1907, 1471, 1621, 1663, 1171, 1607,
    1193, 1667, 1621, 2347, 1171, 2621, 2063, 2081, 1291, 1993, 1523, 1487, 1871, 1621, 2137, 2803, 1471, 2591, 1571, 2003, 1117, 2887, 1871, 2237,
    1667, 2131, 1531, 2371, 1373, 2243, 1187, 1697, 1123, 2017, 1571, 2543, 1187, 2381, 1951, 2377, 1307, 1607, 1193, 2027, 2467, 2851, 1933, 1523,
    1193, 2767, 1663, 2287, 1373, 2027, 2087, 1531, 1447, 2131, 1583, 1667, 1487, 2677, 2161, 2137, 1531, 2081, 2213, 2551, 1741, 2473, 1153, 2087,
    1901, 2287, 1291, 1741, 1471, 3083, 1571, 2063, 1663, 2467, 1901, 2591, 1697, 2423, 1597, 1753, 1237, 1697, 1607, 2707, 1153, 3271, 1667, 1571,
    1871, 1663, 1291, 2503, 1103, 1667, 1583, 2087, 1471, 3271, 1171, 1583, 1487, 2803, 1993, 2347, 1951, 2087, 2237, 2131, 1447, 1783, 1621, 2543,
    1487, 1597, 1741, 2467, 2137, 2633, 2243, 2551, 1117, 2467, 1237, 1607, 1103, 1741, 1621, 2371, 1237, 2153, 1187, 2213, 1123, 2377, 2003, 2357,
    1571, 1621, 1471, 2131, 1531, 2633, 1193, 2767, 1783, 2137, 1471, 2633, 1667, 1823, 1291, 2503]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check6401 : witnessCheck certifiedMask zeroList 6401 values6401 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window6401 (n : ℕ) (hlo : 6401 ≤ n) (hhi : n < 6657)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check6401 (by omega) hlo (by simpa [values6401] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values6657 : List ℕ := [1117, 2777, 2711, 2137, 1471, 1831, 1741, 2381, 1373, 2153, 2017, 1237, 1123, 2591, 1997, 1741, 1447, 2161, 1291, 2153, 1523, 2287, 1951, 3181,
    2927, 2903, 1487, 1663, 1597, 2767, 1103, 1667, 1523, 2677, 2347, 3001, 1291, 2213, 2237, 2543, 1153, 3067, 1663, 2621, 1907, 1871, 1621, 2551,
    1523, 2423, 1307, 3137, 1753, 2287, 2017, 1823, 1571, 1783, 1117, 2293, 1907, 1697, 1103, 1831, 1471, 1291, 1667, 2243, 1307, 2213, 1123, 2467,
    1103, 2711, 2027, 1901, 1171, 2221, 1237, 2213, 1523, 1307, 1741, 2467, 1291, 2753, 1871, 2221, 1471, 2473, 1117, 2357, 1583, 2237, 2377, 3181,
    1487, 1823, 1523, 2243, 1117, 3067, 1123, 1871, 1997, 1741, 1531, 1933, 1171, 2243, 1307, 2287, 1123, 2347, 1531, 2381, 1307, 1753, 1447, 2503,
    1193, 3389, 2153, 2357, 1531, 1951, 1697, 2711, 1571, 2503, 1153, 2677, 1951, 1901, 2777, 2311, 1933, 2371, 1667, 1907, 1187, 2357, 1831, 2287,
    1571, 1871, 1901, 1373, 1951, 2293, 2027, 2927, 1193, 2287, 2017, 2371, 1447, 2423, 1187, 2293, 1447, 2377, 1153, 2591, 2027, 1933, 1171, 1993,
    1373, 2543, 1193, 1997, 1153, 2677, 2027, 1901, 1571, 2003, 2311, 2677, 1597, 1907, 1373, 1951, 1531, 3271, 1291, 1823, 1607, 2423, 2347, 2017,
    1523, 2621, 1571, 1831, 1597, 3271, 1171, 2777, 1373, 2027, 2311, 2347, 1471, 2381, 2243, 1933, 1171, 2707, 1193, 1697, 1901, 2347, 1741, 3181,
    1607, 2591, 1307, 2803, 2017, 1447, 1753, 2357, 1907, 1951, 1447, 2371, 1583, 1997, 1187, 2777, 1993, 2377, 2377, 1871, 1487, 2063, 1597, 2473,
    1187, 1187, 1193, 2377, 1621, 1471, 1597, 1193, 1373, 2017, 1447, 2467, 1193, 3251, 3251, 1741]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check6657 : witnessCheck certifiedMask zeroList 6657 values6657 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window6657 (n : ℕ) (hlo : 6657 ≤ n) (hhi : n < 6913)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check6657 (by omega) hlo (by simpa [values6657] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values6913 : List ℕ := [1447, 2473, 1237, 2027, 1667, 1487, 1831, 2767, 1571, 1901, 1607, 1753, 2551, 2503, 1523, 1907, 1871, 2777, 1471, 3433, 1607, 2003, 2357, 2423,
    2017, 2677, 1753, 2711, 2027, 2551, 1531, 2503, 1571, 2423, 2237, 1237, 1933, 2677, 1621, 2063, 2081, 1523, 1237, 2803, 1663, 2027, 2243, 2677,
    1471, 1531, 1487, 2441, 1523, 2543, 1447, 2137, 1523, 2081, 2927, 1951, 1291, 2551, 1373, 2087, 1667, 3319, 2311, 2467, 1531, 2591, 1901, 2153,
    1531, 2473, 1237, 1607, 1901, 2467, 2377, 2161, 1487, 1823, 1907, 2473, 1237, 2887, 1783, 2927, 1907, 1291, 1933, 2851, 1291, 2777, 1373, 1997,
    2293, 2851, 2707, 2081, 1871, 1583, 1471, 2503, 1607, 1307, 1373, 2131, 1471, 3331, 1291, 2003, 1667, 2137, 1663, 1597, 1373, 3251, 3137, 2551,
    2161, 2131, 1471, 2753, 1103, 1607, 1951, 2137, 2137, 1871, 1667, 1663, 1621, 2887, 1447, 1667, 2081, 2161, 1531, 1621, 1447, 3251, 1307, 2153,
    1783, 0, 1523, 2777, 1571, 2131, 1291, 2161, 1117, 2543, 1487, 2137, 1933, 3499, 1907, 1901, 1871, 2063, 1531, 2803, 1123, 1697, 1823, 2851,
    1531, 3373, 1951, 1373, 1487, 2803, 1933, 2467, 1583, 3389, 2357, 2081, 2503, 1663, 1103, 3083, 2153, 1667, 2161, 2677, 1471, 2081, 1697, 1933,
    1291, 3187, 1823, 2087, 1103, 2221, 2377, 2851, 1597, 2591, 1871, 2213, 1597, 2287, 1523, 3461, 1901, 1741, 1117, 2221, 1523, 2237, 1307, 1697,
    1663, 2707, 1571, 2243, 1487, 1753, 1123, 2377, 1103, 3257, 1523, 2237, 1531, 2131, 2003, 2213, 1193, 2243, 2467, 2137, 1123, 3137, 2237, 2131,
    1831, 3001, 1447, 2633, 1523, 1447, 1951, 2887, 1571, 3083, 2081, 1783, 1117, 3583, 1447, 1997]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check6913 : witnessCheck certifiedMask zeroList 6913 values6913 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window6913 (n : ℕ) (hlo : 6913 ≤ n) (hhi : n < 7169)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check6913 (by omega) hlo (by simpa [values6913] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values7169 : List ℕ := [1373, 2887, 1471, 1741, 1171, 2003, 1871, 2287, 1123, 2347, 1583, 3257, 1997, 1471, 1597, 1753, 1583, 2903, 1373, 2017, 1993, 2287, 1741, 2711,
    2003, 2753, 1153, 2293, 1697, 1487, 1523, 2311, 1741, 2371, 1291, 1823, 1187, 3187, 1597, 2377, 1153, 2927, 3137, 1831, 1597, 1783, 1471, 3137,
    1103, 2287, 2221, 2707, 1531, 3203, 2423, 2213, 1471, 2467, 1103, 1697, 1823, 2707, 1171, 2221, 1237, 1523, 1307, 2347, 1153, 3319, 1583, 3221,
    1871, 1531, 1993, 2803, 1117, 2357, 1487, 2237, 1663, 2347, 1997, 1871, 1571, 1823, 1117, 2707, 1123, 2087, 1373, 2357, 1621, 1831, 1187, 2243,
    1997, 2377, 1123, 1117, 1373, 2381, 3137, 1741, 1171, 1123, 1193, 2753, 1187, 2347, 2791, 2377, 2287, 1571, 2633, 1753, 1447, 3643, 1597, 1907,
    1193, 2767, 1531, 2851, 1607, 1583, 1373, 3067, 2293, 2287, 1933, 2777, 1571, 1871, 2473, 1153, 1187, 1907, 1523, 1597, 1753, 2551, 2027, 2381,
    1697, 1783, 1621, 2767, 1153, 1607, 1523, 3331, 1621, 1171, 1531, 2153, 1583, 2423, 1153, 2707, 1523, 2441, 0, 1621, 1471, 2503, 1447, 3257,
    1823, 1187, 1663, 2791, 1291, 3461, 2081, 1193, 1531, 3187, 1597, 1907, 2081, 1951, 2287, 2803, 1171, 1823, 1823, 2467, 1933, 2347, 1993, 3659,
    2087, 1831, 1171, 1933, 1471, 2843, 1373, 2347, 1783, 2467, 1571, 2441, 1307, 1663, 1447, 2473, 1103, 1667, 2003, 2621, 1831, 1951, 1471, 2003,
    1187, 3373, 1753, 1237, 2153, 2711, 2357, 1951, 1951, 1831, 1187, 1997, 1193, 2017, 1663, 2851, 1621, 1871, 1571, 2473, 1117, 2503, 1193, 1697,
    3221, 2887, 2137, 2791, 1291, 2243, 1487, 2017, 1123, 3499, 1663, 3137, 2357, 2591, 1471, 1993]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check7169 : witnessCheck certifiedMask zeroList 7169 values7169 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window7169 (n : ℕ) (hlo : 7169 ≤ n) (hhi : n < 7425)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check7169 (by omega) hlo (by simpa [values7169] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values7425 : List ℕ := [1373, 2027, 1583, 1997, 1753, 3271, 2087, 1901, 1871, 1871, 2677, 2677, 1523, 1907, 1583, 2551, 1831, 1291, 1447, 2003, 1307, 2543, 1783, 2017,
    1583, 2927, 1871, 1741, 1531, 2551, 1471, 2777, 1907, 1307, 2161, 3187, 1871, 2063, 2543, 1753, 1471, 2707, 1597, 2027, 1523, 1907, 1291, 2851,
    1697, 2543, 1607, 2927, 1153, 2467, 1663, 2081, 2081, 1951, 2131, 2473, 1237, 2087, 1487, 2467, 1783, 3067, 1471, 3083, 1667, 1783, 1237, 1933,
    1487, 3719, 2063, 3271, 1741, 3583, 1307, 2063, 1373, 3083, 2377, 2677, 1933, 2621, 1901, 2081, 1171, 1951, 1447, 3257, 1307, 2087, 1753, 3181,
    1871, 2081, 1487, 1373, 1621, 2767, 1523, 1997, 2381, 2131, 2137, 3271, 1571, 1823, 2081, 2137, 2347, 2707, 2381, 3257, 2237, 1831, 1531, 3271,
    1187, 3137, 1697, 2017, 2311, 2791, 1571, 2153, 1607, 2543, 1663, 1993, 1193, 2027, 1523, 1997, 1741, 2131, 1471, 2543, 1571, 2003, 1933, 2137,
    1523, 3491, 2777, 2131, 1447, 2293, 1531, 3083, 1373, 2137, 1753, 2017, 1621, 1871, 1571, 2153, 1531, 3433, 1103, 2087, 1583, 2027, 2677, 2161,
    1291, 2063, 1487, 2707, 2347, 1447, 1663, 2711, 2357, 2161, 1291, 3181, 1103, 2927, 1583, 2677, 1663, 2707, 1531, 1901, 2213, 2711, 1117, 3067,
    1597, 1907, 2621, 2221, 1471, 1471, 1171, 2243, 1307, 2063, 1123, 2347, 1993, 3137, 3257, 2131, 1117, 2803, 1307, 2237, 1103, 1487, 1783, 2221,
    1741, 2243, 2633, 1933, 1123, 2887, 1103, 3257, 1373, 2087, 1621, 2221, 1117, 2153, 1187, 2237, 2287, 2377, 1583, 3137, 1871, 1951, 2137, 3571,
    1117, 2777, 1193, 2137, 1933, 2767, 2767, 3389, 1667, 1523, 1117, 3583, 1123, 2237, 1583, 2777]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check7425 : witnessCheck certifiedMask zeroList 7425 values7425 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window7425 (n : ℕ) (hlo : 7425 ≤ n) (hhi : n < 7681)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check7425 (by omega) hlo (by simpa [values7425] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem positivebatch02_sound (n : ℕ) (hlo : 5121 ≤ n) (hhi : n < 7681)
    (hn : n ∉ listed) : a n ≠ 0 := by
  by_cases h5377 : n < 5377
  · exact window5121 n (by omega) (by omega) hn
  by_cases h5633 : n < 5633
  · exact window5377 n (by omega) (by omega) hn
  by_cases h5889 : n < 5889
  · exact window5633 n (by omega) (by omega) hn
  by_cases h6145 : n < 6145
  · exact window5889 n (by omega) (by omega) hn
  by_cases h6401 : n < 6401
  · exact window6145 n (by omega) (by omega) hn
  by_cases h6657 : n < 6657
  · exact window6401 n (by omega) (by omega) hn
  by_cases h6913 : n < 6913
  · exact window6657 n (by omega) (by omega) hn
  by_cases h7169 : n < 7169
  · exact window6913 n (by omega) (by omega) hn
  by_cases h7425 : n < 7425
  · exact window7169 n (by omega) (by omega) hn
  exact window7425 n (by omega) (by omega) hn


end A278341Finite

namespace A278341Finite

open OMA.S_oeis_a278341


set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values7681 : List ℕ := [1831, 1531, 1531, 2153, 1997, 2287, 1123, 2677, 1583, 3461, 1571, 2161, 2017, 2131, 1607, 3203, 2003, 2677, 2221, 2137, 1471, 3221, 1997, 1993,
    1153, 2287, 1103, 1997, 2063, 2311, 1741, 2293, 1997, 2003, 1583, 2153, 1597, 2287, 1783, 3461, 1901, 1571, 1171, 2161, 1153, 3203, 1607, 2017,
    2851, 2311, 1871, 2711, 1487, 1583, 1117, 3187, 1103, 2027, 1823, 2851, 1171, 2311, 1597, 2213, 2027, 2347, 1123, 1597, 1663, 3257, 3257, 2221,
    1291, 2473, 1187, 2357, 1373, 1607, 2311, 3001, 1171, 2381, 1571, 2753, 1117, 2347, 1193, 2237, 1103, 2371, 2707, 1621, 1171, 2063, 1667, 2213,
    1123, 2347, 1753, 2381, 2357, 2851, 1171, 2221, 1193, 3203, 1583, 2287, 1753, 2371, 1621, 2081, 1187, 2293, 1783, 2377, 1117, 2087, 1823, 2237,
    2887, 2371, 1697, 2423, 1187, 2243, 1153, 2377, 1123, 2621, 0, 2311, 2017, 1663, 1187, 2927, 1193, 1667, 1663, 3271, 1531, 2381, 2843, 2293,
    1447, 3067, 1193, 3137, 2381, 2927, 1471, 2551, 1571, 2903, 1607, 2503, 1153, 3499, 1663, 2441, 2777, 2131, 1171, 3331, 1471, 3923, 1667, 1697,
    1663, 2287, 2357, 3461, 1871, 2423, 1237, 2293, 1583, 2357, 2213, 2441, 2467, 2851, 1291, 2153, 2087, 2467, 1993, 3319, 1153, 3389, 2081, 2161,
    1171, 2311, 1187, 2543, 1487, 2347, 1933, 3331, 1901, 2381, 1667, 2503, 1597, 2467, 1193, 2357, 2153, 3001, 1741, 1741, 1237, 3203, 1307, 2707,
    1753, 2467, 2381, 2711, 1571, 2371, 2221, 1753, 1171, 3203, 1697, 2377, 1663, 2347, 2767, 2381, 1901, 2473, 1237, 3643, 1103, 3659, 1823, 2357,
    1621, 2503, 1741, 2213, 1583, 3433, 2887, 2347, 1753, 3251, 2777, 2221, 1621, 1783, 1373, 3257]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check7681 : witnessCheck certifiedMask zeroList 7681 values7681 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window7681 (n : ℕ) (hlo : 7681 ≤ n) (hhi : n < 7937)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check7681 (by omega) hlo (by simpa [values7681] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values7937 : List ℕ := [1187, 2357, 1933, 2377, 2081, 2441, 1697, 2381, 1117, 3187, 1307, 2237, 1193, 2551, 1531, 2371, 1471, 2243, 1187, 2767, 1123, 2377, 1933, 3257,
    1901, 2381, 1291, 3691, 1531, 2633, 1193, 2467, 3181, 2551, 1871, 2441, 1571, 1823, 1237, 2287, 1523, 3719, 2753, 2791, 1291, 1831, 1997, 2543,
    1487, 2423, 1753, 2707, 1783, 2591, 2927, 2551, 1531, 3373, 1153, 3923, 1583, 2287, 1753, 2311, 1291, 2621, 1871, 2293, 1237, 3583, 1783, 3779,
    2213, 2591, 2311, 3001, 1291, 2633, 1697, 3257, 1153, 3187, 1753, 2621, 2777, 1871, 1291, 3583, 1597, 3137, 1373, 2237, 1663, 2467, 1171, 2591,
    1307, 2243, 2287, 2347, 1123, 3779, 3221, 2621, 2131, 1831, 1907, 2543, 1307, 2357, 1783, 2467, 2063, 3659, 0, 1901, 1171, 2473, 1237, 2243,
    1523, 1907, 1123, 2371, 1901, 2621, 1187, 2633, 1447, 2377, 1523, 2357, 1583, 2381, 1831, 2791, 1531, 2543, 1193, 2677, 2137, 2287, 1373, 3389,
    1871, 1871, 1291, 1933, 1187, 2753, 1823, 2377, 1753, 3187, 2707, 2381, 1667, 3083, 1933, 2677, 1153, 2927, 2003, 2287, 2161, 1951, 1607, 3083,
    1997, 2293, 2017, 2677, 2153, 2711, 3257, 1901, 1291, 2551, 1307, 2927, 1607, 1907, 1153, 3499, 2311, 2591, 3251, 2311, 1597, 2707, 1373, 3719,
    2243, 2441, 1471, 2551, 1171, 2423, 2213, 2803, 2467, 2347, 1823, 3251, 1901, 2711, 1831, 1933, 1291, 3257, 1997, 1997, 1783, 3319, 1871, 2441,
    1571, 2003, 1171, 2467, 1663, 2777, 1823, 2347, 1741, 1951, 1237, 2633, 1187, 2767, 2473, 2017, 1823, 2357, 0, 2381, 1621, 3271, 1447, 2777,
    1193, 2027, 0, 3631, 2081, 3251, 1871, 2371, 1237, 2767, 1187, 3257, 2711, 2377, 2467, 2503]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check7937 : witnessCheck certifiedMask zeroList 7937 values7937 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window7937 (n : ℕ) (hlo : 7937 ≤ n) (hhi : n < 8193)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check7937 (by omega) hlo (by simpa [values7937] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values8193 : List ℕ := [1901, 2381, 1307, 2633, 1753, 2767, 1193, 3719, 2441, 2621, 2161, 1993, 1597, 3923, 2027, 1997, 1753, 2791, 1831, 2711, 2027, 2003, 1597, 2767,
    1523, 2777, 2063, 2887, 2221, 2791, 1471, 2843, 1607, 2777, 1447, 2017, 1663, 2711, 2777, 2081, 1531, 2803, 1523, 2423, 1667, 2027, 2551, 2551,
    1741, 2711, 1901, 2803, 1783, 4093, 1373, 3989, 2591, 2851, 1531, 2803, 1621, 2441, 1487, 3067, 1663, 2467, 1993, 2927, 2381, 2551, 1621, 2473,
    1237, 2213, 1823, 2767, 1783, 2707, 1291, 2753, 2081, 2063, 1447, 3373, 1373, 2777, 2003, 2467, 2131, 2131, 1697, 2753, 2063, 2473, 1117, 2137,
    1933, 2237, 1871, 2081, 1291, 2503, 1901, 2243, 1697, 2087, 1123, 2851, 2707, 2591, 1307, 2153, 2293, 2887, 1487, 2777, 1373, 2621, 1951, 2161,
    1447, 3923, 1901, 2503, 2017, 2887, 2153, 3389, 2081, 2633, 1471, 3373, 1307, 2927, 1373, 2887, 3331, 2767, 1571, 2621, 1997, 2543, 1447, 2887,
    1583, 3659, 3203, 2287, 1471, 2131, 1447, 2633, 1667, 2293, 1663, 2137, 1823, 3461, 1901, 2851, 1831, 2791, 1487, 2543, 1103, 2777, 1153, 3919,
    1471, 2843, 1871, 2153, 1597, 2677, 2137, 2927, 2591, 2851, 1741, 2161, 1291, 2843, 3221, 2927, 1993, 2017, 1523, 3491, 2441, 2591, 1471, 2803,
    1117, 3803, 2063, 2027, 1933, 3631, 1471, 3203, 1487, 2243, 1171, 2707, 1123, 3719, 2063, 2347, 2161, 3499, 1607, 2591, 1307, 2843, 2473, 2767,
    1753, 2357, 3137, 2621, 1447, 2851, 1487, 3083, 1103, 2707, 1123, 3001, 1831, 2711, 1487, 2063, 1447, 4153, 1187, 2927, 2003, 2377, 1621, 2221,
    1741, 2381, 1373, 3923, 1753, 2287, 1193, 3251, 2777, 2081, 1471, 2293, 1117, 2633, 1583, 2087]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check8193 : witnessCheck certifiedMask zeroList 8193 values8193 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window8193 (n : ℕ) (hlo : 8193 ≤ n) (hhi : n < 8449)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check8193 (by omega) hlo (by simpa [values8193] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values8449 : List ℕ := [1933, 2887, 1951, 3719, 2381, 2243, 1783, 2767, 1123, 2927, 2153, 2287, 1471, 2311, 2027, 2753, 1523, 2293, 1993, 2677, 1783, 3137, 2381, 3461,
    1471, 3571, 1447, 2423, 1523, 2767, 1153, 2791, 1531, 3083, 2903, 2311, 1951, 3067, 1523, 2777, 2423, 2677, 2131, 2131, 1171, 2441, 1523, 4073,
    1663, 2137, 1583, 4019, 1871, 2711, 1531, 2293, 1471, 3803, 1997, 2357, 1993, 3499, 1531, 3491, 2087, 2153, 1171, 3067, 1153, 3137, 2003, 2347,
    2131, 2161, 1471, 2711, 1187, 2473, 1237, 2377, 2003, 2357, 2927, 2381, 2137, 3583, 1447, 3137, 1193, 3257, 3271, 2851, 1571, 4019, 1997, 2371,
    1933, 3643, 1187, 3659, 1823, 2377, 1831, 3271, 1171, 2381, 1487, 2503, 1933, 2347, 1193, 3389, 1571, 2851, 1531, 3001, 1523, 2753, 1103, 2357,
    1933, 3571, 2081, 3881, 1571, 2213, 1597, 2887, 1523, 3137, 2153, 2767, 1531, 2221, 1447, 3083, 1187, 3067, 1783, 2377, 2003, 2777, 1571, 2381,
    1531, 2803, 1117, 2423, 1193, 2237, 1933, 3181, 2131, 3083, 2027, 2243, 1447, 3187, 1123, 3719, 1523, 3659, 2311, 3181, 1597, 2441, 1487, 2803,
    2017, 2467, 2063, 3221, 2777, 3181, 1621, 2473, 1237, 3923, 1523, 3187, 2851, 3067, 1471, 3251, 1607, 2423, 1291, 3187, 2027, 2927, 2063, 2467,
    1621, 2851, 1531, 2591, 1607, 2473, 1237, 2287, 2063, 3251, 3137, 2441, 1471, 2293, 1607, 2843, 1823, 3659, 1663, 3709, 1571, 3221, 1487, 2851,
    1993, 4153, 1153, 3137, 2543, 3221, 1741, 2311, 1571, 2621, 1697, 2503, 1753, 2467, 2293, 3491, 2381, 3181, 1621, 2473, 1237, 2633, 1523, 3187,
    1993, 3001, 1621, 3251, 1871, 2543, 1597, 4273, 1583, 3257, 2213, 2887, 2221, 2551, 1171, 3203]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check8449 : witnessCheck certifiedMask zeroList 8449 values8449 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window8449 (n : ℕ) (hlo : 8449 ≤ n) (hhi : n < 8705)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check8449 (by omega) hlo (by simpa [values8449] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values8705 : List ℕ := [1571, 3187, 1447, 2347, 2003, 3779, 2081, 3001, 1597, 2503, 1607, 2543, 1907, 2357, 1993, 3271, 2767, 3203, 1571, 2551, 1597, 2887, 1697, 2927,
    1583, 2677, 2161, 2371, 1291, 3203, 1187, 4153, 1783, 2377, 2003, 2927, 1871, 2381, 1471, 3181, 1607, 4013, 1193, 3989, 2473, 3187, 1531, 3221,
    1667, 2543, 1291, 3067, 1523, 3257, 2243, 2707, 1621, 2551, 1741, 2591, 1307, 2927, 1663, 3187, 1933, 3251, 3389, 2621, 1531, 4153, 1487, 3257,
    1607, 3067, 3001, 3331, 1471, 3251, 1571, 2423, 2131, 4273, 1307, 3257, 3221, 3271, 1951, 3001, 1291, 2621, 1607, 4093, 1933, 3319, 1373, 3779,
    1901, 2441, 2161, 3373, 1621, 2633, 1583, 3389, 2503, 3331, 2131, 3881, 1487, 3001, 1741, 2473, 1237, 4409, 2153, 2767, 2371, 3181, 1621, 3491,
    1307, 3137, 1663, 2467, 2063, 2777, 1571, 2621, 1831, 2473, 1237, 1583, 1523, 3257, 1753, 3001, 2081, 3461, 1697, 2633, 1663, 2503, 1523, 3137,
    2213, 1597, 1831, 3271, 1531, 3923, 1583, 2803, 1663, 2707, 1523, 1607, 3257, 2711, 1531, 2503, 1667, 4283, 2213, 3067, 2293, 3181, 2161, 3491,
    1697, 1621, 1531, 3187, 1583, 3989, 2753, 2707, 1741, 3319, 1597, 2711, 1523, 2543, 1753, 2677, 1663, 3389, 2591, 3181, 3433, 2551, 1697, 2843,
    1373, 3187, 1783, 3319, 1531, 3461, 1607, 2543, 1597, 3067, 1663, 3389, 2003, 3221, 2887, 2551, 1697, 3203, 1667, 1663, 1993, 2707, 1373, 1667,
    2081, 2711, 1741, 3643, 1291, 2753, 1823, 2777, 2503, 3499, 1621, 3221, 1571, 2591, 2221, 3373, 1753, 3137, 2213, 2767, 2131, 2791, 1291, 3923,
    1997, 3257, 1447, 3499, 2213, 1697, 2621, 2591, 1621, 2803, 1571, 2903, 1307, 4409, 2473, 3271]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check8705 : witnessCheck certifiedMask zeroList 8705 values8705 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window8705 (n : ℕ) (hlo : 8705 ≤ n) (hhi : n < 8961)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check8705 (by omega) hlo (by simpa [values8705] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values8961 : List ℕ := [1741, 3251, 3923, 2621, 1783, 2887, 1583, 3257, 3083, 3389, 2371, 3181, 1447, 3803, 1307, 2633, 2137, 2767, 1583, 2927, 1571, 2621, 1741, 4153,
    1597, 4283, 2237, 2777, 3373, 3571, 1901, 3461, 1997, 1741, 1471, 3433, 1783, 2237, 2243, 3187, 1741, 2791, 1907, 2243, 1583, 1753, 1123, 3319,
    2153, 3491, 1571, 3221, 1741, 2803, 1607, 2843, 2003, 3499, 2473, 2677, 1471, 3221, 1667, 2851, 1753, 3187, 1487, 2027, 2063, 3319, 2311, 3583,
    1597, 3221, 1583, 1783, 1663, 2677, 2153, 3659, 2441, 3203, 1621, 4093, 1447, 4523, 2213, 2287, 3571, 2707, 2081, 3251, 1487, 2293, 1621, 3187,
    2063, 3257, 2843, 2887, 1831, 2851, 1597, 2063, 1823, 4273, 1153, 2707, 1753, 3257, 3389, 2311, 1951, 3433, 1871, 1823, 1823, 2927, 2293, 3001,
    1621, 2081, 1607, 1831, 1783, 2293, 1753, 2087, 1373, 3221, 1951, 3643, 1471, 3923, 1823, 2753, 1783, 2887, 1153, 2927, 2381, 3461, 1171, 2311,
    1447, 4523, 1373, 2347, 2293, 2767, 1621, 3779, 2081, 2753, 1471, 2293, 1663, 2357, 2423, 2777, 2221, 3331, 1741, 1871, 1487, 3257, 1663, 2767,
    1153, 3251, 2711, 2131, 2221, 2311, 1171, 3083, 2063, 2137, 1663, 2347, 1531, 2381, 2441, 3331, 2221, 2803, 1193, 4259, 2753, 2357, 2131, 2791,
    1471, 1901, 2357, 4423, 1993, 3319, 2213, 1907, 1871, 2161, 1831, 2371, 1171, 4583, 1187, 3719, 2293, 2347, 1741, 3461, 1667, 2381, 1993, 4273,
    1823, 3659, 1193, 2357, 1831, 4423, 1871, 2423, 1487, 1933, 2347, 3319, 2243, 3137, 1871, 3691, 1741, 2371, 1571, 4493, 1187, 3319, 1933, 2377,
    1901, 2441, 1667, 1951, 1663, 3643, 1103, 4019, 1193, 3331, 2161, 2851, 1531, 2213, 2753, 2423]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check8961 : witnessCheck certifiedMask zeroList 8961 values8961 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window8961 (n : ℕ) (hlo : 8961 ≤ n) (hhi : n < 9217)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check8961 (by omega) hlo (by simpa [values8961] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values9217 : List ℕ := [1753, 3067, 1523, 3701, 1571, 2221, 2017, 3433, 1831, 4493, 1823, 2467, 2473, 2887, 2621, 3701, 1697, 2441, 1117, 2767, 1447, 2237, 2543, 3067,
    2791, 3373, 1831, 2243, 1583, 1993, 1123, 2887, 2803, 1997, 1901, 3373, 2161, 3691, 1447, 2003, 1523, 3389, 3001, 2467, 1871, 3461, 1697, 2441,
    1933, 2473, 1237, 3389, 2423, 2017, 3067, 2803, 1531, 3221, 1997, 3373, 1783, 3067, 2243, 2027, 1901, 3203, 1741, 3643, 1471, 4493, 1823, 2287,
    2293, 2467, 2371, 3389, 1571, 2293, 1621, 2473, 1237, 3779, 3461, 3221, 1951, 3433, 1471, 2543, 1871, 4513, 1153, 4549, 2753, 3137, 2381, 2311,
    2311, 3691, 1571, 2063, 1487, 3919, 1753, 2851, 1621, 3803, 1871, 3271, 2311, 2503, 1997, 2777, 2213, 3251, 2221, 3181, 1901, 2081, 1487, 2543,
    2377, 3187, 1583, 2087, 2591, 2791, 1171, 2551, 1597, 4013, 2543, 2347, 3319, 3271, 1741, 2591, 1571, 2803, 2311, 2887, 1783, 2357, 2423, 3187,
    1741, 3001, 1447, 3461, 1607, 2543, 1597, 3499, 2423, 3491, 3719, 2371, 1831, 2551, 1187, 3203, 1583, 2377, 1663, 3691, 1951, 2381, 1871, 2131,
    1741, 4273, 1193, 3989, 1523, 2137, 3001, 3181, 1621, 2633, 1907, 2927, 1933, 3187, 3389, 3881, 2621, 2851, 1951, 2851, 1291, 2153, 1307, 3257,
    1753, 3067, 1471, 3701, 1667, 2161, 1621, 4513, 1993, 4019, 2153, 3709, 1951, 3271, 1531, 2423, 1607, 2633, 1993, 3067, 1933, 3257, 1871, 3221,
    1951, 3643, 1783, 4703, 1307, 2677, 2473, 2887, 2221, 2441, 1487, 2621, 1447, 2377, 1447, 4259, 2903, 2381, 2131, 3373, 1621, 2903, 1193, 2633,
    2377, 2887, 1103, 3659, 3137, 3251, 1831, 4513, 1447, 2213, 2423, 2467, 1783, 2677, 2621, 2711]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check9217 : witnessCheck certifiedMask zeroList 9217 values9217 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window9217 (n : ℕ) (hlo : 9217 ≤ n) (hhi : n < 9473)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check9217 (by omega) hlo (by simpa [values9217] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values9473 : List ℕ := [1697, 2221, 1237, 3433, 1663, 2927, 3659, 2927, 2851, 3271, 1951, 4691, 1571, 3433, 1117, 3067, 1933, 2237, 1901, 2423, 1471, 3373, 1471, 2243,
    2243, 2927, 1123, 2677, 1831, 3701, 1571, 2503, 1993, 2287, 1373, 3989, 1583, 2441, 2161, 2293, 1471, 2753, 1523, 3187, 1993, 4759, 2503, 3719,
    2381, 3643, 1597, 3181, 1153, 4733, 1487, 2767, 2473, 2311, 1531, 3203, 1871, 2711, 1741, 2467, 1597, 2777, 1373, 2287, 1831, 2473, 1237, 2543,
    1487, 2293, 2377, 3187, 1753, 3221, 3779, 2551, 2017, 3001, 1597, 4073, 1607, 3137, 1153, 2767, 1171, 3389, 1571, 2311, 1831, 2347, 1697, 4679,
    1373, 2777, 1621, 2503, 2027, 4073, 1607, 2357, 1933, 3499, 2423, 3251, 1871, 3221, 1291, 2791, 1621, 3257, 1583, 3709, 2503, 2371, 1951, 2591,
    1187, 3251, 1171, 2377, 1523, 3719, 1523, 2347, 2791, 3181, 1621, 2843, 1193, 3137, 2137, 3187, 1783, 2357, 1571, 2543, 1531, 2791, 1307, 3803,
    1523, 3067, 1783, 2551, 1871, 2621, 2087, 2371, 2347, 2803, 1187, 4229, 2003, 2377, 2221, 3271, 1531, 2381, 1583, 2843, 2467, 3067, 1193, 4259,
    1901, 2423, 2131, 2851, 1783, 4703, 2003, 2887, 2473, 3181, 1291, 4481, 1907, 3083, 1447, 3187, 1753, 3779, 2753, 2441, 2131, 3319, 1597, 2903,
    2357, 2843, 1933, 2677, 1663, 4229, 1901, 3203, 2137, 2851, 1993, 2423, 1667, 2677, 1753, 2887, 1901, 3779, 1307, 3631, 2371, 2467, 1447, 2927,
    1823, 2621, 2851, 2473, 1237, 2441, 1571, 2903, 1993, 2707, 1823, 3989, 3257, 2633, 1471, 3583, 1831, 3803, 2063, 2707, 2503, 2887, 1621, 2711,
    1571, 3923, 1831, 3373, 1447, 3389, 1583, 2467, 2161, 2503, 1697, 3923, 1823, 2473, 1237, 2137]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check9473 : witnessCheck certifiedMask zeroList 9473 values9473 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window9473 (n : ℕ) (hlo : 9473 ≤ n) (hhi : n < 9729)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check9473 (by omega) hlo (by simpa [values9473] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values9729 : List ℕ := [2903, 4019, 2591, 3181, 3571, 3181, 1471, 3923, 1373, 3187, 1783, 3187, 1831, 4259, 2027, 2153, 1597, 2677, 1373, 4229, 2063, 2927, 3181, 2161,
    2137, 2753, 1667, 2503, 2137, 2767, 2213, 3881, 2381, 2543, 2131, 3643, 1471, 4283, 1487, 2767, 1933, 2551, 1951, 3221, 2381, 3203, 2137, 2707,
    1783, 2777, 2633, 2711, 1951, 2791, 1831, 3881, 1607, 2707, 1993, 3319, 2153, 2711, 2621, 2791, 1621, 2803, 1621, 2543, 1103, 3719, 1993, 3331,
    1291, 3251, 1667, 2213, 1951, 4903, 1523, 3257, 3083, 2591, 1741, 2221, 1621, 4013, 1373, 3643, 2767, 4339, 1823, 3491, 1871, 2753, 1531, 3001,
    1117, 3923, 2357, 2237, 3373, 3709, 2711, 2753, 1307, 2243, 1291, 2767, 1123, 3389, 1523, 2621, 2161, 2851, 1697, 2591, 1901, 2767, 2017, 4159,
    1753, 4409, 2081, 2633, 2161, 3433, 1531, 2777, 1823, 3389, 3319, 2791, 2221, 4481, 1697, 3691, 1993, 1933, 1307, 3989, 1523, 2791, 4339, 2803,
    1831, 2621, 2003, 3083, 1663, 2287, 1663, 4079, 1901, 2803, 2221, 1951, 1447, 2633, 1667, 2887, 1993, 3067, 2221, 3719, 1871, 2903, 1447, 2677,
    1153, 3137, 2903, 3571, 3499, 2311, 1571, 2903, 1667, 3083, 2287, 2287, 1783, 3461, 3719, 2843, 2017, 2293, 1871, 4013, 2063, 2927, 1933, 2851,
    2221, 2843, 1901, 3373, 2221, 1993, 1153, 2927, 2153, 1997, 1741, 2311, 1171, 3881, 1571, 2003, 2017, 2347, 2063, 3389, 2591, 3181, 1471, 3373,
    1697, 2903, 1697, 2357, 2503, 2017, 1741, 3779, 1871, 3803, 1597, 2887, 2027, 4079, 1583, 2027, 2221, 2371, 1171, 2711, 1187, 2887, 2293, 2347,
    2243, 2927, 2711, 2381, 1447, 3181, 1487, 3803, 1193, 2357, 1663, 3187, 1951, 2903, 3137, 3331]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check9729 : witnessCheck certifiedMask zeroList 9729 values9729 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window9729 (n : ℕ) (hlo : 9729 ≤ n) (hhi : n < 9985)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check9729 (by omega) hlo (by simpa [values9729] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values9985 : List ℕ := [1471, 2767, 1597, 3659, 1583, 3779, 1831, 2371, 2237, 4283, 1187, 2063, 2707, 2377, 1373, 4481, 2081, 2381, 1621, 3181, 1831, 2753, 1193, 3709,
    3583, 2791, 1471, 3251, 1901, 2081, 1783, 4903, 1487, 3257, 2753, 2087, 1471, 2803, 1831, 4493, 1907, 3203, 2293, 4159, 1993, 2777, 2081, 2441,
    1741, 3691, 1621, 4703, 1523, 3709, 1933, 3571, 1871, 3389, 1487, 2423, 2551, 4423, 1523, 3719, 2003, 3257, 3331, 3499, 1487, 3881, 2237, 2803,
    1753, 2467, 1753, 4259, 3779, 2441, 1531, 2131, 1237, 4013, 1823, 3067, 2293, 2137, 1871, 4019, 1997, 3083, 1951, 4513, 1753, 3779, 2903, 3001,
    3001, 4441, 1831, 3083, 1871, 2153, 1663, 2467, 1523, 4691, 4079, 3331, 2287, 2161, 1237, 2843, 2027, 4019, 2803, 3631, 1901, 3803, 1871, 2851,
    1531, 2887, 1993, 3659, 2243, 3067, 1831, 3319, 1447, 3461, 1523, 4073, 1783, 2707, 1663, 4409, 3659, 2711, 2161, 2503, 1523, 3083, 1667, 3137,
    2803, 3709, 1531, 3803, 1571, 2543, 1741, 3067, 1783, 3137, 1103, 2887, 1531, 2551, 1571, 3491, 1901, 2213, 1447, 2467, 1663, 3389, 3221, 3083,
    2137, 2221, 1237, 2903, 1373, 3709, 1753, 3691, 1471, 3083, 1871, 2543, 1933, 3373, 1117, 3719, 2063, 2237, 3709, 2551, 1291, 4691, 1907, 2243,
    2137, 2767, 1123, 2927, 2381, 2591, 2371, 2503, 1571, 4013, 1697, 2777, 2803, 4111, 1871, 4019, 1487, 3203, 1471, 3373, 1823, 4679, 1823, 3779,
    1951, 2791, 1291, 3203, 1307, 3137, 2017, 4339, 1583, 3659, 1571, 2591, 1831, 2803, 1607, 3137, 1697, 3919, 1783, 2287, 1571, 3221, 1901, 2543,
    2161, 2293, 1487, 3779, 2903, 3187, 1951, 2551, 1621, 4523, 1307, 3583, 1597, 4159, 1153, 3881]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check9985 : witnessCheck certifiedMask zeroList 9985 values9985 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window9985 (n : ℕ) (hlo : 9985 ≤ n) (hhi : n < 10241)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check9985 (by omega) hlo (by simpa [values9985] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem positivebatch03_sound (n : ℕ) (hlo : 7681 ≤ n) (hhi : n < 10241)
    (hn : n ∉ listed) : a n ≠ 0 := by
  by_cases h7937 : n < 7937
  · exact window7681 n (by omega) (by omega) hn
  by_cases h8193 : n < 8193
  · exact window7937 n (by omega) (by omega) hn
  by_cases h8449 : n < 8449
  · exact window8193 n (by omega) (by omega) hn
  by_cases h8705 : n < 8705
  · exact window8449 n (by omega) (by omega) hn
  by_cases h8961 : n < 8961
  · exact window8705 n (by omega) (by omega) hn
  by_cases h9217 : n < 9217
  · exact window8961 n (by omega) (by omega) hn
  by_cases h9473 : n < 9473
  · exact window9217 n (by omega) (by omega) hn
  by_cases h9729 : n < 9729
  · exact window9473 n (by omega) (by omega) hn
  by_cases h9985 : n < 9985
  · exact window9729 n (by omega) (by omega) hn
  exact window9985 n (by omega) (by omega) hn


end A278341Finite

namespace A278341Finite

open OMA.S_oeis_a278341


set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values10241 : List ℕ := [2081, 2621, 1621, 2311, 1583, 3203, 2063, 3257, 3499, 3181, 1901, 3251, 2087, 2633, 2221, 3187, 1607, 3257, 3083, 3181, 1951, 2851, 1291, 3221,
    1523, 3187, 1753, 2677, 2843, 3719, 1901, 2591, 1597, 4153, 1171, 4793, 2063, 3919, 2473, 2347, 1531, 3203, 1607, 3461, 1621, 3067, 1933, 3989,
    3701, 2357, 2551, 3499, 1607, 3251, 1307, 3643, 2293, 2677, 1523, 3221, 2441, 2621, 2707, 2371, 1447, 4493, 1187, 4229, 2803, 2377, 1621, 3659,
    1871, 2381, 1531, 4273, 1663, 3989, 1193, 3067, 1621, 3331, 1951, 4523, 1667, 3257, 1663, 2707, 1753, 3251, 2441, 2711, 2017, 4903, 1667, 3083,
    1373, 2927, 2503, 3271, 2131, 4013, 2237, 2753, 1993, 3583, 1993, 3989, 2003, 3271, 1951, 4273, 1471, 3701, 1901, 2423, 2707, 2677, 1783, 4481,
    1571, 3319, 2017, 3373, 1907, 4793, 1373, 2777, 1663, 4159, 1951, 3719, 1901, 2441, 2161, 3583, 1667, 4019, 2633, 3389, 2851, 2791, 2027, 4481,
    1487, 4903, 2287, 2707, 1783, 3137, 4229, 2711, 2017, 2803, 1571, 4493, 2027, 2777, 2293, 2467, 2161, 4073, 1667, 3643, 1663, 2473, 1237, 4079,
    1823, 3331, 3001, 2791, 1597, 4703, 1997, 3373, 1933, 4339, 1583, 3659, 2711, 3203, 1831, 2803, 1831, 4523, 1373, 4549, 2473, 4951, 2371, 3389,
    1607, 2753, 1993, 2503, 1697, 3989, 1823, 3187, 3181, 2851, 1997, 4391, 2441, 4273, 1597, 2767, 2753, 4931, 2381, 3373, 1951, 3631, 1831, 3203,
    1523, 2777, 3499, 4339, 1621, 3461, 1697, 2843, 2293, 3643, 1607, 3389, 1823, 3251, 2791, 2791, 1531, 3221, 2003, 2543, 2287, 2887, 2153, 3719,
    3491, 3491, 1741, 2551, 1447, 4583, 2063, 4019, 2293, 3271, 2081, 3491, 3461, 2903, 1621, 4153]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check10241 : witnessCheck certifiedMask zeroList 10241 values10241 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window10241 (n : ℕ) (hlo : 10241 ≤ n) (hhi : n < 10497)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check10241 (by omega) hlo (by simpa [values10241] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values10497 : List ℕ := [1753, 3719, 3203, 3499, 2311, 3433, 1871, 3251, 1871, 4943, 1753, 2887, 2473, 3257, 4019, 3433, 2791, 3691, 1291, 4703, 2087, 2927, 1933, 4159,
    1871, 4073, 2027, 2591, 1741, 4903, 2237, 4079, 2243, 3461, 3271, 2851, 1471, 3491, 1871, 4493, 1993, 3319, 1993, 3461, 4019, 3499, 2371, 4423,
    1663, 4493, 1307, 2927, 1753, 3331, 1741, 5021, 1571, 2621, 1951, 4513, 1783, 3779, 2003, 3491, 1741, 3571, 1471, 3803, 1487, 2633, 1783, 2887,
    2473, 3491, 2441, 3319, 2137, 3583, 1447, 3923, 1583, 3499, 1663, 4111, 1901, 3803, 2081, 2903, 1753, 4423, 1667, 4229, 2213, 4019, 2131, 3001,
    1907, 4691, 1487, 3803, 2347, 3187, 2213, 4889, 2381, 3779, 2137, 4261, 1597, 4703, 1907, 2927, 1783, 2677, 2081, 4283, 1697, 3203, 2221, 4273,
    2137, 4259, 2753, 4259, 2131, 3001, 1471, 4073, 1607, 3373, 1933, 4159, 1933, 4079, 2081, 3221, 2137, 3643, 1783, 4583, 1523, 4339, 1993, 2707,
    2381, 3389, 2087, 2711, 1783, 4093, 1697, 4259, 2153, 3571, 2131, 3433, 1531, 4481, 1487, 4493, 2377, 3067, 1933, 3659, 2591, 3251, 1831, 4093,
    1951, 4013, 1523, 3257, 3373, 4549, 3221, 4019, 2441, 3083, 2311, 4513, 2063, 4229, 1373, 3461, 1951, 3001, 1531, 3923, 2237, 2753, 2017, 3067,
    1823, 4391, 2621, 3691, 3001, 4273, 1951, 4523, 2063, 3919, 3499, 2767, 1741, 3659, 2711, 3083, 1831, 4153, 2027, 4259, 2543, 2777, 2131, 3643,
    2081, 3461, 1823, 3923, 2503, 3499, 2803, 3719, 2441, 3643, 2137, 2791, 1753, 4073, 1523, 3137, 4093, 3319, 1831, 4079, 1571, 3691, 1741, 2803,
    1663, 3659, 3779, 4441, 1831, 3331, 1531, 3491, 1667, 3923, 1993, 3067, 1993, 3989, 2441, 3499]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check10497 : witnessCheck certifiedMask zeroList 10497 values10497 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window10497 (n : ℕ) (hlo : 10497 ≤ n) (hhi : n < 10753)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check10497 (by omega) hlo (by simpa [values10497] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values10753 : List ℕ := [2677, 5113, 1997, 4583, 1583, 3137, 1753, 3691, 2441, 3719, 1571, 3083, 1993, 4423, 2003, 3989, 2003, 3691, 2161, 3181, 1997, 4013, 2153, 2843,
    2803, 3187, 1993, 3701, 3221, 3989, 3187, 2851, 1597, 4733, 1583, 3709, 3433, 3571, 2161, 4013, 1901, 3203, 2017, 2467, 2017, 3719, 2003, 3389,
    2221, 2473, 1237, 3803, 1607, 4013, 2377, 3187, 1993, 4259, 1871, 3221, 2017, 4261, 1597, 5333, 1997, 3137, 1783, 2887, 1871, 3779, 1571, 3203,
    2137, 4273, 1447, 4259, 2003, 4259, 2131, 2503, 1621, 4073, 1607, 2903, 2467, 4759, 2633, 4079, 2381, 3221, 2137, 3433, 1901, 3803, 1583, 3257,
    2473, 3631, 3221, 4073, 2711, 4093, 2677, 4093, 1907, 3779, 2153, 2927, 3571, 3181, 1621, 4691, 1823, 4073, 1933, 3187, 3083, 4481, 1901, 2543,
    2161, 4111, 1471, 4703, 2027, 3257, 3433, 2551, 1831, 3803, 1907, 3203, 2293, 4093, 2063, 3389, 2063, 4111, 2161, 3271, 1697, 3923, 1607, 3643,
    2707, 5419, 1823, 5021, 2711, 3221, 1951, 4111, 2063, 4733, 1487, 4339, 1933, 3319, 1291, 3659, 2381, 3923, 1831, 4093, 1663, 5399, 2063, 2591,
    2311, 3331, 1621, 3881, 1667, 4273, 2137, 3709, 2293, 4481, 2621, 3251, 2287, 3001, 1933, 4283, 2087, 3257, 2803, 3319, 2081, 4391, 1307, 3691,
    1933, 4153, 1663, 3989, 2063, 2621, 2311, 3271, 1997, 3701, 1667, 4793, 1993, 5479, 2153, 3461, 1871, 2633, 2287, 3373, 1997, 3923, 2087, 4889,
    3583, 4549, 1951, 3719, 2381, 4423, 2161, 4153, 1783, 4019, 1523, 3389, 1741, 3571, 2311, 4013, 1697, 4943, 1993, 3919, 2473, 3491, 3221, 3923,
    2017, 3373, 1531, 4943, 2003, 3499, 2473, 3067, 2791, 3923, 2441, 4013, 1753, 2677, 1663, 4229]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check10753 : witnessCheck certifiedMask zeroList 10753 values10753 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window10753 (n : ℕ) (hlo : 10753 ≤ n) (hhi : n < 11009)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check10753 (by omega) hlo (by simpa [values10753] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values11009 : List ℕ := [2423, 3389, 2221, 3331, 2027, 4013, 1667, 3083, 2767, 4549, 2423, 4019, 1901, 3803, 2131, 3433, 2017, 2903, 2237, 5189, 1993, 4951, 2791, 3779,
    1907, 4273, 2017, 2707, 1997, 4079, 2243, 2711, 2131, 3631, 2237, 4073, 2027, 4283, 2803, 3499, 2003, 2927, 2591, 3461, 2137, 3373, 1753, 3803,
    1823, 3989, 2503, 5419, 2381, 4019, 1997, 4073, 1471, 4273, 1907, 3989, 2153, 3137, 2311, 4951, 1741, 4073, 1373, 4283, 2017, 4999, 2213, 4079,
    2621, 2753, 2161, 4093, 1933, 3803, 2753, 4019, 2803, 3499, 2311, 4013, 2441, 4093, 2221, 2767, 1487, 4019, 1583, 3881, 2161, 3691, 1741, 4931,
    2381, 2777, 2467, 5419, 2473, 5399, 2621, 3491, 2017, 3181, 1783, 4073, 2063, 4159, 1933, 2791, 1951, 4079, 2027, 3001, 2287, 5563, 1597, 4679,
    2153, 3631, 2371, 2803, 2027, 3881, 2357, 3203, 2293, 3919, 2243, 4691, 3491, 3461, 2287, 4153, 1823, 4493, 1607, 4079, 1933, 4159, 2381, 4073,
    1871, 3221, 1951, 5113, 1783, 3659, 3989, 4159, 1831, 3571, 1741, 3881, 2087, 4513, 2677, 5479, 1523, 4391, 0, 2843, 2311, 3583, 1621, 3923,
    2777, 4229, 2503, 2851, 2441, 4733, 2357, 3251, 1531, 4423, 1753, 4229, 2213, 3067, 2311, 3571, 2311, 5021, 1823, 4153, 3709, 2767, 3203, 3701,
    3221, 3919, 2221, 3271, 1993, 3083, 2423, 2777, 3643, 4261, 1831, 5333, 1901, 3803, 2707, 2887, 2087, 3719, 2213, 4229, 2131, 2791, 1447, 5171,
    1907, 4493, 2287, 4159, 2803, 4229, 2081, 2903, 2131, 2803, 2221, 4583, 1823, 4019, 1993, 3691, 1871, 3989, 2087, 4273, 2137, 4423, 1783, 4679,
    2213, 3659, 3181, 3319, 1831, 4283, 2153, 2927, 2677, 3709, 1663, 3137, 2591, 4261, 2131, 3331]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check11009 : witnessCheck certifiedMask zeroList 11009 values11009 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window11009 (n : ℕ) (hlo : 11009 ≤ n) (hhi : n < 11265)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check11009 (by omega) hlo (by simpa [values11009] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values11265 : List ℕ := [1571, 4013, 1667, 3719, 1993, 5431, 1471, 3989, 2027, 2843, 2137, 4513, 1933, 3779, 2243, 3659, 2161, 2851, 1831, 4283, 2357, 4493, 2017, 4339,
    1583, 4931, 1871, 3701, 2161, 4951, 2371, 4013, 2153, 4079, 3643, 3709, 1901, 3803, 1487, 3181, 2131, 3373, 2027, 4229, 2243, 3187, 2371, 3631,
    1907, 5501, 2381, 4273, 1597, 2887, 2293, 4931, 2621, 3389, 2161, 3643, 1447, 3203, 1697, 3779, 3319, 3001, 2131, 4079, 1871, 2903, 2287, 4513,
    1607, 4259, 4079, 3659, 2131, 4273, 1831, 3221, 2063, 4093, 2293, 5479, 2153, 4391, 1901, 3803, 2137, 4621, 2311, 4073, 3203, 2927, 3433, 4999,
    3181, 4079, 1871, 4111, 1621, 3433, 2287, 4409, 2903, 3779, 3319, 3691, 1471, 3251, 1523, 4093, 4903, 4159, 2063, 3257, 2081, 3701, 2311, 4621,
    2153, 4733, 2633, 4999, 3433, 3709, 1531, 4391, 1901, 3271, 2371, 3067, 1993, 5519, 2423, 3719, 1951, 4831, 2467, 5501, 1487, 4153, 2377, 4339,
    2063, 4409, 3659, 3083, 2221, 4423, 1741, 2843, 2003, 3919, 2803, 4951, 2791, 3923, 1871, 2851, 3373, 2887, 2087, 3257, 2543, 3881, 2551, 3001,
    1447, 4391, 1907, 4153, 2767, 2707, 1753, 4481, 3221, 2711, 2221, 4621, 2017, 4793, 2357, 4229, 1663, 5581, 1951, 4409, 2441, 3331, 2347, 4903,
    1667, 4679, 4013, 2887, 2551, 4513, 2551, 4493, 2027, 2927, 1447, 3919, 2213, 4391, 1571, 3881, 2347, 4903, 2237, 2903, 1373, 4259, 3373, 4261,
    1471, 4229, 1901, 2753, 1993, 3067, 1933, 3989, 3923, 3319, 2551, 4273, 1531, 4493, 1583, 3373, 1663, 2767, 1783, 2927, 2711, 3083, 2371, 3571,
    1667, 5333, 2357, 2777, 2803, 3181, 2221, 3389, 1487, 3083, 1471, 3187, 1697, 4019, 3203, 4441]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check11265 : witnessCheck certifiedMask zeroList 11265 values11265 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window11265 (n : ℕ) (hlo : 11265 ≤ n) (hhi : n < 11521)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check11265 (by omega) hlo (by simpa [values11265] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values11521 : List ℕ := [2221, 2791, 1597, 4481, 2153, 4273, 2137, 5449, 2243, 5171, 3491, 3203, 2017, 2803, 1993, 4283, 2063, 3989, 3373, 3001, 2161, 4259, 1607, 3373,
    2131, 2707, 1487, 5189, 2753, 2711, 2551, 4759, 2027, 4583, 2003, 3137, 2137, 4339, 2153, 3389, 1571, 3881, 3187, 3631, 1697, 4283, 4283, 3137,
    3319, 4159, 1621, 4073, 1571, 2843, 2161, 3643, 1993, 4079, 1823, 3251, 2311, 2851, 1951, 3461, 1373, 3257, 2293, 2347, 2153, 5021, 3659, 2753,
    2311, 4831, 1831, 4943, 1583, 2357, 2473, 3181, 1531, 4523, 2027, 3433, 1741, 2767, 1993, 3389, 2423, 3989, 3691, 2371, 1597, 3491, 1187, 2777,
    2287, 2377, 1523, 5171, 3989, 2381, 2311, 3691, 1447, 4583, 1193, 4079, 1753, 2791, 2591, 3461, 1607, 2903, 1531, 4903, 2543, 4679, 2423, 3067,
    3691, 2803, 2287, 4391, 1607, 5483, 3583, 3319, 2803, 4679, 2591, 3221, 1741, 4831, 1663, 3083, 2543, 2927, 2503, 3331, 1621, 3491, 1667, 2423,
    2293, 4903, 1993, 4889, 2423, 3251, 2551, 4261, 1471, 4391, 1871, 3137, 1753, 5839, 2213, 3461, 1571, 2441, 2677, 4093, 2137, 4013, 2003, 3257,
    1783, 2851, 2311, 4019, 2237, 3571, 2221, 4903, 2467, 5399, 3719, 4019, 1741, 3271, 2377, 4703, 1487, 3583, 2017, 2467, 2213, 3137, 2081, 3779,
    2371, 2473, 1237, 5813, 2063, 3389, 3919, 3181, 2381, 4679, 1697, 4441, 1753, 2887, 2027, 4229, 2843, 4759, 3271, 3001, 1447, 4481, 1901, 3803,
    1783, 3319, 1583, 5171, 3491, 2903, 2371, 2503, 1663, 4073, 1907, 4679, 3583, 3319, 2591, 4079, 1607, 3181, 2377, 4513, 1663, 4259, 3659, 3187,
    2131, 3331, 2347, 4481, 1667, 2927, 1597, 4549, 1823, 4691, 4889, 4273, 2137, 4093, 2677, 3203]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check11521 : witnessCheck certifiedMask zeroList 11521 values11521 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window11521 (n : ℕ) (hlo : 11521 ≤ n) (hhi : n < 11777)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check11521 (by omega) hlo (by simpa [values11521] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values11777 : List ℕ := [1523, 4229, 2803, 4159, 1471, 3659, 2081, 2543, 1783, 5623, 1607, 5399, 3083, 3251, 3499, 2551, 1531, 3221, 2087, 3257, 2377, 3067, 1933, 5021,
    4079, 3583, 2677, 3373, 2153, 4523, 2063, 3389, 3319, 3271, 1741, 4733, 1487, 3083, 1621, 4093, 1823, 5519, 2543, 3389, 2161, 4273, 1291, 3251,
    1697, 4153, 2287, 3499, 2293, 3257, 2381, 2591, 1831, 4111, 1753, 4583, 2213, 4339, 2293, 3001, 2311, 3719, 2081, 3271, 3067, 5113, 2087, 4889,
    2063, 3631, 3331, 3433, 2131, 5801, 1307, 3923, 2287, 3319, 2843, 4889, 3221, 2621, 2551, 3433, 1663, 4583, 2753, 3137, 2293, 3331, 2161, 3701,
    1571, 2633, 2311, 4153, 2767, 3659, 2543, 3461, 1831, 4159, 2131, 5333, 1523, 5333, 3433, 4339, 2423, 3719, 2711, 3319, 2467, 4273, 1783, 2927,
    1583, 4679, 1663, 3571, 1531, 3779, 4943, 3331, 2311, 3067, 1667, 4409, 2543, 3491, 1471, 3181, 1741, 4943, 2423, 5573, 2473, 2677, 1993, 3701,
    3221, 3083, 2677, 4513, 1597, 3803, 1997, 3389, 3499, 3499, 3691, 4259, 1697, 3203, 2131, 5113, 1753, 3719, 2003, 4259, 2221, 4261, 1487, 4691,
    1607, 3373, 2137, 2707, 2803, 3779, 2441, 2711, 3631, 4273, 2137, 4283, 2357, 4409, 3583, 3631, 1871, 3389, 3137, 4283, 2503, 5623, 1697, 4889,
    2903, 3001, 2791, 3433, 1621, 3803, 1823, 3137, 2347, 4759, 2153, 4481, 1571, 3251, 2707, 4261, 1783, 4703, 1373, 3257, 1933, 3571, 1831, 4493,
    2711, 2753, 2161, 4273, 1783, 3779, 2633, 3461, 2851, 3271, 2161, 3881, 1583, 3433, 2377, 2767, 3499, 4931, 0, 4079, 2467, 3583, 1523, 4733,
    2213, 2777, 3319, 3181, 1741, 3803, 2237, 5813, 1951, 3187, 2633, 4019, 2153, 3491, 1531, 2791]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check11777 : witnessCheck certifiedMask zeroList 11777 values11777 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window11777 (n : ℕ) (hlo : 11777 ≤ n) (hhi : n < 12033)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check11777 (by omega) hlo (by simpa [values11777] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values12033 : List ℕ := [1597, 3461, 2243, 3067, 1933, 3499, 3709, 5711, 4229, 3203, 2017, 2803, 1753, 3923, 2213, 3719, 2503, 3319, 2551, 3083, 1607, 5011, 1741, 0,
    1663, 0, 2063, 3221, 2551, 3331, 2027, 3491, 1667, 5333, 2707, 4999, 3083, 5501, 1871, 3499, 1951, 3643, 2503, 4793, 1823, 3659, 1753, 5011,
    1621, 4073, 3221, 2843, 1933, 4153, 2543, 4079, 2423, 3251, 2851, 2851, 1831, 3923, 2081, 3257, 3583, 4549, 2213, 3881, 2441, 4093, 2551, 3373,
    1783, 3137, 2087, 3779, 1993, 3271, 1571, 3989, 3137, 4391, 2221, 5563, 1997, 3257, 3803, 3389, 1951, 3583, 2221, 5573, 1697, 5333, 3373, 2887,
    2003, 5171, 1901, 3271, 2677, 4513, 1447, 4013, 3257, 3719, 1783, 3709, 2591, 3923, 1907, 2903, 2551, 4423, 2237, 5189, 2213, 3181, 2791, 5419,
    2371, 4481, 2237, 3187, 1993, 3319, 2243, 3989, 1871, 4153, 1597, 3433, 1663, 4493, 2243, 2927, 3319, 3331, 2081, 3203, 1667, 4493, 2707, 5623,
    2003, 4679, 3779, 3319, 2551, 3643, 1471, 4013, 1823, 4513, 1663, 4549, 2473, 3221, 2621, 3331, 2347, 4261, 1667, 4073, 2237, 3659, 2473, 5839,
    1831, 4079, 3257, 3631, 1993, 4273, 2137, 3989, 2243, 3779, 1621, 3373, 1741, 4931, 1487, 3643, 2467, 4999, 1823, 3251, 1901, 3491, 2887, 5431,
    2003, 3257, 2903, 3389, 2473, 3499, 1951, 3659, 1697, 3373, 1831, 4513, 1753, 4019, 2153, 3271, 2371, 3001, 2311, 4073, 1907, 4523, 2287, 3709,
    2063, 3389, 2591, 3923, 2017, 5011, 1697, 4583, 2423, 3719, 2293, 4621, 2311, 5483, 2357, 3691, 3181, 3373, 2293, 4259, 2753, 4261, 2131, 3433,
    2027, 3701, 2903, 4153, 3187, 0, 3319, 5501, 1871, 3389, 2137, 6121, 1933, 4583, 1523, 3319]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check12033 : witnessCheck certifiedMask zeroList 12033 values12033 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window12033 (n : ℕ) (hlo : 12033 ≤ n) (hhi : n < 12289)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check12033 (by omega) hlo (by simpa [values12033] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values12289 : List ℕ := [2293, 5869, 2371, 3719, 2441, 3433, 1663, 5563, 1783, 4079, 2753, 3331, 3001, 3571, 1531, 5021, 2357, 4583, 3067, 3067, 2293, 5531, 2381, 3881,
    2677, 3583, 1871, 2903, 2777, 3779, 3373, 5011, 1741, 3461, 1997, 3083, 2311, 3433, 2767, 5879, 2543, 3491, 2161, 5113, 1951, 5333, 2003, 5573,
    3583, 3499, 2543, 2927, 1901, 3373, 1741, 4621, 1753, 6173, 2777, 4019, 3319, 3919, 3331, 3491, 1907, 3461, 1471, 4423, 2473, 3389, 2213, 3499,
    2791, 3631, 1697, 4691, 3803, 5113, 1753, 5419, 2543, 5399, 2711, 4153, 2707, 3643, 1741, 3803, 1823, 3137, 3499, 4759, 2081, 4259, 1571, 3491,
    2131, 5563, 1487, 4889, 3719, 3659, 3001, 3499, 1831, 4691, 2357, 4273, 2137, 4759, 1753, 4229, 2381, 3433, 3691, 5581, 1783, 4283, 1583, 3989,
    5419, 3571, 2551, 5333, 1997, 3001, 2371, 5623, 1993, 4409, 2243, 3881, 3271, 3181, 2371, 5171, 1997, 4493, 1783, 3187, 2153, 3461, 2441, 3571,
    2131, 5641, 1597, 4733, 2003, 4019, 1933, 3709, 1951, 4943, 2381, 3203, 2137, 4513, 2843, 4229, 2843, 3719, 1741, 4831, 2017, 3881, 1607, 4523,
    2377, 3919, 1523, 3491, 2621, 3221, 2851, 3571, 2017, 4793, 2423, 3499, 4093, 3631, 3001, 5189, 1871, 4793, 1531, 3583, 2153, 4259, 2843, 3067,
    2131, 3643, 1621, 5441, 1823, 5813, 4513, 4159, 3389, 4481, 2081, 3251, 2137, 4903, 2243, 3083, 2543, 3257, 3499, 4951, 1831, 4283, 2087, 3643,
    2503, 6163, 1823, 3659, 2633, 3779, 1831, 3271, 2551, 4391, 3701, 4583, 3319, 5449, 2293, 3659, 2441, 4513, 1831, 3631, 1993, 5483, 2423, 3989,
    3499, 3691, 2791, 4409, 1901, 3803, 1783, 3643, 2473, 0, 1823, 3571, 2161, 4111, 3631, 5501]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check12289 : witnessCheck certifiedMask zeroList 12289 values12289 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window12289 (n : ℕ) (hlo : 12289 ≤ n) (hhi : n < 12545)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check12289 (by omega) hlo (by simpa [values12289] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values12545 : List ℕ := [1907, 4423, 3187, 3709, 2213, 3137, 2621, 3583, 2791, 4621, 1571, 5903, 2063, 3709, 1993, 3319, 3499, 3701, 2441, 4441, 2221, 3433, 1663, 3719,
    2423, 3709, 3001, 3331, 2017, 5531, 1667, 4903, 2767, 4159, 1583, 3719, 1871, 4943, 2287, 3691, 2441, 4013, 2927, 4259, 3709, 4159, 1871, 4019,
    2027, 3181, 2293, 6043, 1933, 5519, 2903, 3187, 2551, 3709, 1871, 4481, 2087, 4903, 1597, 3499, 2243, 4391, 3461, 3643, 2221, 3373, 1741, 3203,
    2927, 3779, 2473, 4999, 3271, 6053, 2777, 3491, 2791, 4903, 1607, 3659, 2903, 3389, 1831, 3499, 1951, 3221, 1697, 4513, 2467, 4999, 1753, 3779,
    1901, 3803, 3571, 4903, 2213, 4073, 2357, 4229, 2473, 3919, 1901, 3803, 1907, 3923, 1621, 4423, 2243, 5879, 2213, 3691, 2221, 5113, 1901, 3251,
    2063, 4093, 2707, 4339, 2473, 3257, 3491, 3779, 2851, 3433, 1783, 3137, 2543, 3709, 2503, 3571, 1571, 5399, 3701, 3271, 2803, 6343, 2377, 3719,
    4523, 4259, 3181, 3583, 2131, 4523, 1901, 3803, 2287, 4159, 1783, 4481, 2081, 3461, 2347, 3571, 1583, 4583, 1907, 5399, 2293, 5641, 1871, 4493,
    2087, 4283, 1933, 3583, 1993, 6329, 2243, 3181, 3181, 4999, 1741, 5021, 1997, 3187, 1933, 5419, 2503, 3881, 2591, 3319, 1597, 5011, 2081, 5483,
    2003, 4409, 1663, 3499, 1951, 3203, 3137, 3331, 2287, 4513, 1667, 3779, 2753, 4019, 1951, 3643, 1607, 4583, 1823, 4523, 2293, 3919, 1933, 3221,
    3461, 3923, 1951, 3631, 2017, 5483, 2543, 3659, 3433, 4339, 1831, 3803, 2591, 3881, 2551, 3643, 2767, 6329, 1823, 3919, 1621, 4549, 1907, 3923,
    2027, 3373, 2767, 5479, 2543, 3251, 2621, 3659, 2287, 5113, 1831, 3257, 2777, 4259, 3373, 3691]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check12545 : witnessCheck certifiedMask zeroList 12545 values12545 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window12545 (n : ℕ) (hlo : 12545 ≤ n) (hhi : n < 12801)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check12545 (by omega) hlo (by simpa [values12545] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem positivebatch04_sound (n : ℕ) (hlo : 10241 ≤ n) (hhi : n < 12801)
    (hn : n ∉ listed) : a n ≠ 0 := by
  by_cases h10497 : n < 10497
  · exact window10241 n (by omega) (by omega) hn
  by_cases h10753 : n < 10753
  · exact window10497 n (by omega) (by omega) hn
  by_cases h11009 : n < 11009
  · exact window10753 n (by omega) (by omega) hn
  by_cases h11265 : n < 11265
  · exact window11009 n (by omega) (by omega) hn
  by_cases h11521 : n < 11521
  · exact window11265 n (by omega) (by omega) hn
  by_cases h11777 : n < 11777
  · exact window11521 n (by omega) (by omega) hn
  by_cases h12033 : n < 12033
  · exact window11777 n (by omega) (by omega) hn
  by_cases h12289 : n < 12289
  · exact window12033 n (by omega) (by omega) hn
  by_cases h12545 : n < 12545
  · exact window12289 n (by omega) (by omega) hn
  exact window12545 n (by omega) (by omega) hn


end A278341Finite

namespace A278341Finite

open OMA.S_oeis_a278341


set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values12801 : List ℕ := [2131, 3389, 2237, 4073, 2293, 5563, 1697, 6359, 2543, 3271, 3181, 3571, 2137, 4691, 2243, 3923, 2347, 3709, 2293, 3389, 2591, 4283, 3187, 3583,
    1697, 4703, 2543, 3719, 4153, 5281, 3181, 4259, 1997, 3701, 1933, 4903, 2357, 3989, 3083, 4409, 2311, 3709, 1997, 5171, 2003, 3433, 1993, 3187,
    2803, 3881, 1871, 3719, 2677, 4423, 1597, 4283, 2063, 3319, 2803, 4441, 2161, 4013, 2591, 3203, 1663, 5623, 2003, 4019, 3719, 3331, 1951, 3631,
    1667, 3461, 1607, 4943, 2377, 4339, 1993, 4019, 2621, 3221, 2017, 3643, 2357, 4523, 1823, 3779, 2803, 4159, 2441, 3461, 2027, 5171, 1741, 6163,
    2927, 4679, 2003, 3659, 3271, 5281, 1621, 3491, 2087, 4013, 4339, 5689, 3373, 4691, 1901, 3251, 1741, 6121, 2027, 4793, 2243, 3257, 1753, 5281,
    2711, 3491, 1907, 4493, 2377, 6163, 2017, 3389, 2843, 3499, 3181, 3271, 1697, 4073, 1901, 3803, 1753, 5869, 2503, 4079, 3389, 3701, 2467, 4513,
    2621, 4583, 1907, 4409, 2293, 3709, 2311, 4733, 4691, 4093, 1993, 6163, 3067, 3989, 3083, 3719, 2371, 4423, 1997, 4391, 2063, 4073, 3319, 4549,
    2423, 4679, 2711, 3433, 2377, 5563, 1933, 5333, 3203, 4759, 1783, 3319, 2221, 4013, 1871, 3571, 2311, 4093, 1663, 4019, 2633, 3881, 3271, 3331,
    2131, 4703, 1667, 3583, 1783, 4159, 1933, 3461, 2081, 3571, 2017, 4111, 2137, 5333, 2633, 4159, 3919, 5419, 1951, 4793, 2087, 3583, 2221, 6343,
    2293, 5519, 2063, 3779, 1741, 5281, 2027, 4733, 2243, 4793, 2677, 3919, 3433, 3491, 4259, 3923, 2371, 3373, 1951, 5333, 2153, 3499, 3433, 4621,
    2311, 4073, 1901, 3631, 1753, 4153, 2237, 4079, 2903, 3389, 3331, 3919, 2161, 4481, 1697, 3643]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check12801 : witnessCheck certifiedMask zeroList 12801 values12801 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window12801 (n : ℕ) (hlo : 12801 ≤ n) (hhi : n < 13057)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check12801 (by omega) hlo (by simpa [values12801] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values13057 : List ℕ := [2347, 5419, 1823, 4889, 2711, 3631, 3631, 4831, 2423, 4493, 2087, 4229, 2473, 4339, 2371, 3659, 2927, 3643, 1831, 6343, 1823, 4229, 2423, 4111,
    2791, 5839, 2377, 4793, 3257, 4513, 2707, 4549, 2903, 3659, 2381, 5419, 1831, 3433, 1993, 4523, 2753, 3989, 3643, 4261, 2131, 4931, 1997, 3691,
    1783, 6343, 1933, 4259, 3659, 3571, 2131, 4273, 2137, 3701, 2003, 4153, 2377, 5479, 1993, 4259, 3389, 3461, 2131, 6361, 2081, 5483, 1997, 4019,
    2503, 5449, 2081, 3701, 2357, 4273, 2137, 4903, 2087, 6359, 2003, 3709, 3181, 5419, 1741, 4283, 2153, 4013, 2287, 5839, 2753, 3719, 4019, 3491,
    2467, 4261, 1871, 4583, 2213, 5519, 2293, 3499, 2161, 4943, 2027, 3923, 2473, 4273, 1753, 6389, 3203, 3631, 2161, 4441, 1871, 5501, 2423, 4283,
    2503, 4339, 2473, 4889, 2381, 3643, 2161, 4951, 1823, 5483, 2027, 4079, 3319, 4759, 2591, 3779, 2381, 4621, 2311, 4153, 2777, 3659, 2153, 4339,
    1831, 4093, 2791, 5501, 2081, 4073, 2767, 5419, 2423, 3779, 2441, 4079, 3067, 5281, 1901, 3803, 2087, 4679, 3583, 4111, 2791, 4259, 3137, 4261,
    2131, 4093, 1783, 4259, 2753, 3691, 2131, 3571, 1901, 3803, 1997, 4273, 2137, 5449, 2503, 3701, 3701, 4273, 2137, 3583, 1907, 4283, 2003, 3709,
    2803, 4831, 2621, 4283, 2357, 4013, 2791, 4153, 2543, 3719, 2063, 4019, 3691, 4153, 2467, 4691, 2081, 4903, 2347, 4159, 2153, 4409, 2081, 4229,
    2551, 4831, 2017, 4703, 2087, 6329, 1933, 4441, 1871, 5801, 2087, 4391, 2161, 4153, 2213, 6329, 2423, 4441, 2161, 3631, 2377, 3881, 2027, 5573,
    1933, 4759, 3373, 5801, 2381, 4259, 2221, 3643, 2131, 4733, 1823, 4339, 2473, 5689, 3001, 3881]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check13057 : witnessCheck certifiedMask zeroList 13057 values13057 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window13057 (n : ℕ) (hlo : 13057 ≤ n) (hhi : n < 13313)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check13057 (by omega) hlo (by simpa [values13057] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values13313 : List ℕ := [2237, 4073, 1951, 4273, 2137, 3779, 2213, 3659, 2551, 4903, 1831, 5483, 2243, 4283, 2377, 4999, 2803, 4481, 3389, 3919, 1951, 4093, 2221, 3923,
    3257, 4229, 3583, 5011, 1901, 3803, 2777, 5641, 2851, 4903, 2243, 6389, 2153, 3919, 6079, 3691, 1907, 3923, 2711, 4493, 3499, 4759, 2843, 4391,
    2381, 3701, 2677, 4261, 2131, 4793, 2063, 4259, 2503, 3709, 2131, 4409, 5021, 4481, 2767, 4273, 2137, 4409, 2243, 3719, 4339, 4273, 2137, 4523,
    2423, 4283, 3067, 4549, 2213, 5171, 3221, 4259, 2551, 4153, 2131, 0, 2903, 4549, 1993, 4159, 2591, 3989, 1871, 4441, 1933, 4273, 1997, 5189,
    2153, 4441, 2221, 4549, 2287, 5573, 2087, 4283, 1993, 4999, 2003, 3881, 2441, 4583, 2287, 3691, 1997, 4013, 2843, 4889, 4423, 4831, 2161, 4019,
    3221, 3701, 2287, 6673, 2003, 6359, 2153, 3779, 1951, 3709, 2237, 4013, 2357, 4583, 2017, 4339, 2243, 4019, 3251, 3719, 3187, 5011, 2161, 4493,
    3989, 3919, 3643, 4621, 2311, 3923, 1901, 3803, 2017, 4423, 2027, 6389, 2213, 4229, 2311, 4339, 2371, 5801, 1871, 4513, 2677, 5689, 2293, 5189,
    2441, 4513, 2311, 4441, 2027, 4073, 2777, 4889, 4159, 4759, 2851, 4079, 2381, 4391, 3583, 5563, 2887, 4889, 2633, 4259, 3001, 4261, 2131, 4073,
    2543, 4093, 2467, 5869, 2903, 4079, 2591, 3779, 3271, 4273, 2137, 4943, 2237, 4409, 2473, 5839, 2551, 5399, 3701, 4093, 1993, 4423, 1933, 3989,
    2213, 4691, 3571, 4423, 1997, 5171, 1901, 3803, 2287, 4999, 2063, 4679, 3389, 3881, 2287, 4441, 2003, 4583, 1907, 6329, 2293, 4441, 2221, 4013,
    2357, 4691, 2293, 4423, 2063, 4019, 2213, 4951, 3631, 4831, 1951, 4703, 3701, 4153, 3499, 3499]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check13313 : witnessCheck certifiedMask zeroList 13313 values13313 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window13313 (n : ℕ) (hlo : 13313 ≤ n) (hhi : n < 13569)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check13313 (by omega) hlo (by simpa [values13313] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values13569 : List ℕ := [3373, 5399, 2621, 4159, 2017, 4441, 2081, 5903, 2237, 6079, 2503, 3919, 2371, 4733, 2237, 3923, 2311, 6343, 2087, 4889, 2243, 4159, 2311, 4549,
    2027, 4733, 2243, 4493, 3319, 4759, 1933, 5381, 2381, 4493, 2371, 6361, 2087, 5483, 2237, 4759, 3319, 5011, 2381, 4073, 2441, 3881, 2377, 4513,
    2287, 4079, 2243, 4759, 3271, 4513, 2381, 5333, 2381, 4493, 3187, 5839, 2293, 4931, 3881, 4093, 2467, 4903, 1951, 4013, 3779, 5419, 3319, 3571,
    2551, 4019, 2927, 5281, 2473, 4513, 1993, 4679, 3203, 3989, 3499, 3583, 3331, 4691, 1997, 3923, 2017, 4549, 2543, 4229, 2621, 4931, 2347, 4423,
    2063, 4703, 2003, 5449, 4093, 4831, 3181, 4259, 2621, 4013, 2131, 4273, 2027, 3989, 3659, 4019, 3319, 4441, 1997, 5573, 2423, 4273, 2137, 6469,
    2293, 4259, 5879, 4153, 2131, 4831, 2003, 4073, 2633, 4159, 4159, 3631, 2081, 4013, 6053, 4273, 2137, 3373, 2287, 4019, 2153, 5011, 2371, 3643,
    2087, 4283, 2027, 4093, 2377, 6079, 1993, 5021, 2441, 3389, 2017, 4621, 2161, 6053, 1997, 3659, 2803, 4621, 2311, 5441, 3257, 4073, 2161, 4273,
    2137, 4889, 2003, 4079, 3331, 4339, 2027, 5171, 2441, 4013, 3373, 5419, 2063, 4889, 2711, 4019, 2161, 4093, 2311, 4793, 2357, 6449, 3499, 3691,
    3271, 4073, 3701, 4523, 4621, 3433, 2017, 4079, 2153, 3701, 3691, 4111, 2467, 5483, 2441, 4153, 2707, 3709, 3389, 4931, 2591, 4093, 2467, 6043,
    2081, 4583, 2027, 3719, 2293, 4549, 2591, 4931, 4391, 3461, 2467, 4903, 2087, 4259, 3719, 4111, 2131, 4339, 2347, 4391, 2381, 4073, 2473, 5479,
    2423, 5519, 3251, 4079, 2137, 4153, 2063, 6173, 2357, 5399, 3583, 4159, 3389, 4283, 2081, 3491]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check13569 : witnessCheck certifiedMask zeroList 13569 values13569 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window13569 (n : ℕ) (hlo : 13569 ≤ n) (hhi : n < 13825)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check13569 (by omega) hlo (by simpa [values13569] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values13825 : List ℕ := [2311, 4093, 2293, 6329, 2213, 5399, 3631, 3499, 2551, 5711, 2087, 4423, 3067, 4999, 2213, 4409, 2621, 4153, 3001, 4111, 2153, 5483, 2357, 3779,
    4159, 5011, 2081, 4229, 2711, 4391, 2221, 5623, 2213, 4889, 2063, 4999, 2161, 4621, 2087, 5501, 2381, 4733, 2503, 4759, 2503, 5021, 2381, 3803,
    2221, 4831, 2371, 6173, 2237, 4339, 4153, 5281, 2591, 4259, 2777, 4261, 2131, 4153, 2237, 5189, 2213, 4229, 3319, 4159, 2677, 4481, 2081, 4273,
    2137, 5479, 2243, 4931, 3779, 4793, 2467, 3571, 2221, 4283, 2087, 5689, 2473, 5479, 2791, 4481, 2591, 4951, 2473, 3583, 2243, 4229, 2843, 4259,
    2851, 4261, 2131, 4493, 2441, 4513, 2677, 3571, 2153, 4391, 3491, 4691, 3691, 4273, 2137, 4523, 2237, 5399, 3643, 3583, 2551, 5333, 5381, 4283,
    2161, 4903, 2543, 4259, 2243, 3881, 2131, 4549, 2677, 4523, 2357, 4493, 2377, 5419, 3583, 6959, 2711, 4229, 2137, 3631, 2213, 0, 2153, 4999,
    2503, 5431, 3331, 4283, 2621, 4733, 2503, 3643, 2287, 4229, 2423, 4441, 2221, 5563, 2161, 5021, 2441, 4523, 2287, 3631, 2293, 5021, 2441, 3659,
    2851, 4261, 2131, 4583, 2633, 4889, 2293, 3643, 2791, 5711, 2381, 5431, 2287, 4273, 2137, 4259, 3719, 4261, 2131, 4549, 2237, 4391, 2441, 3659,
    2293, 5419, 3643, 4481, 2591, 4273, 2137, 3691, 2243, 5903, 3203, 4339, 3373, 5431, 2591, 4283, 3221, 3701, 2311, 4903, 2287, 5189, 2153, 4931,
    3271, 3709, 2467, 6761, 2591, 4423, 3187, 3691, 2213, 5189, 3251, 3719, 2311, 4951, 2153, 5483, 3923, 3701, 4339, 4951, 3389, 4523, 3137, 4441,
    2221, 3709, 2467, 6569, 4013, 4409, 2161, 4339, 2767, 5501, 2591, 3719, 3187, 5479, 2473, 4391]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check13825 : witnessCheck certifiedMask zeroList 13825 values13825 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window13825 (n : ℕ) (hlo : 13825 ≤ n) (hhi : n < 14081)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check13825 (by omega) hlo (by simpa [values13825] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values14081 : List ℕ := [2621, 4013, 5431, 4423, 2311, 7043, 2213, 4019, 4093, 6469, 2621, 4679, 2777, 4691, 4261, 6163, 2237, 4409, 3083, 5501, 3571, 4441, 2221, 4481,
    2621, 4703, 2347, 4999, 2243, 4679, 3659, 3779, 2287, 5011, 2213, 4493, 2357, 5419, 3319, 5011, 2711, 4583, 2441, 4391, 2293, 4159, 2357, 5519,
    2543, 4441, 2221, 4999, 2767, 4703, 2237, 3779, 2467, 7069, 2503, 4391, 3251, 4073, 2767, 4903, 2357, 4523, 2243, 4079, 2473, 5419, 2591, 5189,
    2711, 4493, 2371, 4423, 2347, 4409, 2213, 3803, 2311, 4093, 2237, 4733, 2381, 4703, 2377, 5839, 2903, 4481, 3719, 4423, 2371, 4441, 2213, 5813,
    2357, 5479, 2803, 4111, 2791, 4493, 2927, 4523, 2377, 3319, 2473, 4259, 2543, 4261, 2221, 4951, 2381, 5333, 2543, 4229, 2287, 3331, 3719, 5501,
    3491, 4273, 2677, 6793, 2371, 4583, 2237, 5879, 2293, 4549, 2551, 4283, 4391, 3881, 2677, 5113, 2377, 4679, 2243, 5381, 3001, 4153, 2237, 4793,
    2381, 4259, 3373, 4159, 2633, 4481, 3221, 5189, 2347, 4831, 2243, 3803, 2753, 3881, 4093, 3373, 2851, 4493, 3251, 4583, 2311, 4513, 2293, 5399,
    2423, 4283, 3499, 3919, 2357, 6551, 3257, 3389, 3067, 5419, 2423, 5399, 2711, 4513, 2287, 6673, 2767, 5903, 3659, 4339, 4549, 5431, 2711, 4523,
    2927, 5171, 2293, 3919, 2423, 6779, 3803, 3923, 2371, 4549, 2311, 5711, 2441, 6053, 3643, 5449, 2543, 5441, 2591, 4889, 2377, 4831, 2441, 5333,
    2927, 4229, 4903, 3433, 2381, 4679, 3257, 5171, 2551, 4339, 2287, 6299, 2423, 4621, 2311, 5419, 2441, 3881, 2591, 4583, 2347, 5479, 2293, 4391,
    3779, 3989, 2287, 5281, 4013, 4703, 2543, 3461, 3643, 4261, 3001, 4583, 3461, 4903, 2293, 6733]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check14081 : witnessCheck certifiedMask zeroList 14081 values14081 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window14081 (n : ℕ) (hlo : 14081 ≤ n) (hhi : n < 14337)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check14081 (by omega) hlo (by simpa [values14081] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values14337 : List ℕ := [2357, 4409, 3203, 4679, 3319, 4273, 2551, 4931, 2441, 3989, 2467, 0, 2473, 5381, 2621, 3919, 3067, 4621, 2311, 3923, 4073, 3491, 2473, 6571,
    3319, 4931, 4391, 4703, 2371, 3499, 2753, 4679, 2633, 4013, 2311, 5479, 2767, 4943, 2357, 4019, 2377, 5839, 2903, 4691, 3389, 4759, 2347, 5281,
    2381, 5813, 3659, 5419, 3373, 4423, 2711, 4703, 2777, 4733, 2767, 6163, 2467, 6389, 2633, 5431, 2851, 4999, 2357, 5441, 2903, 4073, 3919, 4339,
    2473, 4481, 4481, 4079, 4441, 4951, 2377, 4793, 2777, 5449, 2503, 4759, 2441, 3989, 2381, 4691, 3067, 4093, 2347, 4679, 3719, 4073, 2371, 6793,
    2851, 5021, 3251, 4079, 2503, 3571, 3719, 4691, 4409, 4513, 2347, 4111, 2621, 4013, 2357, 4481, 3373, 3583, 2381, 4019, 2927, 4793, 2803, 5563,
    2677, 6449, 3389, 4391, 3691, 4999, 2357, 5501, 2711, 4733, 2803, 4111, 2423, 4931, 3461, 5623, 2467, 5011, 2371, 5903, 4523, 4409, 3319, 4513,
    3389, 4733, 2621, 5021, 2473, 4153, 2377, 5519, 2543, 4523, 2371, 4159, 3137, 5531, 2381, 6053, 2767, 3631, 2543, 5531, 3389, 5399, 2377, 5641,
    2441, 4073, 2423, 4759, 3433, 3643, 2381, 4079, 3461, 5381, 2551, 4159, 2543, 6299, 3389, 4831, 4111, 5281, 2707, 7043, 2711, 3659, 4513, 5419,
    3083, 6359, 2711, 5399, 2551, 5431, 2423, 5333, 2903, 4999, 3433, 5431, 2851, 4793, 2441, 4111, 2503, 6823, 2707, 6329, 2543, 4481, 2791, 5419,
    2927, 4931, 2711, 3583, 2467, 3691, 3779, 5021, 3461, 4229, 2851, 4831, 2551, 4943, 3389, 3701, 2473, 5839, 2441, 5711, 3491, 4951, 2803, 3709,
    2767, 4889, 2423, 4831, 3181, 4513, 4111, 5171, 2591, 3719, 3373, 4621, 3433, 6299, 4019, 4159]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check14337 : witnessCheck certifiedMask zeroList 14337 values14337 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window14337 (n : ℕ) (hlo : 14337 ≤ n) (hhi : n < 14593)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check14337 (by omega) hlo (by simpa [values14337] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values14593 : List ℕ := [3187, 4261, 2423, 5813, 2777, 6959, 3919, 5869, 3001, 5171, 3137, 3631, 4153, 4273, 2473, 4679, 2753, 5501, 3001, 4951, 2591, 6971, 2441, 3643,
    2707, 4261, 3389, 4691, 3491, 4889, 2467, 5581, 2543, 6053, 3659, 5519, 2503, 4273, 2441, 3659, 5501, 5011, 2473, 4903, 2767, 4889, 2753, 4283,
    2551, 6043, 2767, 5021, 2591, 3779, 3319, 6469, 2803, 5801, 3989, 4583, 3181, 5791, 2621, 4733, 2777, 4691, 4423, 4999, 3221, 4229, 2711, 3691,
    2851, 5563, 2467, 6449, 2633, 3803, 2851, 4339, 2621, 3701, 3221, 4943, 4159, 5839, 2473, 4931, 3251, 3709, 2467, 4951, 2791, 5483, 2777, 4759,
    4759, 4621, 2791, 3719, 2927, 4261, 2473, 4339, 2633, 4409, 2903, 4733, 3001, 5839, 2927, 5501, 2621, 4273, 3067, 5869, 2543, 5021, 3389, 4423,
    3271, 5581, 2791, 4283, 2927, 5869, 4273, 5479, 2591, 4793, 3491, 4391, 2551, 4759, 3709, 5189, 2633, 4441, 4339, 4999, 3001, 5531, 3203, 5113,
    2767, 6949, 2503, 5879, 3989, 4409, 2887, 5011, 2851, 5333, 2543, 3881, 3319, 5641, 4441, 3779, 3881, 4831, 2503, 4423, 2677, 4679, 4013, 4691,
    3271, 5869, 2551, 5333, 3083, 4409, 2677, 7219, 2903, 4481, 3221, 4339, 3331, 4441, 2543, 3803, 3779, 6079, 5449, 4423, 2621, 4493, 5171, 5381,
    2677, 3919, 3389, 6569, 2843, 3923, 2551, 5689, 3181, 5171, 2777, 5333, 3919, 4441, 3433, 6959, 3779, 4513, 5791, 5563, 2591, 3719, 4583, 5839,
    2803, 6079, 2851, 4523, 3137, 4481, 3571, 4513, 2677, 4889, 2543, 5281, 4261, 5419, 2791, 4391, 2711, 4493, 2707, 4759, 3709, 5399, 3251, 4903,
    3067, 5431, 2543, 6053, 3203, 4481, 3499, 6421, 3001, 4409, 2591, 5381, 2707, 4513, 2803, 5879]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check14593 : witnessCheck certifiedMask zeroList 14593 values14593 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window14593 (n : ℕ) (hlo : 14593 ≤ n) (hhi : n < 14849)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check14593 (by omega) hlo (by simpa [values14593] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values14849 : List ℕ := [2903, 4493, 2551, 4549, 2711, 3881, 3461, 3989, 3319, 7069, 3803, 4931, 3221, 4793, 3001, 5623, 2621, 3779, 3659, 6329, 3373, 4513, 2591, 4583,
    3137, 4441, 3433, 6163, 2707, 5189, 3083, 4013, 3331, 4549, 2887, 6761, 2711, 4019, 4159, 6469, 2633, 3803, 4079, 3919, 2677, 5431, 3001, 3923,
    2927, 4931, 3709, 4831, 3181, 6053, 2621, 5171, 2851, 4549, 2887, 6299, 2753, 4621, 4261, 5449, 3187, 4481, 2591, 4583, 3067, 4951, 2753, 5171,
    3251, 4999, 4951, 4621, 3373, 4493, 2633, 4999, 3319, 5689, 2591, 5501, 3251, 5011, 3181, 6043, 2753, 5189, 2903, 4073, 4999, 5281, 2851, 5021,
    3203, 4079, 2767, 5839, 3083, 5021, 3701, 5711, 2707, 4621, 2633, 4523, 2777, 4889, 3643, 4093, 2711, 3989, 2927, 5501, 2767, 4999, 2777, 3881,
    2753, 5281, 3001, 4903, 3067, 7331, 2621, 5563, 2677, 4111, 3203, 4691, 3221, 4549, 3067, 5581, 2777, 4013, 2927, 5021, 3433, 6151, 2621, 4019,
    3701, 4691, 2791, 6553, 2767, 6299, 2633, 4931, 3319, 5869, 3631, 5381, 3083, 3919, 3499, 6469, 2803, 3923, 3389, 4679, 2791, 5281, 2633, 4583,
    2777, 5479, 2803, 4153, 3659, 4733, 3701, 4691, 3331, 4159, 3067, 6329, 3083, 4951, 5479, 5791, 3461, 6173, 4283, 4679, 2707, 5839, 3709, 5501,
    3221, 5113, 2677, 5581, 2711, 4073, 2903, 4691, 4759, 6211, 3221, 4079, 2927, 4621, 3691, 6163, 2927, 5519, 3083, 4703, 3181, 4759, 3691, 5441,
    3923, 4093, 4153, 4999, 2803, 5381, 3881, 5449, 2767, 6211, 2707, 3989, 3719, 4999, 4159, 5011, 3271, 4793, 2711, 4111, 3433, 5623, 2677, 5399,
    2843, 4733, 3709, 4759, 2777, 5171, 2927, 4229, 3067, 7309, 2843, 4013, 3251, 5441, 2677, 5641]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check14849 : witnessCheck certifiedMask zeroList 14849 values14849 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window14849 (n : ℕ) (hlo : 14849 ≤ n) (hhi : n < 15105)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check14849 (by omega) hlo (by simpa [values14849] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values15105 : List ℕ := [2851, 4019, 3389, 5419, 3373, 5449, 2711, 4679, 3137, 5381, 2851, 4759, 2843, 5189, 3203, 4831, 2791, 6079, 3137, 4691, 3701, 4153, 3643, 4261,
    2753, 5381, 4229, 4159, 2851, 4831, 3001, 4703, 3137, 5171, 4903, 4273, 3221, 5519, 3701, 5483, 2803, 6043, 2707, 5399, 2843, 4283, 3271, 5419,
    3491, 5531, 2711, 5189, 2767, 5839, 3659, 4073, 3491, 5501, 2707, 4831, 2851, 4079, 2753, 5419, 3499, 6571, 2711, 5483, 2927, 5441, 3583, 6043,
    2777, 4889, 3719, 4093, 4111, 5113, 4691, 7481, 5381, 5563, 2887, 4831, 3203, 5441, 3701, 4759, 4111, 5791, 2753, 5573, 3389, 4111, 4273, 6361,
    3001, 4229, 4391, 5281, 2791, 4339, 3709, 5519, 2903, 5281, 3181, 5479, 3187, 5801, 2777, 5483, 3499, 4261, 2903, 4931, 3389, 4889, 2767, 5563,
    2843, 4793, 3257, 5479, 2803, 4273, 3499, 4259, 3251, 4261, 3187, 4903, 2887, 6389, 2753, 4153, 2851, 5581, 2777, 5813, 3203, 4159, 3319, 5281,
    3803, 5171, 3461, 5519, 3571, 4951, 2753, 4283, 2927, 4391, 3709, 4903, 3331, 5333, 5501, 4831, 3571, 6163, 2767, 5189, 2903, 5581, 2791, 5869,
    3271, 7433, 3083, 4409, 3583, 6079, 3719, 5531, 3221, 5869, 2767, 4951, 2927, 7643, 2777, 4931, 3499, 4423, 3221, 5879, 4931, 6053, 2803, 4339,
    3257, 6329, 3083, 4943, 4111, 4999, 2777, 5381, 3221, 5573, 4153, 4441, 2843, 5021, 3491, 4339, 2887, 5011, 2791, 4229, 2927, 6469, 3373, 6079,
    3001, 4889, 4481, 5021, 2851, 7603, 3499, 5399, 3803, 5581, 2791, 4999, 3067, 5711, 3221, 4903, 3067, 7549, 2803, 5801, 3251, 5419, 3187, 5011,
    2903, 4259, 2843, 4261, 4153, 5281, 3251, 5813, 3257, 5021, 2803, 4999, 4013, 6389, 4283, 4273]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check15105 : witnessCheck certifiedMask zeroList 15105 values15105 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window15105 (n : ℕ) (hlo : 15105 ≤ n) (hhi : n < 15361)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check15105 (by omega) hlo (by simpa [values15105] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem positivebatch05_sound (n : ℕ) (hlo : 12801 ≤ n) (hhi : n < 15361)
    (hn : n ∉ listed) : a n ≠ 0 := by
  by_cases h13057 : n < 13057
  · exact window12801 n (by omega) (by omega) hn
  by_cases h13313 : n < 13313
  · exact window13057 n (by omega) (by omega) hn
  by_cases h13569 : n < 13569
  · exact window13313 n (by omega) (by omega) hn
  by_cases h13825 : n < 13825
  · exact window13569 n (by omega) (by omega) hn
  by_cases h14081 : n < 14081
  · exact window13825 n (by omega) (by omega) hn
  by_cases h14337 : n < 14337
  · exact window14081 n (by omega) (by omega) hn
  by_cases h14593 : n < 14593
  · exact window14337 n (by omega) (by omega) hn
  by_cases h14849 : n < 14849
  · exact window14593 n (by omega) (by omega) hn
  by_cases h15105 : n < 15105
  · exact window14849 n (by omega) (by omega) hn
  exact window15105 n (by omega) (by omega) hn


end A278341Finite

namespace A278341Finite

open OMA.S_oeis_a278341


set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values15361 : List ℕ := [3331, 6043, 2851, 4391, 3083, 4409, 5479, 5011, 3083, 4283, 3719, 5449, 3631, 5641, 2843, 4943, 3137, 5021, 4903, 4423, 3271, 4409, 3137, 4951,
    3583, 5419, 3389, 6779, 3989, 4523, 2851, 6151, 2927, 7283, 3251, 4423, 2887, 4441, 3583, 5711, 3491, 5113, 3271, 6163, 3001, 5483, 3083, 5441,
    3643, 6211, 3221, 5333, 3491, 4441, 3001, 4549, 3187, 5879, 2843, 6571, 3319, 5689, 5021, 5501, 3491, 4339, 3709, 7639, 2903, 5501, 4481, 4999,
    3001, 6571, 2843, 5813, 3923, 4481, 3433, 6121, 3499, 5519, 3881, 5011, 3331, 5113, 3719, 5519, 3203, 4493, 2851, 5791, 3067, 4481, 4073, 6043,
    3583, 7069, 3373, 5171, 3461, 5801, 2887, 6361, 3001, 4493, 2903, 5399, 4093, 4513, 3181, 7253, 3137, 5171, 3433, 6343, 2927, 4391, 4679, 4523,
    3631, 6079, 3187, 6053, 3083, 4513, 3319, 4621, 3659, 5801, 3389, 5189, 3691, 6361, 2903, 4409, 3659, 5419, 3319, 5431, 3319, 5573, 3881, 5171,
    3271, 4549, 2887, 7499, 3203, 4423, 3271, 6469, 3701, 6551, 2927, 6053, 4093, 5449, 3643, 5441, 3461, 4549, 2887, 5791, 3331, 5903, 3923, 4441,
    3373, 5563, 3319, 6329, 4481, 5801, 4441, 6673, 3067, 6569, 2903, 4583, 3001, 6079, 2927, 6761, 3221, 4679, 3067, 5479, 3719, 5801, 3221, 5483,
    3631, 6151, 2903, 4583, 3257, 4691, 4153, 6361, 3181, 5483, 6971, 5641, 3067, 6163, 3779, 4481, 3083, 4703, 3499, 5839, 3187, 7001, 3221, 6163,
    3187, 4621, 3083, 4493, 3491, 6043, 5281, 5281, 3271, 6173, 2927, 5519, 3709, 5623, 3491, 5903, 3137, 4621, 3373, 6553, 3067, 5519, 3989, 4513,
    3319, 5869, 2927, 5171, 3203, 6823, 3319, 5641, 3203, 4523, 3251, 5689, 4951, 5281, 3187, 6653]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check15361 : witnessCheck certifiedMask zeroList 15361 values15361 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window15361 (n : ℕ) (hlo : 15361 ≤ n) (hhi : n < 15617)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check15361 (by omega) hlo (by simpa [values15361] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values15617 : List ℕ := [3257, 5689, 4093, 6421, 3461, 5189, 3257, 6211, 3001, 4759, 3389, 5879, 3083, 6389, 3331, 5563, 4111, 5711, 3251, 4549, 3709, 5281, 3373, 5711,
    3221, 5563, 4441, 7411, 3221, 7283, 3203, 4691, 3433, 5581, 3271, 4679, 3461, 6551, 4111, 5689, 3719, 6959, 3989, 4703, 4441, 6343, 3001, 4691,
    4013, 5333, 4093, 6469, 3779, 4583, 3389, 6469, 3067, 6211, 3271, 4703, 3137, 5711, 3919, 6361, 3181, 7673, 3221, 5381, 4093, 6553, 3137, 5399,
    6053, 4733, 3001, 5623, 3187, 7331, 3491, 6653, 3499, 4831, 4013, 7001, 3251, 5399, 4111, 6043, 3083, 4733, 3659, 4621, 3373, 5641, 3499, 6173,
    3257, 5281, 3373, 4759, 3257, 7499, 3989, 5431, 4111, 5419, 4481, 5801, 3203, 6763, 3433, 7309, 3433, 5441, 3701, 4759, 5011, 5431, 3001, 5813,
    3137, 5381, 3583, 6079, 3271, 5813, 3251, 5441, 3271, 6343, 3319, 6779, 3659, 4793, 3001, 5419, 4391, 6551, 3257, 4889, 3067, 5689, 3433, 6329,
    3221, 5839, 5641, 5431, 3181, 4679, 3719, 5479, 5419, 4903, 3319, 5483, 4391, 5441, 3181, 5419, 3187, 4691, 3923, 5711, 3499, 5449, 3271, 7001,
    3461, 5483, 3187, 4831, 3083, 4703, 3701, 5869, 3181, 6553, 3067, 6173, 4079, 4931, 4159, 7069, 3631, 5879, 4691, 4831, 3187, 5449, 3709, 5519,
    3203, 4943, 4621, 5479, 3137, 5381, 3461, 5483, 4159, 4951, 3203, 4733, 3251, 5519, 3067, 6163, 3181, 5903, 3083, 6079, 3433, 6991, 3491, 5399,
    3257, 5501, 3433, 5479, 3187, 6299, 3803, 5483, 3319, 6733, 3491, 7481, 3221, 4759, 3499, 7309, 3373, 7001, 4391, 5419, 4261, 6121, 3083, 6653,
    3659, 5501, 3499, 4903, 3271, 4889, 5711, 5431, 3331, 4999, 3067, 6329, 3203, 5581, 3631, 6211]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check15617 : witnessCheck certifiedMask zeroList 15617 values15617 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window15617 (n : ℕ) (hlo : 15617 ≤ n) (hhi : n < 15873)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check15617 (by omega) hlo (by simpa [values15617] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values15873 : List ℕ := [3221, 5441, 3491, 4903, 4273, 5011, 3319, 4793, 3389, 5449, 3067, 5581, 3461, 5399, 3389, 4931, 4093, 6571, 3461, 5813, 5441, 6653, 3643, 5563,
    3137, 6359, 3083, 4943, 3181, 6793, 3331, 4931, 3221, 5419, 4759, 4951, 3433, 7691, 3389, 5479, 3187, 5581, 3083, 4943, 3257, 4831, 5449, 5563,
    3691, 6173, 5171, 4951, 3571, 5623, 3257, 5441, 4259, 5573, 4339, 6469, 3251, 5501, 3137, 5449, 5113, 5581, 4159, 6971, 3701, 7079, 5281, 5641,
    3203, 5333, 3779, 5869, 3373, 7219, 3491, 5519, 4481, 6551, 3271, 4999, 3319, 5879, 4013, 6211, 3499, 6763, 3137, 5531, 3251, 5479, 3499, 5011,
    3433, 5483, 4019, 4999, 3271, 5641, 3433, 4889, 3257, 5021, 4153, 5113, 3221, 5903, 4931, 5011, 3181, 4903, 3373, 5501, 3779, 4903, 3571, 5689,
    3631, 5021, 3803, 5563, 3187, 5641, 3433, 5711, 3701, 6079, 3571, 6343, 3271, 5519, 3137, 6079, 3919, 6043, 3701, 5399, 4931, 4931, 3583, 6553,
    3643, 4931, 3389, 6053, 4159, 5689, 3137, 5171, 3461, 4943, 3583, 7639, 3203, 4943, 3461, 5419, 5431, 4951, 3187, 7253, 3719, 4951, 5113, 7309,
    3251, 5189, 5381, 5431, 3631, 5689, 3719, 6299, 3659, 5563, 3181, 6733, 3257, 5441, 3461, 5189, 3919, 6949, 3583, 5573, 4229, 5449, 3187, 6823,
    3221, 6653, 3203, 5581, 3319, 5113, 3919, 6449, 4931, 5641, 3331, 6343, 4889, 6329, 3923, 5791, 3271, 4999, 4831, 6653, 3491, 4999, 4759, 6121,
    3989, 5801, 3491, 5479, 3331, 5011, 3181, 5483, 3389, 5011, 4423, 6991, 3319, 5813, 3221, 5021, 3571, 7243, 3187, 5021, 4259, 5623, 3181, 6043,
    3691, 5501, 3491, 5813, 3709, 6151, 4093, 8009, 3461, 5689, 3187, 5791, 3251, 5519, 4409, 5171]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check15873 : witnessCheck certifiedMask zeroList 15873 values15873 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window15873 (n : ℕ) (hlo : 15873 ≤ n) (hhi : n < 16129)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check15873 (by omega) hlo (by simpa [values15873] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values16129 : List ℕ := [3583, 6163, 3221, 5519, 3701, 5281, 3583, 6673, 3257, 5531, 3203, 6173, 4549, 5839, 4261, 5171, 3803, 5189, 3643, 5281, 3373, 7541, 3719, 6949,
    7243, 6421, 3203, 5813, 3659, 5801, 3373, 7621, 4019, 5189, 3251, 6733, 3271, 6763, 3659, 5879, 3719, 5563, 4759, 5839, 5011, 6551, 3221, 5563,
    3319, 6211, 3643, 5573, 3389, 5839, 5581, 7741, 3433, 5333, 4283, 5581, 4273, 6121, 3221, 5903, 3881, 5581, 4093, 5113, 3499, 5711, 4229, 5113,
    3331, 5869, 3257, 7001, 3803, 5903, 6163, 7789, 3373, 6779, 3659, 5869, 4261, 6553, 3803, 7253, 4019, 6469, 4273, 6151, 3691, 5879, 3491, 5791,
    3631, 5869, 3919, 6299, 4409, 5623, 3271, 6163, 4621, 5381, 3251, 5623, 4273, 5281, 3499, 6551, 3389, 6163, 3691, 7603, 3571, 5813, 3257, 5381,
    3643, 7411, 3251, 5399, 5021, 5171, 3643, 6793, 3709, 5171, 4013, 5903, 3319, 7219, 3257, 7481, 3701, 5399, 3709, 6949, 3433, 6779, 3779, 5189,
    5281, 7411, 3271, 5189, 3719, 5791, 3433, 6211, 3659, 6359, 4931, 5431, 3331, 5419, 3659, 5801, 3779, 5333, 3271, 7243, 4441, 5441, 3701, 5689,
    3433, 5431, 3319, 5813, 3491, 5449, 5431, 6571, 3631, 5333, 3989, 5441, 4093, 6343, 3631, 5879, 5441, 6653, 4153, 5449, 3389, 5711, 3803, 6571,
    4339, 7219, 3331, 5711, 3461, 5839, 3319, 6361, 3433, 7481, 3719, 5479, 4111, 6673, 3461, 5483, 3803, 5381, 5419, 7741, 3571, 6053, 5381, 6421,
    3571, 5479, 4793, 7499, 4679, 5483, 3331, 6949, 3461, 5381, 4013, 5399, 3433, 7309, 4259, 7499, 3659, 6673, 4261, 5281, 3583, 5879, 3659, 5281,
    3373, 7639, 3319, 5399, 4391, 6971, 4903, 5419, 3919, 6299, 4073, 6949, 3709, 6079, 3571, 5531]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check16129 : witnessCheck certifiedMask zeroList 16129 values16129 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window16129 (n : ℕ) (hlo : 16129 ≤ n) (hhi : n < 16385)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check16129 (by omega) hlo (by simpa [values16129] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values16385 : List ℕ := [3461, 5519, 3319, 5431, 3643, 5903, 4079, 5419, 4111, 6733, 3331, 6053, 3779, 5441, 5113, 6043, 3389, 6653, 3881, 5431, 3433, 5449, 3373, 5801,
    3989, 6053, 3331, 6079, 3461, 5441, 4013, 5333, 4153, 7219, 3643, 5333, 3659, 5449, 4441, 6121, 3691, 5573, 3659, 6359, 3499, 5563, 3691, 7001,
    4931, 5581, 3373, 5479, 3919, 6359, 3389, 5483, 4111, 7243, 4481, 7481, 3491, 5839, 3919, 5581, 4079, 6761, 3659, 5479, 4951, 6121, 3803, 5483,
    4013, 5501, 4513, 7219, 3461, 6173, 4391, 5381, 3631, 6163, 3389, 5381, 3803, 7621, 4951, 7069, 3491, 5501, 3881, 5519, 4093, 6121, 3373, 6551,
    3719, 5399, 6673, 6151, 3583, 5399, 3719, 5531, 3433, 5623, 3691, 5519, 3881, 5641, 3373, 6163, 4159, 6569, 3803, 6211, 6121, 5419, 3631, 5531,
    3701, 5419, 4513, 5641, 4073, 5903, 3389, 6079, 4111, 5431, 3691, 5903, 3659, 5431, 4339, 5563, 3491, 7673, 4391, 5441, 4153, 6793, 3389, 5441,
    5189, 5573, 4261, 5449, 5501, 7043, 3701, 5449, 3499, 5581, 4153, 6053, 3719, 5689, 5581, 6211, 3461, 5573, 3719, 6469, 4093, 7309, 3709, 7691,
    4481, 5581, 3433, 5689, 4793, 7079, 3659, 7069, 3319, 5479, 4441, 5711, 4013, 5479, 3319, 6211, 3583, 5483, 3719, 6823, 3571, 7681, 3803, 6653,
    3923, 5711, 3583, 5623, 3631, 6653, 3461, 5501, 3331, 7723, 3989, 5501, 4073, 7481, 3331, 7549, 5011, 6971, 4523, 5623, 3583, 5641, 3433, 6911,
    3701, 5519, 5581, 7741, 3319, 5519, 3779, 6121, 4159, 6949, 3461, 7643, 5021, 5531, 3433, 7723, 3709, 5531, 3989, 6551, 3499, 6553, 3691, 7001,
    3881, 7283, 5563, 7309, 3331, 6551, 5381, 6299, 3571, 7591, 4013, 7433, 3659, 6151, 4549, 6571]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check16385 : witnessCheck certifiedMask zeroList 16385 values16385 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window16385 (n : ℕ) (hlo : 16385 ≤ n) (hhi : n < 16641)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check16385 (by omega) hlo (by simpa [values16385] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values16641 : List ℕ := [3719, 6299, 3491, 5791, 3583, 5563, 4019, 6359, 3803, 5563, 4999, 6991, 4111, 5801, 3461, 5573, 3583, 5791, 3499, 5573, 3659, 5689, 4831, 5581,
    3631, 5813, 3779, 5581, 3373, 7621, 3461, 6329, 5441, 7243, 3373, 6343, 3919, 6389, 3719, 5813, 3571, 6949, 5281, 5711, 3923, 6079, 3499, 7639,
    3643, 6761, 3779, 5839, 3631, 6361, 3923, 7283, 4079, 6211, 3643, 6343, 3389, 6359, 4481, 6361, 3583, 5623, 3319, 6779, 3803, 5623, 5449, 7309,
    3373, 7283, 3491, 6359, 3319, 6361, 4073, 6971, 3659, 5869, 4441, 5641, 3631, 8363, 4493, 5641, 4513, 6763, 3331, 5879, 6551, 6121, 5281, 5869,
    3709, 6449, 3803, 6991, 3331, 6673, 5581, 7253, 3389, 5879, 3499, 5791, 3643, 7001, 4019, 6449, 3631, 6421, 4073, 5903, 3719, 5801, 4093, 6793,
    3709, 6329, 5171, 5791, 3571, 7723, 4079, 7079, 4019, 5813, 4549, 5689, 4931, 5801, 4493, 5689, 3643, 6421, 4273, 6173, 3659, 6449, 4621, 7681,
    3691, 5813, 4073, 7309, 3433, 6823, 4391, 6359, 4691, 5711, 3433, 5839, 3659, 5711, 3779, 7309, 3631, 6469, 3571, 7841, 3701, 6449, 3919, 8389,
    3659, 7331, 3881, 5839, 3691, 7411, 3373, 6329, 3989, 6211, 5623, 7621, 3709, 6389, 6911, 6211, 3373, 5869, 3583, 7079, 4793, 6343, 3571, 6763,
    3433, 6911, 4523, 5879, 4273, 7639, 3989, 6551, 3719, 5869, 6571, 7603, 3461, 6359, 3389, 6361, 3709, 7741, 3461, 5879, 4931, 6421, 3583, 6553,
    3389, 6569, 4073, 5903, 3691, 6793, 4111, 7433, 3701, 7243, 4513, 7549, 3719, 7331, 3881, 6569, 3691, 5791, 3571, 5903, 3779, 5791, 4153, 7219,
    3701, 6449, 5381, 5801, 3631, 6553, 3919, 5801, 3461, 7411, 3571, 6823, 3701, 6551, 3881, 5813]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check16641 : witnessCheck certifiedMask zeroList 16641 values16641 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window16641 (n : ℕ) (hlo : 16641 ≤ n) (hhi : n < 16897)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check16641 (by omega) hlo (by simpa [values16641] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values16897 : List ℕ := [3709, 7789, 3583, 5813, 3719, 6469, 4951, 6571, 3491, 6053, 4259, 6421, 3643, 6043, 3491, 6299, 5171, 6571, 3583, 6949, 3719, 8219, 4013, 6053,
    3499, 5839, 3631, 7001, 3803, 5839, 3319, 6571, 3719, 7001, 4019, 6079, 4621, 7591, 3433, 6329, 4259, 6971, 4549, 7621, 3319, 6329, 6971, 7283,
    3433, 6079, 3643, 6449, 3491, 6343, 3331, 5869, 4111, 7331, 3923, 5869, 3709, 6991, 4159, 7481, 3779, 5879, 5581, 7621, 3331, 5879, 6173, 6361,
    4093, 7309, 3319, 6359, 4691, 6121, 3643, 6673, 3719, 7499, 3659, 6911, 3319, 7639, 4621, 6551, 4073, 5903, 5113, 6121, 3779, 5903, 3461, 7069,
    4441, 7591, 3319, 6389, 4079, 7069, 4759, 6043, 3461, 6389, 3881, 6151, 3331, 6673, 3659, 7079, 3803, 6053, 3631, 7549, 5011, 5531, 4391, 6043,
    4159, 6151, 3331, 7331, 3779, 6733, 5011, 7621, 3701, 6053, 3989, 6421, 5563, 6163, 4159, 7283, 5021, 6421, 3373, 6079, 3779, 6551, 4073, 6173,
    3709, 7309, 3691, 7841, 3923, 5563, 4093, 8419, 3373, 6551, 3491, 6079, 4441, 7591, 4523, 5573, 4229, 6571, 4759, 6991, 3491, 6449, 3701, 5581,
    3571, 6733, 3389, 6569, 3803, 6571, 3319, 7411, 4391, 7643, 4013, 6469, 3499, 6121, 3373, 7001, 3389, 6469, 4111, 7621, 3803, 6653, 3923, 7549,
    3373, 6733, 3701, 8123, 5441, 6121, 3331, 6763, 3779, 7559, 3719, 7411, 4159, 7639, 3373, 6761, 3881, 5623, 3709, 6151, 3571, 8501, 3389, 6779,
    5281, 6211, 3691, 7703, 4259, 6761, 4273, 6163, 3389, 6779, 4691, 5641, 3319, 6043, 3719, 6569, 4013, 6043, 3691, 7789, 3583, 7643, 3389, 6053,
    3319, 7069, 4283, 6053, 4019, 7219, 4831, 7411, 3803, 6173, 4019, 7069, 3331, 6793, 3701, 6299]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check16897 : witnessCheck certifiedMask zeroList 16897 values16897 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window16897 (n : ℕ) (hlo : 16897 ≤ n) (hhi : n < 17153)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check16897 (by omega) hlo (by simpa [values16897] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values17153 : List ℕ := [5501, 7691, 3433, 6823, 3919, 6551, 4013, 6553, 3331, 6079, 4261, 6551, 3881, 6079, 3709, 6211, 3433, 7481, 3719, 5689, 4441, 7933, 3881, 6569,
    3989, 6571, 3373, 6823, 3779, 6329, 5381, 6211, 3631, 7219, 3719, 7499, 3923, 8329, 3631, 7789, 3881, 5711, 4073, 6329, 3319, 8599, 3433, 6911,
    4079, 6299, 4831, 6121, 4493, 7283, 4079, 6121, 3433, 6343, 3389, 6359, 4391, 6361, 3643, 6553, 4259, 8609, 3779, 6733, 3331, 8179, 3433, 8363,
    3461, 6359, 5113, 6361, 3631, 7481, 4259, 6329, 3373, 6151, 3583, 7433, 4019, 6151, 4903, 8599, 3659, 6389, 5441, 6911, 3319, 6163, 3659, 6761,
    3923, 6163, 3319, 6949, 3643, 6911, 3461, 6173, 5449, 8419, 3923, 6173, 4079, 6359, 6121, 6361, 3389, 6653, 3803, 6911, 3331, 8431, 3491, 6299,
    4931, 5791, 3331, 7309, 3389, 6779, 3461, 6673, 4159, 6949, 4391, 5801, 3491, 6329, 3499, 6421, 4093, 7001, 3779, 6389, 5791, 6211, 3803, 5813,
    3989, 6211, 3433, 6343, 3319, 6329, 5441, 6971, 3373, 6949, 3779, 7559, 3923, 6823, 3691, 7243, 4441, 6971, 3491, 6343, 3919, 6361, 4093, 6761,
    3989, 5839, 5281, 6421, 3331, 7703, 4793, 6971, 3919, 8599, 3499, 6359, 5171, 6361, 4831, 6469, 3389, 6779, 3491, 6733, 3499, 7681, 4831, 6911,
    4013, 6389, 3709, 6991, 3691, 8501, 4229, 5869, 3373, 7621, 3461, 7433, 4019, 7001, 3373, 8629, 3719, 5879, 5501, 7703, 3433, 8233, 3719, 6761,
    3701, 6763, 4261, 6469, 5021, 6761, 4493, 6763, 3919, 6421, 4259, 7691, 3989, 6299, 4261, 7723, 3389, 5903, 3659, 7309, 4093, 8191, 3389, 6779,
    4481, 6421, 4273, 6733, 3659, 6911, 4079, 6793, 4951, 7069, 4831, 6551, 3719, 6449, 4273, 6361]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check17153 : witnessCheck certifiedMask zeroList 17153 values17153 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window17153 (n : ℕ) (hlo : 17153 ≤ n) (hhi : n < 17409)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check17153 (by omega) hlo (by simpa [values17153] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values17409 : List ℕ := [3373, 6911, 4259, 6329, 4621, 7681, 3491, 6329, 4409, 6551, 4423, 6553, 3461, 6449, 3881, 6571, 3433, 6343, 4093, 7499, 4013, 6343, 3499, 8191,
    4621, 7001, 4523, 6389, 7933, 6571, 4013, 7691, 3389, 6359, 4951, 6361, 3571, 6359, 4409, 6361, 4903, 7789, 3691, 7703, 4931, 6551, 3583, 6553,
    3989, 6959, 4283, 8219, 3691, 8329, 4111, 7541, 4073, 7499, 5449, 6421, 3491, 6911, 3701, 6389, 3433, 6571, 3571, 6389, 4079, 6991, 3433, 7411,
    3461, 7559, 4931, 7681, 3499, 6823, 3709, 7001, 4013, 6991, 3319, 8389, 4691, 7691, 3881, 6449, 3499, 8179, 3571, 7001, 4019, 7069, 4831, 6421,
    3319, 6653, 3719, 6421, 3583, 6553, 3881, 7079, 4391, 7591, 3331, 6469, 3719, 6911, 4793, 6653, 4159, 7219, 3583, 6551, 3779, 6043, 3919, 6571,
    3331, 6971, 4409, 6449, 4621, 8191, 3461, 6053, 4679, 7789, 4339, 6673, 3319, 6569, 4931, 6571, 4423, 7243, 4153, 8009, 4073, 6991, 3631, 6469,
    4691, 8123, 4583, 6469, 3499, 7591, 4073, 7001, 4079, 6079, 5011, 8431, 3331, 6959, 4229, 7069, 6043, 7603, 3919, 6959, 3803, 6911, 3571, 6673,
    4019, 6971, 3923, 8731, 4441, 8179, 4951, 6971, 3461, 6733, 3919, 7621, 3491, 7841, 4229, 7789, 4951, 7933, 3319, 7253, 4583, 6551, 3373, 6553,
    3989, 7043, 4481, 6121, 3499, 7639, 3659, 7001, 4073, 6653, 3319, 6949, 3373, 6761, 4283, 6569, 4093, 6571, 3331, 7331, 3659, 6959, 5431, 8731,
    4073, 6653, 3779, 6761, 3571, 6673, 3389, 6779, 5021, 6151, 3331, 6553, 3779, 6551, 3989, 6553, 3571, 7309, 3643, 7841, 3389, 6163, 4339, 7681,
    3373, 7043, 3659, 6569, 3583, 6571, 4261, 6173, 4229, 6571, 5113, 6793, 3499, 8123, 5021, 6761]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check17409 : witnessCheck certifiedMask zeroList 17409 values17409 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window17409 (n : ℕ) (hlo : 17409 ≤ n) (hhi : n < 17665)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check17409 (by omega) hlo (by simpa [values17409] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values17665 : List ℕ := [3583, 6763, 3989, 8699, 4283, 7591, 3691, 7603, 4621, 7331, 3659, 6823, 4093, 8629, 4273, 6971, 3389, 6779, 6121, 8443, 3319, 7079, 4013, 7331,
    4759, 6733, 3491, 7079, 4481, 6211, 3631, 6793, 4079, 8009, 4019, 6653, 3571, 8599, 3373, 8291, 3701, 6733, 3499, 7639, 3331, 7001, 3989, 7643,
    4111, 7411, 3691, 7283, 4259, 6761, 3373, 6673, 3319, 7433, 5021, 8233, 3319, 6823, 3719, 8699, 3881, 7243, 4159, 7069, 3433, 6761, 3389, 6653,
    4153, 8419, 3691, 6653, 3719, 7079, 4441, 7411, 3331, 8123, 4679, 8699, 3331, 6793, 3389, 6779, 5171, 7411, 3571, 6673, 4513, 8009, 3701, 6673,
    3631, 8419, 4261, 6911, 4283, 6793, 3919, 7411, 3433, 7283, 3719, 7703, 3583, 8431, 3461, 7433, 4229, 6911, 3583, 6733, 3719, 6299, 5021, 7481,
    3643, 8443, 4019, 7079, 3461, 7433, 5869, 7723, 3373, 8171, 3719, 6823, 4153, 8599, 5399, 8111, 4229, 6949, 6151, 6421, 3571, 6359, 4073, 6361,
    4093, 6763, 4339, 6329, 3923, 6911, 3691, 6733, 3659, 7331, 4079, 6733, 3631, 8419, 3433, 6971, 3389, 6343, 5689, 8629, 3373, 7331, 3881, 6449,
    3373, 8431, 3491, 6389, 4259, 6971, 3433, 6793, 3881, 6359, 5711, 6361, 3643, 6763, 3779, 6761, 3491, 6763, 3499, 6469, 4831, 7001, 4481, 7243,
    4159, 6991, 4679, 7253, 3389, 6779, 5011, 8731, 3389, 6779, 4409, 6421, 3631, 6823, 3719, 6389, 5441, 6971, 3583, 6793, 3659, 8849, 3461, 6793,
    3691, 7219, 4111, 6911, 3491, 8783, 4513, 8839, 3701, 7283, 3779, 7549, 3643, 6991, 3461, 6449, 4583, 7411, 3643, 7933, 3499, 7559, 7841, 6421,
    3709, 6823, 3919, 8219, 3803, 6823, 4111, 8179, 3433, 7481, 3779, 6469, 3709, 8599, 4093, 7433]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check17665 : witnessCheck certifiedMask zeroList 17665 values17665 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window17665 (n : ℕ) (hlo : 17665 ≤ n) (hhi : n < 17921)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check17665 (by omega) hlo (by simpa [values17665] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem positivebatch06_sound (n : ℕ) (hlo : 15361 ≤ n) (hhi : n < 17921)
    (hn : n ∉ listed) : a n ≠ 0 := by
  by_cases h15617 : n < 15617
  · exact window15361 n (by omega) (by omega) hn
  by_cases h15873 : n < 15873
  · exact window15617 n (by omega) (by omega) hn
  by_cases h16129 : n < 16129
  · exact window15873 n (by omega) (by omega) hn
  by_cases h16385 : n < 16385
  · exact window16129 n (by omega) (by omega) hn
  by_cases h16641 : n < 16641
  · exact window16385 n (by omega) (by omega) hn
  by_cases h16897 : n < 16897
  · exact window16641 n (by omega) (by omega) hn
  by_cases h17153 : n < 17153
  · exact window16897 n (by omega) (by omega) hn
  by_cases h17409 : n < 17409
  · exact window17153 n (by omega) (by omega) hn
  by_cases h17665 : n < 17665
  · exact window17409 n (by omega) (by omega) hn
  exact window17665 n (by omega) (by omega) hn


end A278341Finite

namespace A278341Finite

open OMA.S_oeis_a278341


set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values17921 : List ℕ := [4229, 6949, 5581, 7591, 3631, 8123, 4409, 6971, 4153, 8731, 3659, 6449, 5171, 6551, 4093, 6553, 3719, 7331, 3491, 8191, 3691, 7639, 5791, 6971,
    3989, 7043, 4549, 6991, 3433, 6971, 4409, 6469, 3433, 6571, 3491, 7499, 4679, 6911, 4273, 7603, 3491, 7253, 3803, 6991, 6043, 8233, 4019, 7481,
    3461, 6991, 3499, 7069, 4621, 7001, 4793, 7643, 3499, 7621, 4159, 7001, 3659, 7079, 7603, 7681, 4261, 7499, 4679, 6469, 3691, 8329, 3779, 7283,
    4013, 6911, 3571, 6949, 3719, 6551, 4679, 6553, 4261, 7933, 5501, 8573, 3461, 6959, 4159, 6949, 3461, 8219, 4481, 7723, 4111, 7681, 3701, 6569,
    4409, 6571, 3583, 8599, 3319, 7043, 4391, 7411, 3709, 7069, 3659, 7541, 3491, 6971, 3709, 6949, 3583, 6551, 4493, 6553, 4273, 6991, 3803, 7331,
    3491, 6959, 5281, 7741, 3331, 6959, 3989, 7001, 4423, 6991, 3719, 6569, 4931, 6571, 4153, 6673, 3499, 6971, 4409, 7001, 4261, 8329, 3803, 8573,
    3491, 7723, 4159, 8101, 3491, 6551, 4481, 6553, 4951, 6991, 4073, 7643, 4943, 6991, 6673, 7723, 3499, 8291, 5171, 7001, 3319, 7219, 4079, 6569,
    4493, 6571, 3691, 7789, 3803, 7481, 3881, 7243, 4153, 7741, 3571, 6653, 3719, 7043, 4621, 8443, 3803, 7253, 4019, 7549, 3331, 7243, 3701, 7499,
    4073, 7681, 3571, 6733, 3779, 7559, 3881, 6673, 3319, 7219, 3583, 7691, 4079, 7043, 3709, 7069, 3373, 7043, 5171, 7789, 5011, 8713, 3923, 6653,
    4409, 7079, 3583, 8101, 3919, 7433, 5021, 6761, 3331, 6763, 3719, 7541, 3923, 7283, 4111, 7069, 3643, 7541, 4523, 6673, 3319, 8191, 4513, 7673,
    3389, 6779, 4831, 8431, 3631, 7079, 4889, 7681, 4273, 8101, 3659, 6653, 5381, 7741, 6421, 6793]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check17921 : witnessCheck certifiedMask zeroList 17921 values17921 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window17921 (n : ℕ) (hlo : 17921 ≤ n) (hhi : n < 18177)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check17921 (by omega) hlo (by simpa [values17921] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values18177 : List ℕ := [4943, 7691, 3923, 6733, 3331, 8839, 4261, 7331, 3659, 7283, 5869, 7321, 3571, 7481, 4229, 6673, 3373, 8731, 3881, 8573, 4079, 7219, 6733, 7243,
    3571, 7643, 3923, 7541, 4621, 6823, 4229, 6761, 4583, 6763, 4261, 7309, 3583, 8291, 4073, 6733, 4339, 8179, 3631, 8291, 3659, 7243, 6211, 7321,
    3389, 6779, 4079, 7621, 3373, 8191, 4409, 7253, 5021, 7331, 3631, 7933, 4079, 8699, 4409, 6793, 3631, 8839, 3643, 6761, 4391, 6763, 4159, 8179,
    3433, 7541, 4259, 6733, 3583, 7591, 3701, 7283, 5333, 7549, 3643, 8191, 3389, 6779, 6911, 7411, 3373, 7219, 3779, 7559, 3701, 6823, 3709, 8233,
    4153, 7841, 3659, 6793, 4423, 7219, 3923, 6761, 3989, 6763, 5641, 7621, 3691, 7433, 4523, 7309, 4999, 7243, 3659, 8363, 4931, 6911, 3919, 8329,
    3389, 6779, 4283, 7253, 4111, 7219, 3923, 7331, 3461, 6823, 4903, 9109, 3631, 7331, 3989, 6793, 3433, 7411, 3803, 7703, 4793, 8389, 5419, 6733,
    3631, 8573, 5501, 8861, 3919, 7243, 4019, 7841, 4013, 7243, 5449, 6949, 3373, 7481, 3989, 7253, 3919, 8179, 3691, 7253, 3719, 6823, 5431, 7681,
    3631, 4583, 5333, 6761, 3433, 6763, 4621, 7499, 5381, 6971, 3691, 7309, 4159, 6911, 3701, 8291, 3691, 8629, 4931, 8573, 3389, 6779, 4339, 7309,
    3461, 7283, 4019, 8443, 3643, 6991, 3701, 8573, 3659, 7331, 4759, 6793, 3499, 7673, 4013, 4621, 3433, 7723, 4159, 8699, 4493, 7331, 3709, 7309,
    4481, 6911, 3719, 6949, 3709, 8329, 4493, 7691, 3659, 7499, 4951, 7321, 3461, 6959, 4493, 7321, 5563, 6823, 3719, 7433, 5501, 7331, 4903, 7549,
    3719, 6971, 4889, 7933, 4441, 9103, 5441, 8501, 3779, 7043, 4339, 8389, 3491, 6911, 4691, 6949]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check18177 : witnessCheck certifiedMask zeroList 18177 values18177 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window18177 (n : ℕ) (hlo : 18177 ≤ n) (hhi : n < 18433)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check18177 (by omega) hlo (by simpa [values18177] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values18433 : List ℕ := [6361, 8101, 3989, 7499, 5399, 6991, 4513, 9199, 3461, 4679, 4391, 7541, 3499, 8713, 4079, 7001, 3701, 7741, 3919, 7069, 3433, 4691, 4703, 7499,
    4513, 7411, 3803, 7481, 3701, 7079, 6991, 8731, 3491, 4703, 4523, 6949, 3691, 7411, 3881, 7499, 3803, 6991, 4093, 9133, 3709, 6959, 4073, 7433,
    3499, 8179, 4013, 7001, 3701, 7549, 4759, 7621, 3701, 6971, 4079, 7433, 5581, 7411, 3779, 4733, 3719, 6911, 4999, 8431, 3491, 8573, 4073, 7841,
    3709, 7549, 4409, 8009, 3461, 6991, 4111, 8179, 4013, 7541, 3779, 7069, 3499, 9199, 4093, 7001, 3719, 4759, 4831, 7621, 3571, 7043, 4229, 7481,
    4093, 9109, 3779, 7559, 4283, 7681, 4423, 6949, 3779, 7559, 4703, 7481, 5419, 7639, 3803, 7691, 7481, 6959, 3919, 7591, 3583, 7841, 4409, 7069,
    5431, 8893, 3923, 4793, 4259, 6971, 5563, 7603, 4261, 7043, 3803, 7481, 4111, 8233, 4409, 7481, 3491, 7591, 4441, 8839, 4391, 8783, 4733, 7603,
    4549, 6991, 3803, 7643, 4691, 7499, 5791, 7681, 3499, 7499, 4259, 7001, 3571, 7723, 3989, 8969, 4931, 4831, 4153, 7549, 4019, 7079, 4679, 7541,
    4261, 7219, 4073, 8171, 3779, 7559, 4159, 7549, 4153, 7673, 5189, 7639, 3583, 8731, 3881, 7643, 3779, 7559, 4093, 9199, 4159, 7643, 4481, 7541,
    3571, 7243, 4759, 7541, 3881, 7043, 4441, 7549, 4013, 8291, 4283, 7253, 4423, 7591, 4013, 7703, 3779, 7559, 4093, 7741, 3631, 7559, 4493, 7691,
    3583, 7591, 4019, 4889, 3803, 7681, 4111, 7069, 4079, 8171, 5519, 7681, 3571, 7603, 4153, 7691, 3803, 4903, 4903, 7621, 3643, 7691, 4889, 8009,
    4093, 7591, 4159, 7703, 4259, 7591, 4111, 7621, 4261, 7703, 5021, 8893, 3583, 7603, 3989, 8609]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check18433 : witnessCheck certifiedMask zeroList 18433 values18433 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window18433 (n : ℕ) (hlo : 18433 ≤ n) (hhi : n < 18689)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check18433 (by omega) hlo (by simpa [values18433] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values18689 : List ℕ := [3803, 7243, 3919, 7309, 3803, 4931, 4481, 7723, 4999, 7639, 3881, 7253, 3659, 7219, 5431, 7321, 3919, 4943, 4523, 7621, 3631, 8641, 4391, 8783,
    3923, 4951, 4513, 6343, 4079, 8009, 3881, 7673, 4111, 7639, 4931, 8111, 4283, 7243, 5113, 7681, 3571, 7283, 5171, 6359, 3643, 6361, 3881, 7253,
    5573, 7219, 4153, 7681, 3881, 9203, 5501, 7841, 3631, 7789, 4019, 8291, 3923, 7691, 4159, 8419, 3583, 8963, 4931, 7309, 4339, 8599, 4073, 7673,
    4229, 4999, 4153, 7681, 3659, 7283, 5189, 7321, 3643, 7723, 4079, 7253, 5021, 5011, 3919, 8419, 4493, 7331, 4523, 9241, 3631, 7723, 3923, 5021,
    3701, 7703, 4549, 7741, 4493, 7703, 4229, 7309, 4093, 6421, 3919, 8363, 5189, 7841, 4093, 7741, 3659, 7283, 3923, 7321, 3643, 7219, 4259, 6569,
    3881, 6571, 3919, 7219, 4423, 7331, 4229, 7433, 3919, 7951, 3923, 7841, 3719, 6449, 5641, 7741, 3923, 8219, 4583, 7309, 3691, 7243, 3989, 8123,
    5441, 8171, 4111, 7243, 3659, 7559, 6053, 7253, 5641, 6469, 5171, 8501, 3881, 7253, 4549, 7789, 3631, 7331, 4259, 8419, 5281, 7951, 3631, 7433,
    4409, 7411, 4999, 8893, 3719, 8009, 5381, 7481, 3691, 9133, 4079, 7499, 4283, 7283, 4951, 7789, 3643, 6761, 4259, 5113, 3319, 8839, 3643, 7433,
    3989, 7499, 5011, 9421, 3701, 8963, 4409, 7841, 4273, 7933, 3389, 6653, 3923, 7411, 4093, 7309, 3919, 8291, 4283, 7621, 3331, 7309, 4273, 7481,
    3659, 6793, 5449, 7321, 4283, 7541, 3659, 6673, 4153, 7321, 3989, 7433, 5189, 7331, 4153, 7243, 3701, 7499, 4283, 6551, 3919, 6553, 3779, 7481,
    3923, 7253, 4111, 7549, 3923, 5171, 3989, 6823, 3709, 7681, 3631, 8861, 3779, 6569, 6571, 6571]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check18689 : witnessCheck certifiedMask zeroList 18689 values18689 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window18689 (n : ℕ) (hlo : 18689 ≤ n) (hhi : n < 18945)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check18689 (by omega) hlo (by simpa [values18689] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values18945 : List ℕ := [4229, 7499, 5813, 7691, 4513, 9319, 3989, 5189, 4493, 8101, 4261, 8599, 3719, 8501, 6299, 7283, 4441, 8629, 3643, 7481, 4931, 8009, 4339, 8101,
    3691, 7691, 4931, 6733, 5431, 7591, 3691, 8123, 4409, 8111, 3433, 7723, 3779, 7499, 4013, 8641, 3373, 7309, 5189, 7541, 3701, 7621, 4621, 7933,
    4513, 9203, 3659, 7549, 4759, 7321, 4013, 6761, 4481, 6763, 4273, 7411, 3709, 7559, 4793, 7331, 4261, 7951, 3319, 7643, 4073, 7591, 4153, 7933,
    3389, 6779, 3881, 7433, 4261, 7639, 4283, 6911, 3719, 6653, 4159, 7411, 3803, 8573, 3719, 6793, 4273, 7951, 3331, 9413, 3989, 7591, 4093, 7321,
    3779, 7559, 4691, 5281, 4273, 6673, 4679, 8111, 4073, 7331, 5011, 8389, 3803, 9431, 3719, 7673, 4759, 8101, 3691, 7541, 3989, 6823, 5281, 7681,
    3989, 7643, 4703, 7481, 5449, 8713, 4229, 6959, 4013, 7481, 4111, 9109, 3779, 7559, 3701, 8101, 4261, 8179, 4073, 6971, 4013, 7499, 5113, 7411,
    3803, 7643, 4679, 7499, 4831, 8191, 3491, 5333, 4019, 7481, 6763, 8233, 3691, 8123, 3923, 6991, 3433, 6733, 4409, 8171, 4013, 7433, 3499, 9043,
    4013, 7001, 3719, 7499, 3919, 9049, 3373, 7673, 3701, 7603, 4093, 7741, 3803, 7643, 4733, 7541, 4261, 7411, 3881, 8573, 4583, 6761, 4261, 6763,
    3709, 7691, 4391, 7621, 4759, 7549, 4093, 5381, 3779, 7559, 6673, 8101, 4423, 6911, 3389, 6779, 4273, 9421, 4703, 7043, 3719, 7481, 4093, 8101,
    3461, 5399, 5531, 7681, 4093, 6793, 4229, 8609, 5879, 7723, 4159, 7789, 4153, 7691, 3779, 7499, 4339, 7591, 4111, 8573, 4259, 5419, 6211, 7591,
    3881, 7703, 5399, 6949, 4423, 7603, 4889, 7079, 3803, 5431, 4111, 6823, 4703, 6959, 3803, 7481]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check18945 : witnessCheck certifiedMask zeroList 18945 values18945 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window18945 (n : ℕ) (hlo : 18945 ≤ n) (hhi : n < 19201)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check18945 (by omega) hlo (by simpa [values18945] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values19201 : List ℕ := [4111, 8539, 4423, 5441, 4073, 7723, 3919, 7591, 3881, 6971, 5441, 5449, 6121, 7621, 3923, 8363, 4079, 7499, 4903, 7603, 3491, 7703, 3803, 7741,
    4441, 7549, 4259, 8291, 3923, 6991, 4261, 7639, 4073, 9431, 3779, 7559, 3499, 7621, 3433, 7001, 4079, 5479, 4153, 4951, 3881, 5483, 4793, 8291,
    5479, 8191, 4409, 8963, 5531, 8171, 3571, 7639, 3989, 8171, 6449, 7541, 3919, 8179, 4153, 5501, 4481, 7673, 4759, 7549, 3923, 8291, 5189, 7789,
    4093, 7681, 4159, 8219, 3779, 7559, 3583, 7603, 3881, 5519, 3803, 6911, 3919, 8329, 4679, 7841, 4493, 7673, 4159, 4999, 3923, 5531, 3461, 7703,
    4159, 7621, 4943, 8363, 5381, 7933, 4423, 5011, 4013, 8219, 4943, 7069, 4111, 7591, 4229, 8699, 5441, 5021, 4441, 7639, 4019, 7079, 4481, 7643,
    3919, 6949, 4831, 7841, 3803, 5563, 6163, 7741, 3923, 9539, 5501, 6959, 4423, 7741, 4523, 5573, 5399, 8291, 4441, 7621, 4339, 8363, 4493, 5581,
    4423, 8389, 3989, 8291, 3881, 7673, 4831, 9049, 4153, 8501, 3491, 7243, 3919, 7639, 4513, 7841, 3989, 7643, 4153, 6991, 3923, 7253, 5519, 7691,
    4441, 9403, 3499, 9029, 4703, 7001, 3631, 7789, 4159, 8009, 3881, 7703, 3571, 7789, 4513, 6971, 4259, 5623, 4339, 8329, 4153, 8111, 5171, 7673,
    4153, 8731, 3491, 7283, 4679, 7951, 3643, 7681, 3989, 8123, 4073, 5641, 3583, 5113, 4019, 8699, 4013, 7691, 3499, 8329, 4273, 7001, 4079, 7043,
    5563, 7741, 4283, 8363, 4019, 7309, 5281, 6571, 3919, 8573, 4679, 7841, 4903, 9463, 3659, 8009, 3923, 7321, 5011, 8179, 4079, 8501, 3881, 8573,
    4441, 7069, 4093, 7331, 4391, 8363, 4759, 8191, 4013, 8171, 4691, 5689, 4423, 8731, 3919, 7043]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check19201 : witnessCheck certifiedMask zeroList 19201 values19201 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window19201 (n : ℕ) (hlo : 19201 ≤ n) (hhi : n < 19457)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check19201 (by omega) hlo (by simpa [values19201] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values19457 : List ℕ := [5519, 7219, 4261, 7741, 3989, 8609, 3923, 5171, 4093, 7789, 4889, 8861, 4283, 7951, 5431, 8389, 4013, 5711, 4259, 8219, 4999, 8419, 4111, 8111,
    3881, 5189, 4273, 8101, 4019, 9029, 5189, 8431, 4441, 8233, 3319, 7079, 4931, 8111, 3691, 8539, 3989, 8219, 4583, 8443, 3631, 8419, 4273, 7001,
    4229, 6653, 5449, 7789, 4013, 8573, 4889, 8233, 4513, 8431, 3331, 9029, 4229, 7841, 4273, 7933, 4019, 7283, 3923, 7411, 3643, 6673, 4079, 8009,
    4073, 8443, 3709, 8629, 4523, 8111, 4733, 8599, 4999, 7951, 3583, 8171, 4079, 9043, 8731, 7951, 4013, 7043, 4943, 7309, 5689, 7933, 3719, 8573,
    4793, 5791, 3571, 8599, 3659, 8111, 5333, 7321, 5011, 8179, 4153, 5801, 3923, 8609, 5479, 7951, 4073, 7331, 3989, 7069, 5641, 5281, 4159, 5813,
    4259, 8599, 3583, 8713, 4079, 7079, 5171, 8101, 4153, 6733, 4759, 8219, 5573, 9103, 4111, 7219, 4073, 7481, 3989, 8009, 4159, 8539, 3373, 8861,
    4259, 5839, 4273, 6421, 4079, 8123, 5483, 8329, 4093, 7933, 4931, 7499, 4013, 6761, 4339, 6763, 6329, 8171, 4013, 8101, 3691, 8539, 4283, 9431,
    4019, 5333, 5563, 7951, 4073, 8111, 3389, 5869, 4093, 8731, 3631, 8699, 5399, 8191, 4513, 7681, 3701, 5879, 4013, 7321, 3571, 6793, 4679, 7541,
    4283, 7411, 4339, 6469, 4283, 7331, 3989, 7243, 3709, 8599, 3643, 8291, 4679, 7549, 5581, 9421, 3779, 5903, 5519, 8389, 3583, 7951, 3779, 7433,
    5021, 5381, 3631, 6823, 3719, 8699, 5483, 8233, 5449, 7309, 5011, 9491, 4391, 8009, 4159, 8101, 4153, 8171, 3659, 5399, 4951, 7321, 4493, 7283,
    3989, 7591, 3643, 7741, 4159, 8219, 4013, 7331, 3691, 8839, 4889, 8969, 4493, 7603, 4549, 5419]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check19457 : witnessCheck certifiedMask zeroList 19457 values19457 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window19457 (n : ℕ) (hlo : 19457 ≤ n) (hhi : n < 19713)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check19457 (by omega) hlo (by simpa [values19457] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values19713 : List ℕ := [3803, 8291, 4019, 7603, 5113, 8101, 3433, 7481, 3881, 7219, 5431, 5431, 3701, 9803, 5813, 7621, 4153, 8863, 3659, 8363, 4073, 5441, 4339, 6553,
    4229, 7499, 4073, 8123, 3709, 5449, 5441, 7331, 4013, 7243, 4999, 7789, 4423, 7643, 4079, 6569, 4153, 6571, 3691, 7253, 4019, 8171, 5449, 8713,
    3719, 8783, 4073, 6911, 3631, 8179, 5399, 9029, 4523, 8713, 5011, 5479, 4093, 8291, 3461, 5483, 6043, 8101, 4093, 7541, 5189, 8699, 4423, 7411,
    4441, 7283, 5573, 7549, 3643, 8731, 3709, 8009, 5531, 5501, 3691, 8179, 3779, 7559, 4733, 7841, 4159, 6949, 4093, 7481, 3923, 6043, 4549, 8191,
    4013, 7703, 3719, 5519, 5011, 8431, 3701, 6053, 4889, 8539, 4423, 8101, 3319, 7499, 4073, 5531, 4153, 8233, 4229, 8849, 4391, 7591, 3709, 9109,
    5021, 7331, 3491, 6653, 4159, 7951, 4111, 8783, 4229, 6079, 6151, 6991, 3331, 7433, 4889, 7741, 4621, 8233, 3499, 8573, 4493, 7001, 4441, 5563,
    4679, 9929, 5483, 7621, 4441, 9199, 4093, 7541, 3989, 5573, 5419, 8191, 3881, 8501, 5381, 7499, 5791, 5581, 3881, 6959, 4079, 7639, 4513, 7591,
    3779, 7559, 6761, 6121, 3691, 8629, 4259, 6971, 4493, 8171, 4261, 7603, 4153, 7481, 3803, 7043, 5839, 8179, 3491, 8963, 4259, 7789, 4423, 9241,
    3701, 8123, 5333, 6991, 5563, 7621, 4159, 7499, 4013, 6151, 3499, 5623, 4679, 7001, 4481, 7681, 3709, 7069, 4153, 8501, 4019, 6163, 4999, 7639,
    3373, 7691, 3779, 7079, 4423, 5641, 4159, 6173, 3989, 8219, 4441, 8893, 3719, 7703, 4493, 6761, 3919, 6763, 5419, 7841, 4283, 8363, 3919, 8233,
    3923, 7541, 4943, 8363, 4339, 7321, 3923, 7043, 3389, 6779, 4513, 7591, 4259, 7643, 6173, 7331]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check19713 : witnessCheck certifiedMask zeroList 19713 values19713 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window19713 (n : ℕ) (hlo : 19713 ≤ n) (hhi : n < 19969)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check19713 (by omega) hlo (by simpa [values19713] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values19969 : List ℕ := [4093, 7681, 3779, 7559, 5171, 6211, 4759, 6793, 4229, 8609, 3803, 7691, 4621, 5689, 4153, 7481, 4013, 7069, 5479, 8101, 4283, 9431, 5441, 7703,
    4273, 7621, 3571, 7079, 4019, 8111, 4513, 9043, 3881, 7499, 4523, 5711, 4111, 6823, 5449, 9029, 4481, 8123, 5581, 7639, 4283, 7691, 5441, 7603,
    4759, 8431, 3583, 8501, 4481, 8539, 5581, 8431, 4153, 7703, 6173, 7789, 4273, 7741, 5171, 8609, 4073, 7621, 4549, 8419, 4159, 9431, 3701, 7933,
    4261, 9319, 4493, 7541, 4079, 7673, 4339, 7411, 3433, 8963, 3881, 7549, 5281, 7681, 3709, 7643, 5813, 7951, 3571, 8101, 3779, 6299, 5711, 7691,
    4273, 8179, 4679, 8699, 4493, 7433, 4549, 7219, 4093, 8291, 3719, 7703, 3919, 7789, 4733, 7841, 4679, 8123, 3583, 5791, 3881, 7673, 5333, 8501,
    4153, 9043, 3989, 6329, 4523, 5801, 4621, 7243, 4409, 9491, 5483, 8731, 4159, 9043, 4423, 7691, 3461, 5813, 5623, 8389, 3803, 9623, 4259, 7789,
    4513, 7741, 3631, 7703, 4079, 7481, 4831, 8233, 4691, 6359, 4583, 6361, 4339, 8539, 3919, 8609, 4523, 7841, 4759, 5839, 4013, 9791, 3881, 7219,
    6793, 8179, 3643, 8861, 5399, 6959, 5641, 9241, 4019, 7643, 5519, 8629, 4831, 8191, 4019, 6389, 4283, 6971, 4549, 8539, 4549, 10079, 4283, 7243,
    3919, 5869, 4273, 7841, 3491, 8573, 6079, 9109, 3923, 7253, 3659, 5879, 6421, 6991, 3881, 7673, 4229, 7541, 3631, 9133, 3499, 8699, 4283, 6421,
    4549, 7549, 4409, 9479, 4733, 7951, 4951, 8233, 4153, 7691, 3779, 5903, 4339, 9241, 4261, 7283, 4409, 7789, 3643, 7621, 4159, 7703, 5483, 8101,
    5623, 9343, 3919, 6449, 4583, 7841, 4423, 8329, 3989, 8111, 3923, 8501, 4621, 7639, 4273, 8111]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check19969 : witnessCheck certifiedMask zeroList 19969 values19969 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window19969 (n : ℕ) (hlo : 19969 ≤ n) (hhi : n < 20225)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check19969 (by omega) hlo (by simpa [values19969] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values20225 : List ℕ := [4583, 7043, 4759, 7591, 4391, 8123, 5801, 6469, 9103, 8641, 3659, 8123, 4259, 7321, 4903, 7603, 4229, 8963, 3803, 7741, 4951, 8629, 6469, 7331,
    4583, 8291, 3919, 7069, 4073, 7841, 3701, 7673, 4759, 7621, 3923, 9203, 4679, 7079, 4903, 7411, 3881, 8783, 3989, 9661, 4423, 9403, 3709, 8849,
    4703, 7691, 4831, 7639, 4019, 8171, 5519, 7643, 5791, 9199, 4513, 8171, 4283, 7433, 4999, 8329, 4621, 9203, 3719, 7789, 4093, 9631, 4339, 8849,
    5333, 8009, 3691, 8713, 3989, 8783, 4523, 8191, 4261, 7723, 5189, 8861, 4703, 7673, 5011, 10069, 5441, 6551, 4013, 6553, 5419, 7681, 3701, 9791,
    5501, 8363, 6421, 7741, 3571, 8219, 4019, 7411, 4111, 8443, 4481, 6569, 4733, 6571, 3709, 6043, 4409, 8969, 4691, 7703, 3919, 10039, 4703, 7841,
    3881, 6053, 5689, 8389, 3583, 7433, 3989, 7499, 5281, 9631, 3719, 8573, 5519, 8839, 4951, 7723, 4019, 8123, 4703, 7951, 4423, 9109, 5563, 8849,
    4391, 8783, 4759, 6079, 4943, 8111, 4391, 8699, 4549, 7741, 4703, 8861, 5171, 8009, 6421, 9661, 4073, 8123, 5483, 8501, 4951, 8101, 3989, 8609,
    5381, 7541, 4513, 9733, 4079, 7481, 3881, 8111, 3319, 7219, 4733, 8291, 4259, 9319, 5689, 8731, 4073, 8171, 3779, 7559, 4153, 6121, 4523, 6653,
    4229, 8179, 4153, 9463, 3919, 8009, 4583, 7841, 3331, 7243, 5689, 9491, 3923, 8191, 4159, 8713, 4273, 8111, 4073, 6673, 5449, 8599, 4013, 8501,
    4679, 8179, 5791, 6151, 3631, 8123, 4079, 8609, 4093, 8731, 4019, 8969, 4283, 7951, 4759, 6163, 4259, 7541, 3803, 8171, 4111, 9403, 4423, 9491,
    4691, 6173, 4549, 8179, 3643, 8363, 5711, 8233, 4513, 7621, 3779, 7559, 4259, 7841, 5011, 8191]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check20225 : witnessCheck certifiedMask zeroList 20225 values20225 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window20225 (n : ℕ) (hlo : 20225 ≤ n) (hhi : n < 20481)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check20225 (by omega) hlo (by simpa [values20225] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem positivebatch07_sound (n : ℕ) (hlo : 17921 ≤ n) (hhi : n < 20481)
    (hn : n ∉ listed) : a n ≠ 0 := by
  by_cases h18177 : n < 18177
  · exact window17921 n (by omega) (by omega) hn
  by_cases h18433 : n < 18433
  · exact window18177 n (by omega) (by omega) hn
  by_cases h18689 : n < 18689
  · exact window18433 n (by omega) (by omega) hn
  by_cases h18945 : n < 18945
  · exact window18689 n (by omega) (by omega) hn
  by_cases h19201 : n < 19201
  · exact window18945 n (by omega) (by omega) hn
  by_cases h19457 : n < 19457
  · exact window19201 n (by omega) (by omega) hn
  by_cases h19713 : n < 19713
  · exact window19457 n (by omega) (by omega) hn
  by_cases h19969 : n < 19969
  · exact window19713 n (by omega) (by omega) hn
  by_cases h20225 : n < 20225
  · exact window19969 n (by omega) (by omega) hn
  exact window20225 n (by omega) (by omega) hn


end A278341Finite

namespace A278341Finite

open OMA.S_oeis_a278341


set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values20481 : List ℕ := [3989, 8219, 3923, 8111, 4111, 8599, 4889, 8969, 4703, 9043, 4759, 7309, 4523, 8171, 4409, 6733, 4759, 8539, 4441, 9413, 3659, 8179, 7741, 6211,
    4273, 7043, 6359, 7591, 3373, 8893, 4111, 8009, 4733, 7331, 4831, 7933, 4339, 9431, 4073, 7603, 4549, 8233, 3803, 6761, 4283, 6763, 4999, 8641,
    4013, 8291, 4079, 7069, 6121, 7681, 4583, 8123, 4409, 7621, 5563, 8863, 3389, 6779, 4793, 7691, 4111, 9463, 5399, 8609, 4481, 8443, 5011, 8179,
    4733, 8291, 4481, 6793, 4159, 8599, 4073, 7643, 3989, 8969, 6361, 8191, 3691, 8783, 5573, 8329, 4153, 7933, 4079, 9203, 4493, 9491, 4759, 7723,
    4759, 9491, 4481, 8291, 4159, 8863, 5113, 8171, 3701, 6823, 5419, 7951, 4583, 7673, 6329, 6299, 5581, 7411, 4111, 9539, 5483, 7681, 4093, 8641,
    3709, 8363, 4493, 8101, 3571, 8233, 4159, 7691, 4013, 9241, 4621, 8893, 4513, 8111, 3881, 7433, 4339, 8329, 4513, 7703, 3719, 6329, 6571, 9241,
    4259, 8123, 5483, 8389, 3433, 9043, 4259, 8219, 4523, 9661, 4111, 6343, 4339, 8699, 4481, 7723, 4159, 7789, 4513, 8861, 4793, 8009, 5449, 7951,
    4073, 9203, 5801, 6359, 4273, 6361, 5021, 9803, 4409, 7741, 4273, 9043, 4079, 9689, 4013, 7481, 4441, 9049, 5189, 9689, 4391, 8431, 7309, 8713,
    4283, 6911, 3989, 8893, 5623, 8389, 3881, 8573, 4481, 6389, 5113, 8101, 3461, 8363, 6449, 8849, 4093, 8731, 3919, 9413, 5531, 7841, 5641, 9103,
    4229, 8171, 3923, 8861, 5449, 8329, 4513, 8291, 4409, 7243, 4999, 8419, 4831, 9431, 5189, 6949, 4093, 6421, 4549, 7253, 6653, 8191, 4153, 8431,
    4229, 6959, 4013, 7541, 3631, 8839, 4679, 9749, 4073, 10243, 4159, 7549, 4423, 6971, 4019, 8233]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check20481 : witnessCheck certifiedMask zeroList 20481 values20481 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window20481 (n : ℕ) (hlo : 20481 ≤ n) (hhi : n < 20737)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check20481 (by omega) hlo (by simpa [values20481] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values20737 : List ℕ := [4999, 8101, 4943, 8501, 3779, 6449, 4903, 9661, 3491, 7283, 4229, 8111, 3643, 8863, 4691, 8969, 4583, 6991, 3919, 7789, 4259, 7841, 4583, 8123,
    3499, 6469, 3923, 7001, 4523, 8443, 5419, 9049, 4093, 9491, 5519, 7309, 5641, 7591, 4549, 8363, 4409, 8539, 4903, 8893, 3659, 9413, 4073, 7321,
    4261, 7603, 5519, 8849, 3803, 8501, 4339, 8419, 5501, 7331, 4079, 9203, 4759, 8101, 4931, 8861, 4481, 8219, 6151, 7621, 3919, 7043, 4259, 7841,
    4153, 9133, 4261, 8573, 3923, 9431, 5563, 8179, 4549, 8291, 4931, 8123, 4159, 7639, 4093, 8501, 4493, 7643, 5449, 8191, 4283, 10343, 3989, 7069,
    4153, 9241, 4273, 8573, 4889, 8599, 4951, 9883, 4259, 7079, 4073, 6551, 3691, 6553, 5869, 8609, 4481, 7933, 4999, 8893, 4703, 9431, 4079, 7673,
    5689, 9241, 4111, 9413, 4889, 6569, 4903, 6571, 3701, 8363, 5399, 7951, 4273, 8233, 4229, 8609, 4493, 7411, 4951, 8179, 4679, 9431, 4013, 8641,
    3709, 9043, 4093, 6971, 4523, 7703, 4759, 8191, 4153, 8363, 4019, 8389, 4903, 6991, 3491, 7433, 6359, 8609, 6163, 7933, 3499, 8963, 8861, 6991,
    3571, 7723, 5189, 8969, 4931, 9463, 3499, 8329, 4513, 7001, 5903, 8219, 4339, 7951, 4111, 10433, 4481, 8419, 6211, 7741, 4409, 8009, 6299, 8291,
    3583, 8233, 3319, 8609, 4523, 8431, 4261, 9049, 4549, 8699, 4283, 9421, 4339, 9103, 4013, 7481, 3881, 6653, 6043, 9109, 4583, 9431, 4679, 8539,
    4423, 8101, 3331, 7043, 5399, 8431, 4273, 9241, 4229, 7499, 7691, 8111, 4513, 6673, 4339, 8861, 4691, 8443, 4999, 7069, 4943, 8861, 4679, 8009,
    4999, 8599, 4283, 9923, 7079, 7069, 6571, 8431, 4229, 8573, 6173, 8291, 4441, 9103, 5189, 7079]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check20737 : witnessCheck certifiedMask zeroList 20737 values20737 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window20737 (n : ℕ) (hlo : 20737 ≤ n) (hhi : n < 20993)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check20737 (by omega) hlo (by simpa [values20737] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values20993 : List ℕ := [4013, 8731, 4441, 8443, 5419, 9479, 4073, 8363, 4339, 8419, 4153, 7541, 4019, 7243, 6079, 8629, 4793, 9491, 4079, 7549, 5791, 8431, 4159, 7253,
    6299, 8101, 5281, 8641, 3779, 7559, 4703, 7841, 3631, 6733, 5479, 8111, 3923, 9413, 4831, 8179, 4793, 9791, 4679, 8713, 4549, 9199, 3373, 8123,
    4229, 8539, 7621, 8191, 3571, 7283, 5813, 9109, 3643, 9463, 4339, 10079, 4583, 6761, 3571, 6763, 4339, 9539, 4691, 8363, 5281, 9103, 4073, 10457,
    5171, 7603, 5689, 8101, 3583, 8963, 3389, 6779, 4273, 8101, 4079, 8573, 4679, 8111, 3583, 8443, 3659, 8969, 4703, 7321, 4423, 6793, 5189, 8171,
    5021, 8123, 4339, 8539, 4283, 7331, 4229, 8123, 7069, 9421, 4273, 8573, 4259, 7639, 4093, 8731, 4261, 7643, 4409, 8191, 4423, 8731, 4759, 8609,
    4073, 9631, 6043, 6823, 5189, 9749, 4073, 10457, 4441, 7219, 5333, 8861, 4079, 8573, 5419, 8431, 4273, 10193, 4079, 7219, 4513, 7951, 4423, 7673,
    6299, 8171, 4111, 8443, 4409, 9029, 4733, 7681, 3691, 7243, 4889, 10079, 4283, 8233, 5431, 8179, 4093, 7691, 4229, 7243, 5839, 8191, 3433, 9791,
    3989, 8609, 5113, 8191, 3631, 7253, 6389, 8641, 4423, 10303, 4159, 8849, 4793, 7411, 3631, 8539, 6793, 10289, 4793, 9241, 3709, 8329, 4273, 8861,
    4733, 7283, 5449, 8599, 3643, 9791, 4409, 8009, 7321, 8641, 4111, 7283, 4409, 8501, 3643, 8233, 3719, 8699, 4283, 6911, 4339, 8233, 6079, 8291,
    4013, 8573, 4549, 7309, 5623, 9431, 3461, 8363, 5839, 8629, 4261, 10607, 3659, 7309, 4153, 7321, 3881, 8699, 5903, 8849, 4903, 8641, 3659, 8969,
    5801, 7321, 4159, 8539, 4759, 9791, 5441, 8713, 4999, 6949, 4273, 7331, 4679, 8329, 5479, 9631]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check20993 : witnessCheck certifiedMask zeroList 20993 values20993 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window20993 (n : ℕ) (hlo : 20993 ≤ n) (hhi : n < 21249)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check20993 (by omega) hlo (by simpa [values20993] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values21249 : List ℕ := [4493, 9803, 4481, 6959, 4903, 9661, 4441, 9623, 5813, 8291, 4423, 9421, 4339, 7499, 4283, 6971, 4513, 8629, 4339, 9029, 4691, 8573, 4951, 8419,
    4153, 8861, 3491, 8863, 4999, 8641, 4153, 8363, 5189, 8699, 5113, 6991, 3691, 8783, 5813, 8699, 4513, 9403, 3499, 8969, 4703, 7001, 3691, 8329,
    4679, 9929, 5021, 9413, 3919, 8329, 6911, 7541, 3701, 8123, 5689, 9421, 3923, 8783, 4229, 7549, 5113, 7411, 3701, 9203, 4679, 9029, 5431, 8731,
    3709, 7559, 5483, 7411, 4903, 8629, 5399, 9929, 4073, 8363, 3709, 9043, 4943, 9551, 4391, 7043, 4549, 8641, 4831, 10487, 3719, 8839, 6421, 7621,
    4409, 7433, 6053, 8431, 4423, 8713, 3719, 8849, 4733, 7591, 4621, 8389, 4759, 10079, 4493, 8443, 4549, 7069, 6361, 8861, 4391, 7603, 4999, 8731,
    3803, 9431, 4259, 7079, 4423, 8191, 4229, 8849, 6389, 9491, 6949, 9421, 4831, 8969, 7481, 7481, 4441, 8419, 4549, 8861, 5171, 8863, 5011, 8419,
    4903, 7481, 4889, 7673, 4999, 8431, 4273, 10343, 4409, 7499, 7321, 7681, 4111, 7643, 4409, 9029, 4441, 8443, 4889, 7499, 6911, 7691, 5281, 8233,
    5689, 8501, 4283, 8783, 4549, 8839, 4903, 9791, 4229, 7703, 5449, 8731, 4423, 9491, 4229, 8849, 6571, 7741, 3571, 7673, 5189, 8849, 4261, 10357,
    3989, 9029, 6911, 7541, 4831, 7723, 5189, 9929, 4931, 8861, 5281, 7549, 5483, 7541, 3881, 8539, 4759, 9631, 3583, 10487, 3779, 7549, 4273, 7741,
    4441, 7703, 5903, 8501, 5011, 9631, 3779, 7559, 4793, 8291, 5431, 8839, 4549, 9539, 4391, 8783, 4621, 7789, 4283, 8171, 3881, 7723, 5479, 9109,
    4013, 8573, 4259, 8179, 9733, 7591, 4261, 8969, 4889, 8861, 4093, 8863, 4019, 10079, 4943, 7591]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check21249 : witnessCheck certifiedMask zeroList 21249 values21249 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window21249 (n : ℕ) (hlo : 21249 ≤ n) (hhi : n < 21505)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check21249 (by omega) hlo (by simpa [values21249] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values21505 : List ℕ := [4621, 7603, 5399, 10529, 3803, 9403, 4549, 7219, 4273, 10457, 4409, 7603, 4999, 9631, 3803, 9413, 5399, 8969, 6991, 7621, 3881, 8609, 6053, 9421,
    4513, 8893, 3919, 8219, 4283, 7621, 4111, 7243, 5399, 9431, 3923, 8573, 5011, 7639, 4423, 9431, 4481, 7253, 5419, 9661, 4523, 10613, 4481, 7639,
    4513, 9967, 3631, 7643, 6359, 8641, 5563, 8863, 3919, 9623, 4943, 7841, 4621, 8599, 5519, 10289, 3923, 9043, 5431, 8389, 4523, 8111, 4493, 7283,
    5419, 9199, 3643, 10607, 4931, 8609, 5563, 7681, 4999, 7673, 6173, 9749, 4903, 8893, 4999, 9479, 5813, 7681, 4339, 8629, 4679, 9491, 4481, 8963,
    3919, 7309, 5333, 7691, 4889, 7703, 5449, 8641, 3923, 8111, 3659, 9029, 5563, 7321, 4513, 7703, 4889, 9029, 4153, 9241, 4079, 8123, 4493, 7331,
    4549, 7723, 6299, 9689, 4523, 8713, 4159, 9043, 4903, 8171, 4391, 7723, 5449, 9049, 5011, 10193, 4229, 8179, 6571, 7741, 4073, 9539, 4679, 8731,
    4093, 9133, 4339, 9413, 7331, 7741, 4621, 7933, 4079, 9551, 4481, 8963, 5581, 9109, 4513, 9551, 3881, 8699, 5479, 9631, 4583, 8171, 3989, 8699,
    5113, 7951, 3691, 8363, 6569, 8179, 5623, 8713, 4549, 8219, 4493, 8501, 4093, 8713, 4549, 9749, 4931, 8191, 5419, 7789, 4583, 9431, 3701, 7933,
    5479, 8731, 4391, 8783, 3989, 7789, 5623, 7411, 4261, 9203, 6299, 9749, 5113, 9421, 3709, 9929, 4943, 7951, 5431, 8863, 4889, 8219, 4013, 9203,
    4111, 8539, 4513, 5531, 4943, 7433, 5419, 9241, 4273, 9203, 3719, 8009, 5563, 10867, 4409, 9413, 4679, 9631, 5563, 9043, 3919, 9479, 4523, 7841,
    4621, 8893, 5189, 8699, 3923, 8783, 3919, 9199, 5333, 7841, 4391, 5563, 4759, 9241, 3923, 9791]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check21505 : witnessCheck certifiedMask zeroList 21505 values21505 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window21505 (n : ℕ) (hlo : 21505 ≤ n) (hhi : n < 21761)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check21505 (by omega) hlo (by simpa [values21505] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values21761 : List ℕ := [4019, 8713, 4423, 0, 4903, 5573, 6053, 9241, 4153, 9133, 4229, 8009, 4943, 5581, 4831, 9403, 5189, 8861, 4703, 8731, 4159, 8599, 6571, 6551,
    4409, 6553, 5449, 9199, 4013, 8291, 4409, 7499, 6121, 8101, 4549, 9689, 5879, 10079, 4441, 9103, 4019, 6569, 4583, 6571, 4153, 8839, 4759, 10289,
    5381, 8893, 5419, 8629, 4423, 8501, 4481, 5623, 4159, 8839, 4423, 8861, 4931, 8849, 6991, 8101, 4423, 8363, 5879, 8329, 6733, 8863, 4259, 8783,
    5483, 5641, 4261, 7933, 4999, 10559, 4073, 8861, 4441, 7549, 4903, 9431, 4679, 7933, 5479, 9109, 4441, 10607, 3779, 7559, 5623, 7951, 4441, 9749,
    5399, 9479, 4273, 8893, 4339, 8363, 4583, 7951, 5563, 8893, 4409, 9929, 4073, 9343, 3319, 8179, 6121, 8111, 4679, 9463, 5449, 9241, 4093, 8963,
    3989, 5689, 8191, 7591, 4679, 6653, 6389, 8389, 5641, 9403, 3989, 9479, 4703, 8171, 3331, 7603, 4759, 8849, 3803, 9203, 4831, 8179, 4493, 5711,
    4583, 6673, 5419, 9319, 4073, 8861, 4679, 8009, 4903, 7621, 4111, 9413, 5879, 8419, 4903, 9403, 4079, 8009, 4703, 9421, 4831, 8233, 5519, 8969,
    4013, 8431, 4441, 7639, 4703, 8171, 4481, 7643, 4999, 9199, 4013, 9413, 4019, 8179, 4513, 10357, 4111, 9029, 4679, 8969, 4093, 9463, 4019, 9539,
    4493, 8191, 5449, 8233, 4229, 9431, 4493, 9043, 5011, 9109, 4523, 8501, 4391, 6733, 4999, 8179, 4733, 10487, 4691, 9733, 6211, 7681, 4093, 10193,
    6173, 9491, 3373, 8191, 4259, 8219, 4733, 5791, 4111, 9133, 6163, 9029, 4703, 9463, 4339, 9403, 4513, 5801, 4679, 6763, 7219, 10039, 4153, 8501,
    4409, 8539, 6571, 8101, 4513, 5813, 6173, 8219, 4273, 9043, 3389, 6779, 4523, 8101, 4549, 7723]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check21761 : witnessCheck certifiedMask zeroList 21761 values21761 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window21761 (n : ℕ) (hlo : 21761 ≤ n) (hhi : n < 22017)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check21761 (by omega) hlo (by simpa [values21761] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values22017 : List ℕ := [4259, 8969, 4523, 9103, 4261, 8233, 5483, 8111, 4523, 6793, 5479, 9049, 4153, 9791, 6449, 5839, 6121, 7741, 4493, 8123, 6359, 8539, 5791, 9343,
    4159, 9539, 4703, 8731, 4273, 8863, 5879, 10079, 4073, 9133, 5581, 8329, 5113, 8291, 3881, 6823, 4549, 9319, 4073, 10613, 4079, 5869, 5563, 8431,
    4283, 9539, 4889, 9109, 4153, 9103, 4079, 5879, 4793, 8171, 4513, 8443, 4549, 9029, 4691, 8291, 4159, 7789, 4583, 8171, 5501, 8363, 5689, 9109,
    4093, 10457, 4229, 8179, 6151, 8191, 4153, 5903, 4679, 8599, 3433, 9133, 4759, 9689, 4703, 8191, 4999, 9133, 4159, 8609, 5531, 9413, 4999, 8389,
    4793, 9791, 5879, 9199, 5419, 8329, 5431, 9203, 4691, 8219, 7321, 8431, 4111, 8363, 7253, 8629, 4903, 10243, 3919, 8219, 4583, 7841, 4111, 8233,
    6173, 10739, 3923, 8641, 4339, 8419, 6361, 6911, 4481, 8233, 4549, 9631, 4831, 9623, 4229, 8363, 6361, 8431, 3461, 10709, 4889, 9109, 4423, 9421,
    5189, 8699, 4733, 9661, 4831, 8443, 5399, 9929, 4493, 9203, 5641, 8539, 5563, 8861, 4793, 8713, 4339, 8389, 4273, 10937, 4229, 6949, 5563, 9631,
    4903, 9923, 6569, 9491, 4831, 10303, 4889, 6959, 5573, 8291, 4441, 9343, 5399, 8699, 4283, 9241, 4621, 9463, 5573, 6971, 4733, 8443, 5419, 8419,
    4153, 8501, 4259, 8713, 5563, 9241, 3491, 9689, 5189, 9479, 4153, 8431, 4159, 10739, 4793, 6991, 4951, 7933, 4259, 10289, 4523, 8731, 3499, 8329,
    5573, 7001, 4691, 6043, 4999, 7789, 4273, 10457, 4259, 8329, 7621, 7951, 4261, 6053, 4229, 8539, 5581, 9661, 4831, 9203, 5333, 7621, 4273, 9403,
    4759, 10289, 4283, 9343, 4999, 8539, 5113, 8501, 4889, 8363, 5449, 9631, 4273, 10487, 3989, 6079]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check22017 : witnessCheck certifiedMask zeroList 22017 values22017 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window22017 (n : ℕ) (hlo : 22017 ≤ n) (hhi : n < 22273)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check22017 (by omega) hlo (by simpa [values22017] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values22273 : List ℕ := [6361, 8641, 4283, 7043, 7043, 9319, 6043, 10243, 4259, 8573, 4793, 9431, 4261, 9103, 3919, 10889, 4283, 7841, 4621, 8389, 4903, 9791, 3923, 8573,
    5449, 9319, 4493, 10193, 5171, 7069, 5623, 11047, 4889, 7673, 4259, 8599, 4273, 9343, 4261, 7079, 6173, 6121, 4951, 9133, 4409, 8609, 4013, 9403,
    4999, 8419, 4703, 7691, 4679, 8863, 5479, 8539, 4283, 9413, 4019, 8419, 4903, 8431, 4273, 7703, 4679, 8629, 4513, 9967, 4691, 9029, 5333, 6151,
    4423, 8443, 5189, 8849, 4583, 8641, 5641, 8629, 6361, 6551, 4283, 6163, 5419, 9661, 4523, 8861, 4229, 8573, 7411, 8641, 4703, 6173, 4889, 9319,
    5563, 9403, 4229, 6569, 4703, 6571, 3571, 9403, 4999, 10979, 4703, 9413, 4441, 7933, 4733, 10937, 4703, 9203, 4339, 8599, 4903, 9431, 5399, 8629,
    6421, 8101, 3881, 9479, 6779, 8609, 3583, 7951, 4339, 10079, 4943, 6211, 4951, 8713, 4679, 8699, 6053, 9431, 4549, 10039, 4943, 8501, 4391, 8123,
    5449, 8629, 4951, 10937, 4259, 7789, 4513, 8731, 4261, 8963, 3989, 9689, 4951, 8641, 4259, 8969, 4733, 10607, 4261, 8713, 5519, 9479, 4073, 8731,
    3319, 8539, 4523, 9791, 4733, 9049, 5689, 10069, 4273, 9491, 4079, 7219, 7741, 8731, 4703, 6653, 6569, 8009, 4273, 10867, 4481, 8699, 6053, 8171,
    3331, 9883, 4339, 8969, 4283, 9421, 3919, 8179, 6421, 7841, 4013, 6673, 4759, 7219, 3923, 9431, 5381, 8849, 6991, 8191, 4493, 7253, 4019, 8699,
    4513, 10663, 4391, 6299, 5333, 8731, 3631, 8863, 4759, 9539, 4931, 9103, 4999, 7243, 4793, 11057, 4391, 8783, 6823, 9241, 4523, 9551, 4409, 7253,
    6361, 9661, 4111, 7283, 4889, 9539, 3643, 8731, 3631, 6329, 4943, 9551, 4513, 8233, 4409, 9029]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check22273 : witnessCheck certifiedMask zeroList 22273 values22273 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window22273 (n : ℕ) (hlo : 22273 ≤ n) (hhi : n < 22529)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check22273 (by omega) hlo (by simpa [values22273] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values22529 : List ℕ := [5021, 9133, 5281, 8629, 6551, 11087, 6911, 6343, 6553, 10159, 4423, 9491, 4409, 7283, 6043, 8641, 3643, 8783, 6653, 8839, 3373, 8101, 3659, 6359,
    4793, 6361, 4423, 8863, 5419, 8849, 4793, 8111, 4549, 8839, 4583, 6761, 4691, 6763, 4759, 7309, 4423, 8861, 4391, 8123, 5563, 10957, 4441, 9923,
    3659, 9661, 4831, 7321, 3389, 6389, 4943, 7951, 5581, 8863, 4999, 9539, 4703, 7331, 4339, 10039, 5573, 10487, 4073, 6793, 4549, 9631, 4153, 9203,
    4931, 8699, 9733, 9421, 4441, 9689, 4079, 9109, 4423, 9343, 3989, 8699, 7331, 6421, 3691, 8713, 5189, 11069, 4493, 8171, 4831, 8329, 6991, 8861,
    4679, 6823, 5869, 8179, 4583, 8573, 4889, 9133, 6421, 8731, 3701, 10529, 5399, 8849, 4621, 8191, 3691, 6449, 5483, 7411, 4441, 9463, 5879, 9689,
    4691, 8861, 3709, 8863, 6343, 9551, 4481, 8363, 5689, 10069, 4013, 8171, 3701, 6469, 7411, 9967, 4583, 7433, 5189, 8179, 3433, 7411, 3719, 8963,
    4703, 9491, 4093, 9043, 3709, 8969, 4493, 8191, 5449, 8233, 5813, 6911, 4391, 8629, 6079, 9421, 4793, 11057, 6779, 7433, 5623, 10867, 3461, 8783,
    3719, 8641, 6043, 9733, 4759, 9203, 5333, 9241, 4621, 9733, 6389, 8219, 4493, 9661, 4111, 8419, 5113, 6911, 4931, 9319, 5869, 9241, 4513, 9803,
    4409, 6949, 4903, 8431, 3461, 8963, 6329, 9749, 5113, 9463, 4409, 6959, 4733, 8101, 4339, 8443, 4889, 9029, 4523, 7481, 4621, 8839, 5113, 6551,
    4889, 6553, 5689, 10159, 4423, 9791, 4229, 6949, 5113, 10867, 3491, 8123, 4889, 7499, 4423, 10243, 5011, 6569, 5573, 6571, 4831, 8863, 4159, 10529,
    4523, 8713, 3499, 9049, 4903, 6971, 4493, 8863, 5419, 8329, 4073, 8291, 5021, 7549, 6163, 10957]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check22529 : witnessCheck certifiedMask zeroList 22529 values22529 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window22529 (n : ℕ) (hlo : 22529 ≤ n) (hhi : n < 22785)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check22529 (by omega) hlo (by simpa [values22529] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values22785 : List ℕ := [3491, 9623, 6359, 8731, 4513, 10303, 3779, 7559, 5483, 6991, 4153, 8893, 5419, 9749, 4583, 7541, 3499, 9109, 4703, 7001, 5483, 8893, 4159, 7549,
    4523, 9413, 4259, 8179, 6163, 9631, 4261, 7043, 3779, 7559, 4093, 9343, 4549, 10499, 5573, 7591, 4831, 9103, 4889, 9431, 4931, 10193, 3319, 8539,
    5623, 6761, 4523, 6763, 5449, 8389, 3803, 8783, 4931, 7069, 6991, 9661, 4691, 6653, 6389, 10559, 6121, 7591, 3389, 6779, 4793, 7621, 3331, 9133,
    4679, 10889, 4283, 9463, 4549, 7603, 4733, 9551, 3803, 6673, 5449, 8419, 4703, 10343, 6569, 7069, 7591, 9241, 4409, 7643, 5519, 8389, 5113, 7621,
    4691, 7079, 4703, 9421, 5281, 10303, 4549, 9491, 4493, 9413, 6571, 8443, 5903, 9431, 5021, 6823, 5479, 7639, 4493, 10487, 5531, 7643, 4423, 10867,
    4703, 7673, 4229, 8419, 4903, 10357, 4931, 9203, 7481, 7681, 3571, 9733, 5479, 8861, 5441, 8431, 5839, 8629, 5113, 7691, 5171, 6733, 5479, 9661,
    4513, 9431, 5171, 7673, 6163, 8641, 4621, 7703, 6389, 10559, 3373, 7681, 4889, 9029, 4733, 9631, 3571, 9043, 4229, 9551, 4523, 7691, 4159, 9049,
    5563, 6761, 4583, 6763, 4999, 7219, 4523, 10433, 4889, 7703, 7741, 9241, 4621, 9203, 4259, 9491, 3583, 10333, 3389, 6779, 5573, 7741, 4831, 9343,
    4999, 9479, 5171, 10343, 4759, 7243, 4793, 6911, 5573, 6793, 7069, 8539, 4903, 8501, 4679, 7219, 7411, 10357, 3461, 8363, 5519, 10039, 6793, 7741,
    3631, 9539, 5483, 9241, 4621, 8713, 4259, 11069, 5021, 10357, 4261, 9109, 5563, 9551, 4283, 6823, 4759, 10039, 4481, 8963, 3881, 6949, 6043, 8731,
    3643, 7253, 6959, 8539, 5623, 9241, 4621, 6959, 5573, 11447, 3631, 9133, 5399, 9539, 4703, 10343]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check22785 : witnessCheck certifiedMask zeroList 22785 values22785 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window22785 (n : ℕ) (hlo : 22785 ≤ n) (hhi : n < 23041)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check22785 (by omega) hlo (by simpa [values22785] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem positivebatch08_sound (n : ℕ) (hlo : 20481 ≤ n) (hhi : n < 23041)
    (hn : n ∉ listed) : a n ≠ 0 := by
  by_cases h20737 : n < 20737
  · exact window20481 n (by omega) (by omega) hn
  by_cases h20993 : n < 20993
  · exact window20737 n (by omega) (by omega) hn
  by_cases h21249 : n < 21249
  · exact window20993 n (by omega) (by omega) hn
  by_cases h21505 : n < 21505
  · exact window21249 n (by omega) (by omega) hn
  by_cases h21761 : n < 21761
  · exact window21505 n (by omega) (by omega) hn
  by_cases h22017 : n < 22017
  · exact window21761 n (by omega) (by omega) hn
  by_cases h22273 : n < 22273
  · exact window22017 n (by omega) (by omega) hn
  by_cases h22529 : n < 22529
  · exact window22273 n (by omega) (by omega) hn
  by_cases h22785 : n < 22785
  · exact window22529 n (by omega) (by omega) hn
  exact window22785 n (by omega) (by omega) hn


end A278341Finite

namespace A278341Finite

open OMA.S_oeis_a278341


set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values23041 : List ℕ := [6151, 9319, 4493, 6971, 4889, 7243, 4999, 7309, 4793, 9551, 4679, 8419, 7681, 9421, 3491, 7253, 3659, 8609, 3433, 7321, 5399, 8573, 4793, 6991,
    3631, 9343, 4679, 11519, 4583, 7331, 3499, 10333, 4903, 7001, 4391, 8443, 5419, 8629, 3923, 10973, 4679, 7309, 4513, 11047, 4793, 7283, 5399, 8599,
    3643, 8641, 3659, 9929, 7331, 7321, 5563, 9403, 3919, 8609, 4703, 7841, 4999, 9199, 4523, 6911, 3923, 9049, 5869, 9319, 5501, 10193, 4409, 7309,
    7411, 9421, 3461, 7043, 5189, 8629, 4903, 11083, 3659, 9413, 7691, 7321, 4831, 9403, 4339, 10079, 4703, 8641, 5581, 8839, 5623, 7331, 5381, 9413,
    5449, 9661, 4423, 9431, 3701, 6949, 5113, 9241, 4621, 9749, 4679, 8699, 6673, 7411, 4259, 6959, 4943, 8861, 3691, 8863, 3709, 9791, 4733, 9103,
    4831, 8713, 5563, 6971, 6053, 7933, 4339, 10159, 4703, 9803, 4691, 7433, 4903, 11587, 3491, 9413, 3719, 10889, 4273, 8731, 4999, 10079, 5333, 6991,
    3691, 8893, 5449, 8699, 4733, 9133, 3499, 7933, 5113, 7001, 4703, 9733, 5479, 9631, 4283, 9491, 6449, 8713, 4903, 11587, 3701, 7433, 6569, 10159,
    6361, 7951, 3719, 9749, 5813, 7411, 3571, 10243, 5419, 10979, 4793, 7481, 3709, 9319, 4583, 7001, 5021, 9463, 4759, 9661, 4733, 11447, 4391, 8599,
    5563, 9967, 5113, 7043, 3989, 7499, 3583, 10723, 3719, 8009, 5813, 9551, 6079, 9343, 5479, 9539, 5333, 9883, 5419, 9463, 4943, 7481, 4481, 8963,
    5869, 10159, 4013, 9203, 4679, 7069, 6163, 9631, 4999, 7043, 4409, 8009, 4903, 10303, 4019, 7079, 6653, 8641, 5113, 10303, 4889, 11369, 4493, 7541,
    4759, 10303, 4903, 7481, 4013, 10433, 5689, 7549, 5011, 9791, 5501, 7069, 6343, 9661, 4423, 9929]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check23041 : witnessCheck certifiedMask zeroList 23041 values23041 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window23041 (n : ℕ) (hlo : 23041 ≤ n) (hhi : n < 23297)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check23041 (by omega) hlo (by simpa [values23041] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values23297 : List ℕ := [3779, 7559, 4621, 9733, 5171, 7079, 5333, 10607, 4903, 9403, 4409, 11069, 4703, 8861, 4339, 8863, 6673, 7541, 5171, 7243, 5689, 9631, 4513, 9923,
    5171, 7549, 7411, 9421, 4931, 7253, 5519, 8839, 5113, 7591, 3779, 7559, 7691, 8101, 3571, 9043, 5189, 8849, 4523, 9551, 5419, 7603, 6043, 7541,
    3803, 8713, 5689, 9661, 4793, 8861, 5171, 7549, 5623, 9631, 4831, 7283, 5189, 9791, 3583, 7621, 3779, 7559, 4943, 7591, 3571, 9463, 6329, 11399,
    4733, 8111, 4441, 11083, 4903, 10457, 4793, 7603, 6793, 7639, 3803, 10853, 5399, 7309, 6163, 9661, 4831, 9623, 5189, 10289, 3583, 10903, 3659, 9479,
    5903, 7321, 4999, 9103, 5839, 9689, 5381, 9343, 4951, 9109, 6173, 7331, 4073, 7603, 7219, 7789, 3803, 11087, 4481, 7219, 6163, 11587, 4391, 7643,
    4079, 8969, 4093, 7681, 4759, 9923, 5903, 7621, 4831, 9133, 5189, 9929, 4931, 7691, 4759, 10333, 6173, 8171, 4493, 7243, 6079, 8179, 4691, 10937,
    5171, 7219, 7951, 9967, 4093, 7253, 7559, 10709, 4093, 8191, 4409, 8219, 4943, 7681, 3631, 9733, 3919, 8969, 4583, 7841, 4999, 7723, 4703, 7691,
    3923, 7243, 6469, 8179, 4951, 9413, 4889, 8839, 6991, 10957, 3701, 7253, 5189, 8219, 3643, 7741, 4111, 8219, 5483, 7411, 3631, 10303, 4889, 9431,
    4793, 9803, 3709, 8233, 4903, 7691, 4523, 7723, 4999, 9049, 4793, 9791, 3881, 7309, 7321, 10867, 5021, 7283, 7043, 8219, 3643, 10243, 3659, 9749,
    5813, 7321, 4441, 9883, 5839, 9029, 4943, 9463, 5011, 8233, 4733, 7331, 5171, 7723, 6079, 7789, 4903, 10613, 8111, 7309, 6043, 9241, 3881, 9479,
    5399, 9049, 4153, 10357, 3659, 10079, 8111, 7321, 5641, 10069, 4549, 9491, 4931, 8291, 4159, 7933]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check23297 : witnessCheck certifiedMask zeroList 23297 values23297 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window23297 (n : ℕ) (hlo : 23297 ≤ n) (hhi : n < 23553)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check23297 (by omega) hlo (by simpa [values23297] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values23553 : List ℕ := [6053, 7331, 4931, 9923, 6079, 9109, 5431, 10193, 5189, 7789, 6553, 9661, 3881, 9803, 4889, 10069, 4153, 7951, 4931, 7499, 4943, 9661, 3691, 9883,
    3919, 10079, 4943, 7841, 4159, 9133, 5333, 11057, 3923, 10487, 4549, 8329, 4951, 10193, 5501, 7789, 5113, 10957, 3701, 8363, 3989, 9109, 6571, 9967,
    5431, 8969, 5483, 7411, 3691, 9883, 4159, 9551, 4943, 9923, 3709, 9319, 5563, 7541, 4583, 9923, 5689, 8329, 3923, 10457, 5441, 7549, 5113, 10357,
    3701, 7433, 5519, 8009, 5563, 10663, 3719, 7559, 5333, 7411, 6043, 9343, 5449, 9929, 5333, 10243, 3709, 10663, 4793, 7841, 4013, 9733, 5839, 8389,
    3923, 10487, 4679, 8363, 5563, 9967, 4583, 7433, 4019, 10159, 4513, 9967, 3719, 9029, 5483, 7591, 4951, 11083, 5689, 10709, 7283, 10193, 6151, 7933,
    5573, 7481, 4691, 7603, 5869, 8389, 3803, 9623, 4889, 8419, 7411, 11047, 4999, 9923, 8609, 9199, 5113, 7951, 4229, 7499, 5903, 7621, 5641, 9403,
    5479, 10739, 4703, 10303, 5689, 8443, 5113, 7481, 5483, 7933, 4999, 8419, 4903, 10343, 5711, 7639, 6553, 9421, 5011, 7643, 3989, 9661, 4831, 8101,
    4229, 7499, 6053, 7951, 5113, 10039, 5879, 10079, 5021, 8111, 4549, 8443, 5623, 7541, 5021, 7933, 7723, 6991, 5171, 10343, 5381, 7549, 6343, 11047,
    3499, 7673, 4229, 7001, 5623, 7933, 3779, 7559, 8171, 7681, 4261, 9463, 5399, 10709, 4733, 8501, 4999, 10039, 5563, 7541, 4013, 9133, 8599, 7951,
    5333, 10457, 5381, 7549, 5623, 11257, 4931, 7703, 4019, 10069, 4273, 10303, 3779, 7559, 5573, 7591, 4261, 9883, 4999, 10079, 4943, 7043, 5689, 9343,
    5113, 10457, 3989, 7603, 5419, 8179, 3803, 10433, 5531, 8539, 6673, 8431, 4093, 8573, 4259, 9319]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check23553 : witnessCheck certifiedMask zeroList 23553 values23553 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window23553 (n : ℕ) (hlo : 23553 ≤ n) (hhi : n < 23809)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check23553 (by omega) hlo (by simpa [values23553] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values23809 : List ℕ := [4273, 8191, 4019, 8009, 7541, 7591, 4951, 7069, 5419, 11909, 5171, 10343, 5431, 10723, 5563, 10457, 4283, 7079, 6469, 8539, 3803, 10433, 4229, 7639,
    6673, 10357, 3881, 7643, 6389, 8219, 6823, 8101, 4019, 8609, 4013, 7621, 5791, 10159, 4679, 9791, 5333, 8111, 5869, 8233, 7841, 10457, 4019, 10289,
    5449, 8599, 5113, 9803, 5381, 7639, 4903, 11827, 5381, 7643, 8123, 8609, 6043, 9421, 4691, 8609, 7841, 7681, 4621, 10243, 5189, 11909, 4793, 9431,
    5689, 10159, 5483, 7691, 4073, 10193, 5419, 8599, 3571, 10973, 4259, 8629, 8101, 11257, 4261, 7673, 4079, 8609, 5281, 8641, 4999, 9413, 7331, 7681,
    5689, 10723, 5449, 11939, 5171, 8171, 3919, 8539, 3583, 7691, 4733, 7723, 5479, 8101, 3923, 9431, 7541, 10159, 6733, 9631, 4093, 7703, 7253, 8111,
    5281, 8191, 4079, 8699, 5333, 7741, 5011, 10243, 4159, 10289, 4283, 8123, 4339, 10039, 4943, 8171, 5021, 7723, 5449, 8329, 4073, 10487, 8009, 8179,
    6673, 9661, 3881, 10193, 6449, 8219, 4093, 11587, 4079, 8699, 4073, 7741, 5431, 7219, 4339, 9479, 5501, 10867, 6211, 8233, 6043, 8171, 4079, 8713,
    5869, 9421, 5333, 9491, 5399, 7789, 6763, 7951, 3881, 9929, 6959, 8171, 4093, 7243, 4679, 8219, 6053, 8191, 4111, 8179, 5449, 10289, 5573, 7253,
    5419, 8629, 4093, 10607, 5519, 7933, 4759, 8191, 3631, 10613, 3989, 7789, 6763, 8641, 4391, 8783, 5519, 11059, 6793, 8731, 5419, 8219, 4733, 7951,
    4111, 9733, 5189, 9539, 5171, 7283, 3919, 10243, 3643, 7841, 4793, 8219, 7243, 8419, 3923, 9551, 4391, 8009, 5563, 10357, 4153, 8783, 5519, 9491,
    7309, 8233, 3989, 10289, 7043, 9421, 4999, 7309, 4159, 10559, 4013, 10663, 3919, 8443, 5333, 7841]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check23809 : witnessCheck certifiedMask zeroList 23809 values23809 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window23809 (n : ℕ) (hlo : 23809 ≤ n) (hhi : n < 24065)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check23809 (by omega) hlo (by simpa [values23809] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values24065 : List ℕ := [3659, 10303, 6079, 7321, 3923, 10607, 4019, 8699, 6733, 11587, 4759, 10613, 4229, 7331, 4153, 9631, 4409, 8009, 7331, 9791, 5563, 8713, 5189, 11279,
    5801, 10457, 4159, 10303, 5563, 8291, 5903, 8863, 6079, 8839, 4013, 10937, 5189, 8329, 6823, 8731, 4423, 10193, 4409, 8291, 4153, 9661, 4019, 8849,
    5573, 11587, 4441, 11827, 5689, 11069, 5573, 8501, 4159, 8863, 4153, 8861, 5573, 7933, 6079, 8389, 3691, 8861, 5171, 8329, 6343, 8101, 4159, 8363,
    4259, 8849, 5113, 10663, 4261, 10433, 4793, 7951, 4441, 8329, 6299, 10499, 3701, 8861, 4441, 8863, 5813, 7331, 4391, 7933, 7309, 7411, 5381, 11057,
    5531, 8389, 5623, 11677, 3709, 8363, 5189, 11069, 6343, 8431, 3989, 9539, 6173, 7951, 5419, 9883, 6329, 9689, 4073, 7433, 5839, 8443, 7841, 8111,
    3719, 10499, 5689, 9631, 6151, 10853, 4079, 8389, 6043, 11677, 4481, 8123, 4229, 9749, 5431, 10723, 3989, 8009, 7481, 8171, 3691, 8389, 6329, 10499,
    5813, 10487, 5281, 8179, 5623, 12107, 5813, 8443, 6469, 8599, 4013, 10457, 4481, 8419, 7681, 8191, 3701, 8963, 4889, 7481, 5431, 10663, 4019, 8009,
    5333, 7411, 5419, 8419, 6359, 8969, 5381, 8501, 3709, 11059, 6653, 8171, 4493, 7499, 7639, 8431, 4013, 10193, 4481, 8179, 6823, 11617, 4111, 7433,
    4259, 8969, 4093, 8443, 3719, 9029, 5813, 8191, 5449, 8233, 4889, 10559, 5501, 10357, 5281, 11719, 6343, 8501, 4229, 9043, 7243, 8539, 4523, 9791,
    5189, 9049, 5113, 11587, 4273, 10889, 7433, 7541, 4513, 9733, 4259, 8219, 5903, 8101, 4111, 7549, 4339, 9029, 5333, 10243, 5419, 9043, 5483, 7481,
    3779, 7559, 6469, 9049, 4523, 10973, 4931, 8539, 7411, 11047, 4513, 8123, 6299, 8501, 4273, 9133]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check24065 : witnessCheck certifiedMask zeroList 24065 values24065 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window24065 (n : ℕ) (hlo : 24065 ≤ n) (hhi : n < 24321)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check24065 (by omega) hlo (by simpa [values24065] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values24321 : List ℕ := [4259, 7499, 5813, 8101, 4261, 11059, 5869, 11279, 5381, 10607, 4549, 8713, 5483, 8111, 4259, 8963, 5419, 7591, 4073, 10973, 5801, 8539, 7741, 10867,
    5441, 8123, 5879, 8609, 4273, 7603, 4079, 10853, 3803, 10957, 5479, 8539, 4549, 10709, 4493, 9803, 4549, 8329, 4273, 7541, 5399, 9103, 4549, 7621,
    4073, 10457, 6389, 7549, 7411, 11677, 4943, 8573, 6329, 9109, 4093, 8641, 3779, 7559, 4283, 8191, 5641, 7639, 4549, 10739, 5333, 7643, 4159, 9103,
    5563, 8171, 5381, 8363, 5449, 9109, 4513, 10343, 4391, 8179, 6673, 11887, 5419, 11069, 8009, 11399, 4093, 10723, 4889, 8219, 5573, 7591, 4111, 8599,
    4339, 9929, 4523, 7673, 5479, 8389, 6733, 9791, 4583, 7603, 5689, 7681, 3803, 12107, 5399, 8629, 6163, 10867, 4583, 8363, 4409, 7691, 4903, 9883,
    6329, 8219, 4943, 7621, 4111, 8629, 4999, 10739, 5381, 7703, 4339, 8419, 6173, 11057, 4583, 8233, 5479, 8641, 4951, 9803, 6779, 7639, 4903, 8431,
    4423, 7643, 8363, 8849, 6343, 7723, 4549, 8699, 7253, 9241, 4621, 8443, 5689, 10979, 5501, 8861, 4339, 8863, 5573, 8291, 5381, 8713, 4999, 7741,
    6553, 10433, 4229, 8419, 5563, 11587, 4339, 7673, 5879, 10709, 4153, 9241, 4441, 8699, 5903, 7681, 4621, 9133, 5399, 11549, 3881, 9241, 4159, 8893,
    5573, 7691, 5441, 8443, 7219, 10069, 4931, 10607, 4391, 8329, 5563, 9967, 5381, 7703, 7433, 10039, 4153, 8713, 4229, 11069, 5483, 8501, 4951, 7789,
    5519, 10889, 4583, 9883, 4159, 11959, 4943, 10487, 4679, 7723, 5419, 8731, 5431, 11087, 4259, 8329, 6553, 10867, 4261, 8363, 4409, 10069, 4951, 10867,
    5399, 9929, 6653, 7741, 6121, 10663, 5879, 10079, 4691, 10937, 5431, 8539, 6043, 8501, 5441, 9203]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check24321 : witnessCheck certifiedMask zeroList 24321 values24321 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window24321 (n : ℕ) (hlo : 24321 ≤ n) (hhi : n < 24577)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check24321 (by omega) hlo (by simpa [values24321] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values24577 : List ℕ := [7549, 8839, 4273, 9923, 4481, 8389, 5623, 11617, 3881, 8363, 5399, 7841, 5563, 9403, 4259, 11279, 3923, 11257, 4261, 10039, 6329, 10889, 4283, 8783,
    5419, 8863, 5563, 5801, 4493, 8573, 5449, 9319, 5573, 11243, 5801, 7789, 5623, 9241, 4621, 5813, 4679, 9431, 4273, 12037, 4409, 8849, 5573, 8431,
    5431, 10069, 4679, 10979, 5531, 10867, 4999, 8599, 6053, 8861, 4409, 8443, 5839, 8731, 4283, 11243, 4691, 5839, 5623, 10957, 4513, 8573, 4679, 9029,
    4423, 9463, 4229, 8849, 4733, 8431, 4441, 8839, 5839, 11399, 5483, 10937, 3919, 8629, 4423, 7841, 4523, 8443, 5479, 9049, 3923, 10613, 4691, 5869,
    6793, 8641, 4703, 9413, 6359, 8861, 5011, 7933, 4229, 5879, 8291, 9421, 4441, 11587, 5449, 10979, 4391, 8783, 5689, 9319, 5563, 8501, 4703, 8893,
    5869, 7951, 4441, 9431, 4481, 8629, 6823, 7411, 4759, 5903, 7643, 8969, 5623, 8893, 3709, 9479, 5573, 8641, 4261, 9343, 4549, 11069, 6173, 9431,
    5479, 9103, 5333, 8501, 3989, 7433, 5839, 9109, 4733, 10973, 3719, 8539, 6823, 11047, 4481, 8963, 5879, 9479, 4273, 11047, 4259, 8969, 6053, 11057,
    4261, 8713, 5479, 9479, 5531, 9491, 4339, 9133, 4423, 9491, 4691, 7933, 7603, 12379, 4283, 9491, 5519, 8539, 7951, 8731, 4481, 8573, 5879, 8861,
    4273, 8863, 5531, 8699, 4013, 7481, 5431, 9403, 4759, 10289, 4481, 8963, 4759, 9043, 5113, 9551, 4019, 8713, 4759, 9049, 4283, 11423, 5171, 7499,
    6343, 9421, 5441, 8573, 9479, 9539, 4513, 8893, 3989, 8609, 4493, 8731, 6151, 10357, 4759, 9539, 5813, 9551, 5449, 11839, 5563, 9551, 4391, 8783,
    7639, 9199, 4523, 9551, 6551, 8599, 8641, 11257, 5531, 10193, 5189, 9539, 4513, 9883, 5171, 8009]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check24577 : witnessCheck certifiedMask zeroList 24577 values24577 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window24577 (n : ℕ) (hlo : 24577 ≤ n) (hhi : n < 24833)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check24577 (by omega) hlo (by simpa [values24577] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values24833 : List ℕ := [4943, 7541, 5563, 9463, 4549, 9479, 4733, 9551, 5689, 7549, 4513, 11087, 4793, 6043, 6469, 8101, 4013, 9491, 3779, 7559, 6163, 11587, 4391, 6053,
    5879, 8111, 5113, 9043, 4019, 11399, 4523, 8641, 6673, 9049, 5189, 11369, 4481, 8123, 4339, 8839, 6173, 10487, 4793, 8969, 4759, 12289, 4423, 11483,
    6911, 6079, 5113, 7591, 5581, 9623, 6299, 11839, 5563, 9631, 4409, 8699, 4073, 8861, 4831, 7603, 6079, 9539, 3803, 9631, 4339, 11719, 5573, 10457,
    4079, 8713, 6469, 8839, 5573, 9551, 8009, 8839, 6733, 7621, 4423, 10529, 7643, 8171, 4423, 9103, 4831, 8699, 6653, 6121, 4831, 8179, 6779, 11279,
    6173, 8861, 4831, 7639, 4093, 8111, 5189, 7643, 5839, 8191, 4583, 12413, 5519, 9203, 7243, 11257, 4793, 8123, 6329, 9689, 5281, 9043, 4441, 9689,
    4523, 6151, 4441, 9049, 6359, 9689, 4793, 10303, 6361, 8893, 5813, 9491, 4889, 6163, 6079, 11959, 4073, 11057, 6299, 9199, 6763, 7681, 4391, 6173,
    4679, 9689, 5791, 8233, 4079, 9623, 4583, 7691, 6361, 10039, 6959, 10499, 5021, 9631, 4759, 9733, 4903, 8171, 4481, 7703, 5869, 9319, 5171, 10343,
    4691, 8179, 5623, 9631, 4391, 8783, 6359, 9749, 4093, 9103, 4409, 9539, 6053, 6211, 4621, 7723, 5879, 9749, 4493, 9203, 4831, 9343, 5483, 9551,
    4703, 10079, 5689, 12289, 5563, 10973, 4481, 8839, 6793, 7741, 4481, 8963, 4679, 8291, 4423, 9133, 4409, 8219, 6173, 9241, 4111, 11257, 4889, 9689,
    4931, 9431, 5281, 10663, 4153, 8861, 3881, 8233, 7789, 9241, 4493, 9791, 4691, 8839, 8101, 11587, 4159, 9803, 4889, 11279, 4423, 9883, 5641, 8849,
    4583, 11677, 4441, 8329, 6569, 11369, 4523, 9791, 5791, 7789, 6733, 8861, 4703, 8863, 5689, 8839]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check24833 : witnessCheck certifiedMask zeroList 24833 values24833 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window24833 (n : ℕ) (hlo : 24833 ≤ n) (hhi : n < 25089)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check24833 (by omega) hlo (by simpa [values24833] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values25089 : List ℕ := [4951, 10433, 5399, 9319, 6823, 11617, 4423, 9623, 4679, 8849, 4513, 9421, 5689, 6299, 5813, 9631, 4441, 9199, 6569, 9749, 5711, 8363, 6151, 8863,
    5333, 8291, 4523, 8893, 6079, 9049, 4523, 10487, 4691, 9049, 8641, 12487, 4931, 10739, 8009, 10739, 4153, 9043, 3919, 6329, 4523, 7841, 4831, 8389,
    4759, 11519, 3923, 10193, 4159, 8893, 5903, 10487, 4703, 6343, 7219, 9241, 4621, 9791, 4889, 8329, 7681, 9967, 4481, 8963, 6389, 9479, 5623, 9343,
    4679, 6359, 9791, 6361, 4903, 8419, 4549, 11519, 5801, 9431, 4549, 9103, 5113, 8291, 4679, 9103, 5839, 8431, 4493, 11423, 6299, 9109, 5563, 11617,
    4481, 8363, 5399, 9929, 4153, 8443, 4951, 6389, 5813, 9421, 5281, 9109, 4759, 9929, 4583, 9967, 4159, 9133, 5573, 9431, 4229, 9133, 6079, 8101,
    4493, 11447, 4481, 8329, 6343, 12517, 5791, 9413, 7079, 8111, 4513, 9133, 4931, 9029, 4703, 6421, 5419, 7933, 5419, 10739, 5021, 8123, 4999, 9199,
    6163, 9431, 4493, 9043, 5869, 9421, 4523, 10607, 6329, 8419, 6163, 7951, 4943, 8363, 5399, 8501, 4513, 9343, 4889, 6449, 4073, 8431, 5011, 9883,
    4759, 11549, 4943, 11783, 4951, 12289, 6173, 9491, 4079, 8443, 4999, 9199, 4261, 10613, 3989, 6469, 7741, 9241, 4513, 9203, 6449, 8171, 4903, 9463,
    4229, 9479, 4733, 11887, 5011, 8179, 4999, 9929, 4691, 9203, 4549, 9043, 4093, 9491, 4523, 9103, 5839, 8191, 5333, 10853, 5021, 8009, 5623, 10357,
    5021, 11549, 6359, 9491, 5431, 9241, 4621, 9539, 4283, 8431, 4621, 10867, 6469, 11069, 4013, 8573, 4549, 12583, 5333, 8501, 4793, 8219, 5419, 9241,
    4111, 12413, 4019, 9109, 7951, 12637, 4759, 10889, 6299, 9431, 5641, 8233, 4229, 9539, 6653, 10957]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check25089 : witnessCheck certifiedMask zeroList 25089 values25089 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window25089 (n : ℕ) (hlo : 25089 ≤ n) (hhi : n < 25345)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check25089 (by omega) hlo (by simpa [values25089] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values25345 : List ℕ := [4261, 8599, 4549, 10079, 5813, 10903, 5431, 9103, 5483, 6551, 5399, 6553, 4999, 9109, 4583, 10973, 6389, 8539, 8431, 11677, 5801, 10709, 6389, 9551,
    4273, 9463, 4999, 6569, 4733, 6571, 4951, 8629, 5879, 10889, 8123, 10193, 5011, 9133, 5813, 8501, 6449, 9479, 5449, 8641, 4283, 11633, 4679, 9199,
    7951, 8101, 5011, 8573, 4889, 8291, 6043, 9661, 4259, 9929, 4793, 8111, 4261, 9319, 5479, 11909, 6761, 9791, 5581, 9343, 4153, 5021, 4583, 8123,
    6079, 10159, 5381, 10973, 7559, 8539, 6043, 10867, 4159, 9203, 4679, 9689, 4273, 9343, 4679, 8609, 7283, 9241, 4621, 8329, 6959, 10079, 4073, 9623,
    3319, 10069, 6053, 11057, 4679, 8699, 5479, 9199, 4283, 12113, 4079, 8629, 6043, 9421, 4691, 6653, 4889, 9551, 5113, 8713, 5869, 9689, 7253, 8171,
    3331, 11677, 5839, 10979, 4691, 8363, 4999, 8179, 6053, 11087, 4703, 6673, 8389, 8731, 4093, 11423, 4931, 8599, 6043, 8191, 4903, 9413, 5519, 9749,
    5113, 9241, 4621, 8609, 4703, 9421, 5011, 8389, 6779, 12239, 4733, 9413, 4339, 9883, 6053, 9431, 4943, 5113, 7069, 9421, 5281, 10853, 5531, 8219,
    5563, 10957, 4111, 11069, 4889, 9431, 5431, 10333, 4951, 8699, 5483, 8641, 6079, 8233, 5519, 11279, 4391, 8783, 5449, 9463, 5573, 11087, 4733, 6733,
    7069, 8431, 4733, 11483, 4931, 9319, 7243, 10357, 4903, 10889, 5879, 9479, 3373, 8443, 4679, 9479, 4733, 8731, 5449, 12289, 6299, 10289, 5501, 9491,
    4339, 9883, 5903, 5171, 4229, 6763, 7639, 9319, 4831, 10937, 6299, 9539, 5563, 11887, 4691, 9803, 6299, 9491, 4903, 11677, 3389, 5189, 6053, 8291,
    5113, 8839, 4759, 11939, 6551, 10357, 4759, 9343, 4423, 9791, 4889, 6793, 7309, 12589, 4153, 12263]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check25345 : witnessCheck certifiedMask zeroList 25345 values25345 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window25345 (n : ℕ) (hlo : 25345 ≤ n) (hhi : n < 25601)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check25345 (by omega) hlo (by simpa [values25345] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem positivebatch09_sound (n : ℕ) (hlo : 23041 ≤ n) (hhi : n < 25601)
    (hn : n ∉ listed) : a n ≠ 0 := by
  by_cases h23297 : n < 23297
  · exact window23041 n (by omega) (by omega) hn
  by_cases h23553 : n < 23553
  · exact window23297 n (by omega) (by omega) hn
  by_cases h23809 : n < 23809
  · exact window23553 n (by omega) (by omega) hn
  by_cases h24065 : n < 24065
  · exact window23809 n (by omega) (by omega) hn
  by_cases h24321 : n < 24321
  · exact window24065 n (by omega) (by omega) hn
  by_cases h24577 : n < 24577
  · exact window24321 n (by omega) (by omega) hn
  by_cases h24833 : n < 24833
  · exact window24577 n (by omega) (by omega) hn
  by_cases h25089 : n < 25089
  · exact window24833 n (by omega) (by omega) hn
  by_cases h25345 : n < 25345
  · exact window25089 n (by omega) (by omega) hn
  exact window25345 n (by omega) (by omega) hn


end A278341Finite

namespace A278341Finite

open OMA.S_oeis_a278341


set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values25601 : List ℕ := [4931, 9923, 6343, 11047, 4391, 8783, 4679, 8501, 4903, 8863, 4159, 9539, 5333, 8731, 5479, 10243, 4999, 11369, 4793, 9551, 6079, 8329, 4903, 9431,
    4259, 6823, 5689, 11839, 4261, 10973, 4691, 10159, 5623, 7951, 4931, 9413, 5189, 9551, 5791, 8893, 4409, 11633, 7643, 9421, 6343, 8539, 5189, 10289,
    6911, 11593, 5581, 9403, 4273, 9431, 4703, 8363, 6079, 10039, 4733, 12263, 3989, 8839, 6163, 9631, 4391, 8783, 5189, 9929, 3433, 9421, 5519, 8849,
    4283, 5281, 4951, 10303, 4999, 11969, 4931, 8573, 6211, 8389, 5563, 8861, 4889, 8863, 5839, 10069, 4733, 10457, 6359, 8009, 5623, 9661, 4831, 9623,
    6299, 9791, 5113, 9631, 4409, 9479, 4943, 9631, 4441, 8599, 6329, 8501, 4013, 8963, 4759, 8419, 4903, 6911, 4733, 8609, 7219, 9631, 4951, 10457,
    4019, 8839, 6163, 8431, 3461, 5333, 6359, 9479, 4261, 9661, 4831, 8849, 4493, 9661, 4831, 8443, 4999, 12239, 6053, 9491, 4759, 11839, 6173, 8861,
    5399, 8539, 5869, 8641, 4831, 10487, 4229, 6949, 4273, 12487, 6053, 10487, 6329, 9689, 5563, 12037, 5011, 6959, 7043, 11587, 4441, 9733, 4759, 10499,
    4931, 9967, 4999, 11383, 4283, 5381, 6569, 8893, 6079, 10039, 4793, 8573, 5021, 9749, 5563, 8101, 3491, 8963, 6389, 9539, 6163, 9043, 6079, 5399,
    4523, 6991, 5011, 9049, 6779, 10529, 6053, 9551, 3499, 9733, 5573, 7001, 6449, 8123, 6079, 10069, 4493, 11423, 4259, 5419, 7603, 10867, 4261, 8609,
    6359, 9749, 5581, 8713, 5281, 9749, 6173, 5431, 5011, 12037, 5689, 10559, 4073, 9923, 5281, 8539, 6653, 5441, 4793, 8629, 6949, 8731, 4273, 10607,
    4079, 5449, 6043, 7621, 4481, 7043, 4889, 8641, 4513, 9103, 4889, 8969, 5333, 8171, 4831, 9109]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check25601 : witnessCheck certifiedMask zeroList 25601 values25601 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window25601 (n : ℕ) (hlo : 25601 ≤ n) (hhi : n < 25857)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check25601 (by omega) hlo (by simpa [values25601] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values25857 : List ℕ := [6299, 10499, 4283, 9791, 6121, 7639, 5903, 9791, 4889, 7643, 5689, 8731, 4093, 10607, 5711, 5479, 6673, 8191, 4903, 5483, 6389, 9791, 4903, 9133,
    6079, 7079, 8111, 9661, 4339, 10069, 6959, 10529, 4391, 8783, 6121, 8599, 4903, 5501, 4931, 7673, 6469, 10159, 5333, 11243, 6359, 8219, 5623, 7681,
    4111, 8699, 6449, 10289, 4513, 9661, 4831, 5519, 4583, 7691, 5641, 8233, 6329, 10559, 4391, 8713, 4549, 8629, 7433, 5531, 4409, 7703, 5839, 9661,
    4523, 10457, 4931, 9049, 7243, 8641, 4931, 11279, 6779, 8731, 5641, 11383, 6389, 9749, 6653, 11887, 3571, 7723, 6079, 11939, 4931, 9203, 6121, 9883,
    4423, 11087, 4409, 5563, 7219, 12979, 4943, 10487, 5171, 9929, 8731, 7741, 5113, 5573, 8363, 8861, 3583, 8863, 4339, 9749, 4943, 5581, 4951, 8839,
    6359, 10709, 5711, 10607, 4549, 9733, 4423, 9791, 3881, 8849, 5869, 9241, 4153, 8783, 5801, 8699, 5563, 11047, 5381, 9803, 5189, 8861, 4903, 8863,
    4159, 9929, 6653, 11057, 6121, 8713, 5879, 10739, 5531, 9923, 5689, 7789, 5573, 9791, 5813, 5623, 7309, 13009, 4441, 11633, 5171, 7219, 6343, 8731,
    4409, 9203, 4889, 10289, 4903, 8893, 4999, 10559, 6173, 5641, 5281, 9967, 6389, 11549, 5333, 9791, 6211, 10303, 5113, 7691, 4889, 7243, 7069, 9319,
    4583, 12653, 5381, 9803, 4423, 9967, 4903, 7253, 5189, 9791, 6151, 10243, 3919, 10289, 4703, 7841, 3631, 9319, 4999, 8861, 3923, 8863, 4999, 8389,
    4903, 10937, 4391, 7723, 7069, 9421, 4943, 10607, 5171, 5689, 6163, 12517, 4931, 7283, 4679, 9431, 3643, 9343, 5011, 10289, 4493, 7741, 4951, 10357,
    5419, 10739, 4481, 8893, 5419, 8419, 5483, 5711, 4679, 8969, 5419, 10039, 4943, 10973, 4409, 7309]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check25857 : witnessCheck certifiedMask zeroList 25857 values25857 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window25857 (n : ℕ) (hlo : 25857 ≤ n) (hhi : n < 26113)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check25857 (by omega) hlo (by simpa [values25857] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values26113 : List ℕ := [5623, 8431, 3881, 9923, 5189, 10499, 6361, 9463, 3659, 9929, 4493, 7321, 4621, 8443, 5419, 9479, 4691, 10357, 5431, 8839, 4513, 7331, 4703, 9029,
    6949, 10069, 4423, 9491, 4229, 7789, 6043, 10957, 5171, 9923, 5879, 9491, 5641, 9043, 4951, 9929, 4523, 8861, 6121, 7933, 5399, 10889, 5171, 9413,
    5449, 10903, 4513, 12107, 6299, 9029, 4759, 9421, 4481, 8963, 5399, 9923, 6823, 7951, 4441, 8969, 7559, 9431, 6211, 9043, 4679, 10709, 4523, 5791,
    3691, 8893, 5449, 9539, 5501, 9923, 3919, 9463, 4493, 5801, 4733, 9539, 5419, 13099, 3923, 9551, 3989, 9319, 0, 11257, 3701, 5813, 5879, 9479,
    6421, 9103, 5419, 10739, 4733, 7411, 5011, 9109, 5479, 11969, 6761, 9491, 3709, 8539, 6653, 11087, 5483, 9343, 5479, 10159, 4273, 10457, 6299, 5839,
    4513, 9967, 4549, 7433, 6569, 9491, 5791, 9103, 3719, 10973, 4793, 9421, 5011, 9109, 4759, 10889, 4013, 9043, 6121, 11959, 4523, 9431, 4481, 8573,
    5449, 9049, 5113, 10457, 4019, 5869, 5563, 10357, 4691, 10193, 8609, 9539, 6553, 9133, 5011, 5879, 4583, 10457, 6469, 10243, 6329, 9929, 4493, 9551,
    8101, 8599, 5573, 7481, 5189, 7933, 7789, 9631, 4703, 10487, 5021, 8609, 7603, 8431, 5113, 5903, 5519, 9551, 5113, 11617, 5281, 7499, 4583, 7951,
    4549, 8443, 4549, 12809, 5021, 9103, 4831, 8629, 5113, 9431, 4793, 9109, 5479, 9109, 4513, 11057, 4229, 9029, 7933, 8101, 5483, 10853, 5519, 10079,
    7621, 10243, 3989, 10529, 4793, 8111, 5281, 9043, 6359, 9689, 4523, 9133, 4759, 9049, 6823, 7541, 5333, 8123, 4999, 9241, 4621, 11087, 5531, 7549,
    7933, 6361, 5441, 11087, 8363, 10289, 5563, 9631, 3779, 7559, 5903, 8501, 5281, 10333, 6329, 10559]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check26113 : witnessCheck certifiedMask zeroList 26113 values26113 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window26113 (n : ℕ) (hlo : 26113 ≤ n) (hhi : n < 26369)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check26113 (by omega) hlo (by simpa [values26113] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values26369 : List ℕ := [4073, 9623, 5011, 10303, 4583, 9491, 4583, 10289, 7069, 9241, 4013, 10607, 4079, 6389, 5623, 11827, 4261, 10193, 6299, 10039, 5563, 9661, 4019, 11969,
    7253, 7591, 5563, 8713, 5519, 9749, 6053, 12107, 4759, 8179, 6173, 10937, 5333, 7603, 6079, 9199, 3803, 9203, 5171, 9203, 8431, 6421, 5171, 10193,
    5399, 9689, 5113, 10333, 5531, 9539, 8501, 7621, 5479, 9133, 4889, 10079, 4283, 10343, 5479, 11059, 5483, 9551, 4889, 6043, 6469, 9049, 5333, 9791,
    5381, 6449, 6343, 10357, 4111, 6053, 5189, 9241, 4621, 9241, 4621, 9803, 7283, 8101, 4903, 8233, 5419, 11969, 4583, 9803, 6421, 6469, 4903, 8111,
    4391, 8783, 7549, 8419, 4793, 12413, 6389, 6079, 6043, 12907, 5113, 7673, 5399, 9749, 5623, 8431, 5431, 10289, 5333, 7681, 4831, 10867, 4549, 12239,
    4691, 10457, 6121, 8443, 5113, 7691, 4679, 9203, 7549, 9109, 4073, 11633, 4409, 10433, 6163, 8641, 5519, 7703, 4229, 10159, 5623, 9403, 4079, 9689,
    4703, 6121, 5623, 11257, 5419, 10709, 4691, 9413, 5581, 8839, 6173, 8171, 4889, 7723, 7309, 9319, 4153, 10457, 6449, 8179, 6043, 9241, 4621, 10343,
    5399, 9431, 4093, 9403, 4159, 10193, 4703, 6151, 4831, 6553, 6079, 10739, 5801, 8501, 4951, 8329, 4903, 11087, 4583, 6163, 6469, 9421, 4951, 10487,
    5441, 6569, 6823, 6571, 3881, 6173, 4259, 9431, 6553, 9463, 4261, 8219, 4733, 10487, 4111, 8713, 5419, 9929, 5381, 9923, 6079, 10333, 6553, 11447,
    5483, 8233, 6469, 8539, 4691, 12413, 4691, 7789, 5563, 8731, 4273, 11939, 8219, 9491, 5563, 9463, 4889, 10529, 4733, 6211, 5623, 10357, 5399, 12959,
    4931, 9403, 5419, 8389, 4703, 9791, 4283, 9479, 7549, 9319, 5573, 9413, 5441, 8573, 10867, 9967]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check26369 : witnessCheck certifiedMask zeroList 26369 values26369 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window26369 (n : ℕ) (hlo : 26369 ≤ n) (hhi : n < 26625)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check26369 (by omega) hlo (by simpa [values26369] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values26625 : List ℕ := [4759, 9803, 5189, 9421, 4903, 9241, 3319, 9749, 4943, 11447, 5281, 9343, 5449, 9431, 6173, 9431, 3919, 8419, 6043, 7841, 4391, 6653, 4999, 8599,
    3923, 10457, 4679, 8969, 7603, 8431, 3331, 10433, 4679, 8609, 4153, 12967, 4889, 10853, 6053, 12107, 5431, 6673, 5689, 11399, 4493, 9463, 4159, 9463,
    4733, 9791, 4691, 9539, 7219, 8629, 5011, 10457, 4229, 8329, 6673, 10867, 4931, 9479, 6449, 9479, 4903, 8641, 5021, 6299, 4793, 10607, 6343, 9403,
    5479, 9491, 4703, 9491, 5449, 8839, 6653, 12527, 4703, 9413, 5449, 9319, 4423, 10487, 5711, 8849, 5623, 9421, 5449, 8363, 5519, 10069, 5623, 9421,
    6551, 6329, 4793, 8501, 4759, 6733, 4339, 10079, 4523, 9431, 5479, 9049, 6173, 13337, 5333, 6343, 5689, 9631, 3373, 10937, 4259, 8389, 6043, 13267,
    4261, 9539, 4679, 8699, 5641, 10663, 5011, 6359, 5333, 6361, 5281, 6763, 6569, 9551, 4733, 9551, 5479, 8539, 5813, 12107, 4733, 9883, 5479, 9631,
    4273, 11633, 3389, 6779, 6163, 10867, 5479, 10973, 5519, 9479, 6361, 8731, 3989, 6389, 5483, 8431, 4951, 6793, 6389, 10979, 4283, 9491, 6079, 9109,
    4793, 13397, 4703, 8443, 7639, 9661, 4831, 10607, 5531, 9413, 6733, 11617, 5449, 9923, 8573, 10079, 6211, 9421, 4229, 8009, 5813, 6421, 5791, 6823,
    4759, 11549, 5501, 9431, 4999, 8599, 6673, 11087, 4481, 8963, 7639, 12379, 4013, 9623, 4391, 8609, 6733, 11887, 5381, 10487, 7499, 9539, 6763, 9631,
    4019, 6449, 9551, 9551, 5011, 11587, 5519, 10499, 4493, 9551, 5689, 8629, 6793, 8501, 4733, 9749, 6949, 9109, 3433, 11057, 5801, 6469, 5563, 8641,
    5021, 11057, 4409, 9479, 4831, 9661, 4259, 11069, 5483, 10607, 4261, 11059, 6949, 10529, 4793, 9491]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check26625 : witnessCheck certifiedMask zeroList 26625 values26625 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window26625 (n : ℕ) (hlo : 26625 ≤ n) (hhi : n < 26881)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check26625 (by omega) hlo (by simpa [values26625] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values26881 : List ℕ := [4999, 9133, 5113, 9791, 4793, 9203, 8179, 8839, 4513, 11087, 5801, 8539, 6763, 12697, 4423, 9689, 6959, 8849, 4273, 10243, 4339, 10079, 6173, 6911,
    5011, 9043, 4759, 10559, 4523, 8861, 5281, 8863, 4903, 8111, 3461, 9623, 8179, 9661, 4283, 11447, 6911, 8699, 6763, 9241, 4621, 8123, 6569, 9539,
    5563, 9631, 4441, 10709, 5333, 12487, 5431, 8713, 5839, 10289, 6653, 9551, 5791, 6949, 4903, 6551, 5519, 6553, 5839, 9199, 4073, 11483, 5441, 6959,
    6043, 8731, 4831, 9749, 7499, 9749, 6151, 9661, 4079, 6569, 5573, 6571, 5581, 9103, 5449, 12959, 4931, 10937, 5449, 9109, 5113, 8171, 3491, 9883,
    7789, 11719, 4943, 11243, 7001, 8179, 5623, 6991, 4889, 11519, 4889, 9689, 4093, 9241, 3499, 10343, 4943, 7001, 4951, 9133, 5689, 9791, 4931, 9791,
    5869, 9319, 6173, 12107, 4391, 8783, 5869, 11719, 4951, 9803, 4481, 8963, 4903, 10357, 4903, 9923, 5879, 8969, 5623, 9631, 5399, 8219, 4943, 10937,
    4111, 9343, 5189, 10889, 4583, 9923, 3319, 9733, 5563, 10937, 4493, 7043, 5449, 12589, 4951, 12653, 4409, 9749, 6823, 10957, 5479, 6653, 5399, 9749,
    5113, 9661, 4831, 8699, 5483, 10957, 3331, 12373, 5689, 10709, 7043, 9803, 5419, 7069, 4903, 8291, 4691, 6673, 7549, 9319, 4423, 10973, 4889, 7079,
    6343, 9967, 4513, 10193, 4889, 9029, 4153, 10333, 6329, 10433, 7283, 8731, 5431, 8863, 5419, 10739, 4703, 9791, 4159, 9043, 4943, 8291, 4523, 9413,
    5479, 9049, 4903, 11633, 5711, 8329, 6673, 9241, 4441, 10457, 4679, 11369, 4153, 12553, 4951, 10289, 7643, 9431, 5011, 8893, 5689, 10979, 4931, 10853,
    4159, 9733, 6823, 13367, 5189, 6733, 7789, 11059, 5011, 9923, 4691, 8329, 6343, 10867, 3571, 8363]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check26881 : witnessCheck certifiedMask zeroList 26881 values26881 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window26881 (n : ℕ) (hlo : 26881 ≤ n) (hhi : n < 27137)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check26881 (by omega) hlo (by simpa [values26881] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values27137 : List ℕ := [7079, 9749, 3373, 9883, 5501, 11069, 4943, 10487, 5839, 9463, 4549, 10499, 4733, 10957, 5479, 9103, 5623, 6761, 4703, 6763, 6949, 9109, 3583, 10937,
    4931, 8389, 6553, 11257, 5171, 8363, 4889, 11549, 6151, 9421, 3389, 6779, 7643, 9491, 6343, 9883, 5519, 10529, 4943, 9431, 5479, 9133, 7243, 11087,
    4481, 6793, 5419, 12739, 5483, 12323, 6449, 8389, 6163, 12637, 4903, 10973, 8783, 11059, 4423, 11383, 4759, 8849, 7253, 8431, 4999, 9343, 4999, 10559,
    4493, 12263, 5281, 7219, 5563, 8861, 4583, 6823, 7639, 11959, 5281, 11447, 4679, 8419, 5563, 9967, 5171, 10343, 6389, 9479, 5011, 10867, 4229, 11423,
    5483, 8431, 4441, 7243, 7069, 10889, 5711, 9491, 6991, 12853, 5573, 12107, 4691, 7253, 5449, 9199, 4513, 11057, 4931, 9029, 8731, 12697, 3631, 10433,
    7079, 10529, 3433, 9967, 4229, 10613, 7283, 10607, 5563, 9043, 4759, 11909, 4523, 10613, 7309, 9049, 5903, 8501, 4943, 7283, 8389, 10069, 3643, 10457,
    5801, 11059, 6553, 9421, 5531, 10079, 5519, 9539, 6211, 9241, 4259, 11069, 6053, 9431, 4261, 10039, 4999, 11939, 5021, 9551, 5581, 7309, 6553, 6911,
    5519, 9623, 5479, 11059, 5281, 10487, 3659, 8539, 7603, 7321, 3461, 8963, 10487, 9929, 4273, 10663, 4259, 8969, 5333, 7331, 4261, 9103, 6469, 10979,
    4733, 10193, 6421, 9109, 5113, 3701, 4793, 10079, 7549, 10039, 4283, 10457, 5021, 3709, 5623, 9661, 4831, 8573, 6449, 11279, 4273, 10243, 5501, 3719,
    7043, 9491, 5581, 9133, 5839, 10709, 7253, 10613, 6469, 10069, 5113, 6971, 5501, 10159, 8329, 9319, 4283, 10487, 7499, 8599, 8443, 13687, 3491, 8573,
    5879, 10079, 4513, 9631, 4759, 8609, 7433, 6991, 5281, 13693, 4999, 10739, 4583, 11483, 3499, 9343]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check27137 : witnessCheck certifiedMask zeroList 27137 values27137 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window27137 (n : ℕ) (hlo : 27137 ≤ n) (hhi : n < 27393)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check27137 (by omega) hlo (by simpa [values27137] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values27393 : List ℕ := [5563, 7001, 3701, 9043, 6949, 11719, 4523, 10193, 5519, 8599, 6673, 7411, 5801, 11057, 4679, 11059, 6823, 9661, 3709, 3779, 5333, 8641, 5839, 9733,
    5839, 11069, 5381, 11057, 5641, 9199, 7043, 12527, 5531, 7433, 6079, 10039, 5581, 10607, 3719, 8629, 5113, 11617, 5113, 3803, 5879, 9689, 5623, 10303,
    6911, 10559, 5813, 8641, 5281, 11083, 5399, 12959, 4793, 10193, 4339, 9403, 7043, 13397, 4703, 9103, 9883, 10069, 6043, 12323, 4889, 7069, 6163, 9241,
    4621, 11243, 8699, 10079, 5623, 9421, 5189, 7079, 7253, 7481, 5563, 12289, 5869, 13649, 5171, 9431, 4339, 9733, 5113, 8681, 5189, 8713, 5419, 13099,
    4903, 10607, 5381, 7499, 6553, 9631, 5419, 10289, 5879, 9749, 6421, 10243, 6121, 8699, 6653, 8731, 5641, 11257, 8219, 11369, 5381, 10303, 5431, 9463,
    5623, 3881, 4733, 8713, 5689, 11839, 4583, 11423, 7841, 11383, 6673, 9661, 4831, 10433, 4889, 9479, 6553, 12583, 5441, 10709, 5813, 7541, 3571, 10243,
    6959, 10889, 5441, 9491, 5869, 7549, 5903, 11447, 4931, 10289, 5449, 10159, 5171, 10343, 3779, 3919, 6043, 7951, 4391, 3923, 8699, 11939, 3583, 10303,
    5711, 10739, 7043, 10357, 6151, 9343, 4759, 13049, 4943, 10433, 5689, 13183, 6053, 12107, 5879, 11383, 7309, 11839, 5903, 10487, 3989, 10193, 6343, 7591,
    4391, 8783, 5189, 9539, 6163, 10333, 4409, 10499, 8363, 9241, 4621, 7603, 7309, 12239, 3803, 9551, 5689, 10303, 8573, 12107, 4691, 9923, 5479, 8599,
    5431, 12113, 4931, 7219, 9661, 7621, 5113, 11423, 9539, 8609, 4423, 11257, 4409, 3989, 5483, 10487, 6079, 9403, 5449, 10979, 4013, 10973, 5641, 7639,
    6343, 8861, 4793, 7243, 7069, 8629, 6673, 10433, 4019, 8839, 6733, 9421, 5381, 4013, 9203, 11399]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check27393 : witnessCheck certifiedMask zeroList 27393 values27393 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window27393 (n : ℕ) (hlo : 27393 ≤ n) (hhi : n < 27649)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check27393 (by omega) hlo (by simpa [values27393] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values27649 : List ℕ := [4423, 8641, 4951, 4019, 7043, 9431, 3631, 10357, 6569, 11519, 5501, 11587, 5419, 11593, 6553, 8861, 5879, 7673, 7309, 12379, 4903, 11447, 5189, 9319,
    10357, 7681, 5801, 7283, 5189, 9929, 3643, 9631, 4999, 11909, 8363, 7691, 4441, 9463, 4339, 11549, 4733, 8681, 6211, 10303, 6653, 10487, 5483, 7703,
    7219, 11959, 5281, 10607, 7481, 7309, 6763, 8101, 5011, 4073, 6959, 8699, 6121, 9661, 3659, 4079, 5483, 7321, 6121, 7723, 7309, 11069, 5531, 10613,
    5419, 8713, 5813, 7331, 4931, 4093, 5689, 9631, 6653, 11633, 5171, 10343, 6673, 7741, 4481, 8963, 7499, 9689, 6121, 8731, 4759, 8969, 9551, 4111,
    5431, 9883, 4999, 11399, 4073, 10457, 5839, 10069, 6653, 13367, 3881, 9403, 7069, 9661, 4493, 10937, 4079, 9539, 6553, 11677, 4481, 8963, 5189, 10559,
    5281, 10663, 5011, 8969, 5333, 8171, 3691, 11047, 6079, 11969, 7043, 10487, 5449, 7789, 5563, 9431, 5519, 4153, 7069, 10039, 4093, 12323, 4391, 4159,
    6163, 8191, 3701, 10973, 9479, 9749, 4513, 10663, 6949, 9029, 5333, 7411, 5791, 11059, 5869, 9689, 4793, 11447, 3709, 11083, 6173, 10607, 6761, 9043,
    5839, 10069, 4523, 10613, 6569, 8219, 6043, 12637, 4111, 7433, 4409, 10079, 4513, 9733, 3719, 9029, 7283, 7841, 5869, 8233, 6079, 13829, 3923, 9791,
    5479, 10159, 6053, 9491, 5879, 9043, 7069, 8839, 4523, 12113, 5801, 9049, 6733, 9631, 4423, 10973, 6299, 8849, 6043, 10723, 4999, 4229, 6653, 10607,
    6673, 11617, 6299, 9749, 5381, 8861, 4549, 8863, 5333, 7481, 4889, 9103, 5869, 12589, 5903, 11057, 7079, 9109, 7243, 9661, 4831, 12113, 6299, 9791,
    6043, 12517, 4441, 4259, 5573, 4261, 5623, 11827, 4889, 11549, 5381, 9803, 4549, 8893, 4903, 9551]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check27649 : witnessCheck certifiedMask zeroList 27649 values27649 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window27649 (n : ℕ) (hlo : 27649 ≤ n) (hhi : n < 27905)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check27649 (by omega) hlo (by simpa [values27649] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def values27905 : List ℕ := [5021, 4273, 6949, 10159, 4153, 9791, 4931, 9109, 6733, 11257, 6053, 4283, 6329, 10529, 6211, 10663, 4159, 9803, 5333, 11827, 4903, 7933, 5839, 11279,
    7331, 10723, 5419, 8329, 7283, 7541, 4943, 9133, 7219, 9631, 4583, 11057, 7481, 7549, 8443, 7951, 5419, 10739, 6329, 10559, 5563, 11587, 3779, 7559,
    10937, 12487, 5431, 9733, 6299, 13709, 4931, 10853, 5869, 10663, 6653, 0]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem check27905 : witnessCheck certifiedMask zeroList 27905 values27905 = true := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem window27905 (n : ℕ) (hlo : 27905 ≤ n) (hhi : n < 27965)
    (hn : n ∉ listed) : a n ≠ 0 := by
  exact witnessCheck_sound mask_checked check27905 (by omega) hlo (by simpa [values27905] using hhi)
    (no_zeroList_of_not_listed hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem positivebatch10_sound (n : ℕ) (hlo : 25601 ≤ n) (hhi : n < 27965)
    (hn : n ∉ listed) : a n ≠ 0 := by
  by_cases h25857 : n < 25857
  · exact window25601 n (by omega) (by omega) hn
  by_cases h26113 : n < 26113
  · exact window25857 n (by omega) (by omega) hn
  by_cases h26369 : n < 26369
  · exact window26113 n (by omega) (by omega) hn
  by_cases h26625 : n < 26625
  · exact window26369 n (by omega) (by omega) hn
  by_cases h26881 : n < 26881
  · exact window26625 n (by omega) (by omega) hn
  by_cases h27137 : n < 27137
  · exact window26881 n (by omega) (by omega) hn
  by_cases h27393 : n < 27393
  · exact window27137 n (by omega) (by omega) hn
  by_cases h27649 : n < 27649
  · exact window27393 n (by omega) (by omega) hn
  by_cases h27905 : n < 27905
  · exact window27649 n (by omega) (by omega) hn
  exact window27905 n (by omega) (by omega) hn


end A278341Finite

namespace A278341Finite

open OMA.S_oeis_a278341

theorem prefix_all_nonzeros (n : ℕ) (hlo : 1 ≤ n) (hhi : n < 27965)
    (hn : n ∉ listed) : a n ≠ 0 := by
  by_cases h2561 : n < 2561
  · exact positivebatch00_sound n (by omega) (by omega) hn
  by_cases h5121 : n < 5121
  · exact positivebatch01_sound n (by omega) (by omega) hn
  by_cases h7681 : n < 7681
  · exact positivebatch02_sound n (by omega) (by omega) hn
  by_cases h10241 : n < 10241
  · exact positivebatch03_sound n (by omega) (by omega) hn
  by_cases h12801 : n < 12801
  · exact positivebatch04_sound n (by omega) (by omega) hn
  by_cases h15361 : n < 15361
  · exact positivebatch05_sound n (by omega) (by omega) hn
  by_cases h17921 : n < 17921
  · exact positivebatch06_sound n (by omega) (by omega) hn
  by_cases h20481 : n < 20481
  · exact positivebatch07_sound n (by omega) (by omega) hn
  by_cases h23041 : n < 23041
  · exact positivebatch08_sound n (by omega) (by omega) hn
  by_cases h25601 : n < 25601
  · exact positivebatch09_sound n (by omega) (by omega) hn
  exact positivebatch10_sound n (by omega) (by omega) hn

theorem zero_iff_listed {n : ℕ} (hlo : 1 ≤ n) (hhi : n ≤ 27964) : a n = 0 ↔ n ∈ listed := by
  constructor
  · intro hz
    by_contra h
    exact prefix_all_nonzeros n hlo (by omega) h hz
  · exact fun h => (listed_sound n h).2

theorem listed_le_bound {n : ℕ} (hn : n ∈ listed) : n ≤ 27964 := by
  have hb : ∀ x ∈ listed, x ≤ 27964 := by decide +kernel
  exact hb n hn

theorem prefix_count : Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ 27964 ∧ a n = 0} = 208 := by
  have h : {n : ℕ | 1 ≤ n ∧ n ≤ 27964 ∧ a n = 0} = (listed : Set ℕ) := by
    ext n
    constructor
    · rintro ⟨l, u, hz⟩
      exact (zero_iff_listed l u).mp hz
    · intro hl
      exact ⟨(listed_sound n hl).1, listed_le_bound hl, (listed_sound n hl).2⟩
  rw [h, Set.ncard_coe_finset, listed_card]

theorem exact_iff_nonzero_tail : (type_of% @OMA.S_oeis_a278341.main) ↔
    ∀ n : ℕ, 27964 < n → a n ≠ 0 := by
  rw [exact_iff_no_other_zero]
  constructor
  · intro h n hn
    apply h n (by omega)
    exact fun hl => (not_le_of_gt hn) (listed_le_bound hl)
  · intro h n hlo hnot
    by_cases hhi : n ≤ 27964
    · exact prefix_all_nonzeros n hlo (by omega) hnot
    · exact h n (by omega)


end A278341Finite

theorem OMA.solution : OMA.R_oeis_a278341_R1.H1 :=
  A278341Finite.prefix_count
