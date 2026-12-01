import OMAReductions.R_oeis_a391120_R1

/-!
Every base ending in 1 can be written as 1 + 10^r * a with r positive
and a not divisible by 10. If the units digit of a is 1, 3, 7 or 9,
the binomial expansion supplies a decimal 9 in one of the first nine powers.
The two remaining cases separate a nonzero even digit from the digit 5.
-/

namespace OMA.R_oeis_a391120_R1_H2_R1

/-- A nonzero digit of the quotient after division by a power of ten occurs in the original number. -/
private theorem nine_of_quotient (n r : ℕ) (h : (n / 10 ^ r) % 10 = 9) :
    9 ∈ Nat.digits 10 n := by
  induction r generalizing n with
  | zero =>
    simp only [pow_zero, Nat.div_one] at h
    rw [Nat.digits_eq_cons_digits_div (by decide) (by omega : n ≠ 0), h]
    simp
  | succ r ih =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul] at h
    have hn : n ≠ 0 := by
      intro hz
      simp [hz] at h
    rw [Nat.digits_eq_cons_digits_div (by decide) hn]
    exact List.mem_cons_of_mem _ (ih (n / 10) h)

/-- Only the linear term of the binomial expansion matters at this precision. -/
private theorem linear_term (b M : ℕ) (h : M ∣ b * b) (k : ℕ) :
    ∃ t : ℕ, (1 + b) ^ k = 1 + k * b + M * t := by
  obtain ⟨u, hu⟩ := h
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨k * u + t * (1 + b), ?_⟩
    rw [pow_succ, ht]
    calc
      (1 + k * b + M * t) * (1 + b) =
          1 + (k + 1) * b + k * (b * b) + M * (t * (1 + b)) := by ring
      _ = _ := by rw [hu]; ring

/-- If the first nonzero digit above the units in a number ending in 1 is 1, 3, 7, or 9,
then one of its first nine positive powers contains a decimal 9. -/
private theorem nine_in_power_of_unit_digit (r a : ℕ) (hr : 0 < r)
    (ha : a % 10 = 1 ∨ a % 10 = 3 ∨ a % 10 = 7 ∨ a % 10 = 9) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 9 ∧ 9 ∈ Nat.digits 10 ((1 + 10 ^ r * a) ^ k) := by
  obtain ⟨k, hk1, hk9, hk⟩ : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 9 ∧ (k * a) % 10 = 9 := by
    rcases ha with h | h | h | h
    · exact ⟨9, by decide, by decide, by rw [Nat.mul_mod, h]⟩
    · exact ⟨3, by decide, by decide, by rw [Nat.mul_mod, h]⟩
    · exact ⟨7, by decide, by decide, by rw [Nat.mul_mod, h]⟩
    · exact ⟨1, by decide, by decide, by simpa using h⟩
  have hd : 10 ^ (r + 1) ∣ (10 ^ r * a) * (10 ^ r * a) := by
    have hh := Nat.pow_dvd_pow 10 (show r + 1 ≤ r + r by omega)
    rw [pow_add (10 : ℕ) r r] at hh
    simpa only [mul_assoc, mul_left_comm, mul_comm] using dvd_mul_of_dvd_left hh (a * a)
  obtain ⟨t, ht⟩ := linear_term (10 ^ r * a) (10 ^ (r + 1)) hd k
  refine ⟨k, hk1, hk9, nine_of_quotient _ r ?_⟩
  have hr' : 1 < (10 : ℕ) ^ r := one_lt_pow₀ (by decide) (by omega)
  rw [ht, pow_succ]
  rw [show 1 + k * (10 ^ r * a) + 10 ^ r * 10 * t =
      10 ^ r * (10 * t + k * a) + 1 by ring]
  rw [Nat.mul_add_div (by omega : 0 < 10 ^ r), Nat.div_eq_of_lt hr', Nat.add_zero,
    Nat.mul_add_mod, hk]

/-- The first nonzero digit above the units is even. -/
def H1 : Prop :=
  ∀ r a : ℕ, 0 < r → (a % 10 = 2 ∨ a % 10 = 4 ∨ a % 10 = 6 ∨ a % 10 = 8) →
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 ((1 + 10 ^ r * a) ^ k)

/-- The first nonzero digit above the units is 5. -/
def H2 : Prop :=
  ∀ r a : ℕ, 0 < r → a % 10 = 5 →
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 ((1 + 10 ^ r * a) ^ k)

theorem main : H1 → H2 → OMA.R_oeis_a391120_R1.H2 := by
  intro heven hfive n hn hone
  obtain ⟨r, a, ha, hfac⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (show n - 1 ≠ 0 by omega) 10 (by decide)
  have hn' : n = 1 + 10 ^ r * a := by omega
  have hr : 0 < r := by
    by_contra! hz
    have hr0 : r = 0 := by omega
    simp only [hr0, pow_zero, one_mul] at hfac
    exact ha (Nat.dvd_of_mod_eq_zero (by omega))
  have hnot0 : a % 10 ≠ 0 := fun h => ha (Nat.dvd_of_mod_eq_zero h)
  rw [hn']
  rcases (show (a % 10 = 2 ∨ a % 10 = 4 ∨ a % 10 = 6 ∨ a % 10 = 8) ∨
      a % 10 = 5 ∨ (a % 10 = 1 ∨ a % 10 = 3 ∨ a % 10 = 7 ∨ a % 10 = 9) by omega)
    with hev | hf | hunit
  · exact heven r a hr hev
  · exact hfive r a hr hf
  · obtain ⟨k, _, hk, hd⟩ := nine_in_power_of_unit_digit r a hr hunit
    exact ⟨k, hk.trans (by decide), hd⟩

end OMA.R_oeis_a391120_R1_H2_R1
