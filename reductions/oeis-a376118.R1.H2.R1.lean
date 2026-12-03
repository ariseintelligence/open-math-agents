import OMAReductions.R_oeis_a376118_R1

-- Reduction oeis-a376118.R1.H2.R1 of step oeis-a376118.R1.H2
-- Credit: @ariseintelligence


private theorem ofDigits_reverse_mod11 (digits : List Nat) :
    ((Nat.ofDigits 10 digits.reverse : Nat) : ZMod 11) =
      (-1 : ZMod 11) ^ (digits.length + 1) * ((Nat.ofDigits 10 digits : Nat) : ZMod 11) := by
  have hten : (10 : ZMod 11) = -1 := by decide +kernel
  have hnil : Nat.ofDigits (10 : Nat) [] = 0 := rfl
  induction digits with
  | nil => simp [Nat.ofDigits]
  | cons digit tail ih =>
      simp only [List.reverse_cons, Nat.ofDigits_append, hnil,
        Nat.ofDigits_cons, List.length_reverse, List.length_cons, Nat.cast_add, Nat.cast_mul,
        Nat.cast_pow, Nat.cast_ofNat, Nat.cast_zero, hten, ih, pow_succ]
      ring

theorem eleven_dvd_even_palindrome {n : Nat}
    (hpal : (Nat.digits 10 n).reverse = Nat.digits 10 n)
    (heven : Even (Nat.digits 10 n).length) : 11 ∣ n := by
  have hsign : (-1 : ZMod 11) ^ ((Nat.digits 10 n).length + 1) = -1 := by
    obtain ⟨k, hk⟩ := heven
    rw [hk, ← two_mul, pow_succ, pow_mul]
    simp
  have hneg := ofDigits_reverse_mod11 (Nat.digits 10 n)
  rw [hpal, Nat.ofDigits_digits, hsign, neg_one_mul] at hneg
  have hzero : (2 : ZMod 11) * (n : ZMod 11) = 0 := by
    calc
      _ = (n : ZMod 11) + n := by ring
      _ = (n : ZMod 11) + -(n : ZMod 11) := congrArg (fun t => (n : ZMod 11) + t) hneg
      _ = 0 := add_neg_cancel _
  have hinverse : (6 : ZMod 11) * 2 = 1 := by decide +kernel
  apply (ZMod.natCast_eq_zero_iff n 11).mp
  calc
    (n : ZMod 11) = (6 * 2) * n := by rw [hinverse, one_mul]
    _ = 6 * (2 * (n : ZMod 11)) := by rw [mul_assoc]
    _ = 0 := by rw [hzero, mul_zero]

theorem prime_even_palindrome_eq_eleven {n : Nat} (hp : n.Prime)
    (hpal : (Nat.digits 10 n).reverse = Nat.digits 10 n)
    (heven : Even (Nat.digits 10 n).length) : n = 11 := by
  exact ((Nat.prime_dvd_prime_iff_eq (by decide +kernel) hp).mp
    (eleven_dvd_even_palindrome hpal heven)).symm



namespace OMA.R_oeis_a376118_R1_H2_R1

open OMA.S_oeis_a376118

private theorem term_length_nineteen {p : Nat} (hp : IsTerm p)
    (hlow : 100 ^ 9 ≤ p) (hhigh : p < 100 ^ 10) : (Nat.digits 10 p).length = 19 := by
  have h₁ : 19 ≤ (Nat.digits 10 p).length := by
    by_contra! hn
    have hb := Nat.lt_base_pow_length_digits (b := 10) (m := p) (by decide)
    have hm := Nat.pow_le_pow_right (by decide : 0 < 10)
      (show (Nat.digits 10 p).length ≤ 18 by omega)
    omega
  have h₂ : (Nat.digits 10 p).length ≤ 20 := by
    by_contra! hn
    have hb := Nat.base_pow_length_digits_le 10 p (by decide) hp.1.ne_zero
    have hm := Nat.pow_le_pow_right (by decide : 0 < 10)
      (show 21 ≤ (Nat.digits 10 p).length by omega)
    omega
  by_contra hn
  have h20 : (Nat.digits 10 p).length = 20 := by omega
  have heven : Even (Nat.digits 10 p).length := by rw [h20]; decide
  have heq := prime_even_palindrome_eq_eleven hp.1 hp.2.1 heven
  omega

/-- The terms with fewer than nineteen decimal digits. -/
def H1 : Prop :=
  Set.ncard {p : Nat | IsTerm p ∧ p < 100 ^ 9} = 92

/-- Count the nineteen-digit terms whose first ten digits use at most two labels. -/
def H2 : Prop :=
  Set.ncard {p : Nat | IsTerm p ∧ (Nat.digits 10 p).length = 19 ∧
    (Finset.univ.image (fun i : Fin 10 => (Nat.digits 10 p).getD i.val 0)).card ≤ 2} = 157

/-- Exclude nineteen-digit terms whose first ten digits use at least three labels. -/
def H3 : Prop :=
  ∀ p : Nat, IsTerm p → (Nat.digits 10 p).length = 19 →
    (Finset.univ.image (fun i : Fin 10 => (Nat.digits 10 p).getD i.val 0)).card ≤ 2

theorem main : H1 → H2 → H3 → OMA.R_oeis_a376118_R1.H2 := by
  intro hlow hband hclasses
  let low : Set Nat := {p | IsTerm p ∧ p < 100 ^ 9}
  let band : Set Nat := {p | IsTerm p ∧ (Nat.digits 10 p).length = 19 ∧
    (Finset.univ.image (fun i : Fin 10 => (Nat.digits 10 p).getD i.val 0)).card ≤ 2}
  have band_below {p : Nat} (h : p ∈ band) : p < 100 ^ 10 := by
    have hb := Nat.lt_base_pow_length_digits (b := 10) (m := p) (by decide)
    have hl : (Nat.digits 10 p).length = 19 := h.2.1
    rw [hl] at hb
    omega
  have hpartition : {p : Nat | IsTerm p ∧ p < 100 ^ 10} = low ∪ band := by
    ext p
    constructor
    · rintro ⟨hp, hb⟩
      by_cases hl : p < 100 ^ 9
      · exact Or.inl ⟨hp, hl⟩
      · have hd := term_length_nineteen hp (by omega) hb
        exact Or.inr ⟨hp, hd, hclasses _ hp hd⟩
    · rintro (⟨hp, hl⟩ | hb)
      · exact ⟨hp, by omega⟩
      · exact ⟨hb.1, band_below hb⟩
  have hdisj : Disjoint low band := by
    apply Set.disjoint_left.mpr
    intro p h₁ h₂
    have hp : IsTerm p := h₂.1
    have hl : (Nat.digits 10 p).length = 19 := h₂.2.1
    have hb := Nat.base_pow_length_digits_le 10 p (by decide) hp.1.ne_zero
    rw [hl] at hb
    have hsmall : p < 100 ^ 9 := h₁.2
    omega
  have hf₁ : low.Finite := (Set.finite_lt_nat (100 ^ 9)).subset fun _ hp => hp.2
  have hf₂ : band.Finite := (Set.finite_lt_nat (100 ^ 10)).subset fun _ hp => band_below hp
  change ({p : Nat | IsTerm p ∧ p < 100 ^ 10} : Set Nat).ncard = 249
  rw [hpartition, Set.ncard_union_eq hdisj hf₁ hf₂]
  exact congrArg₂ (· + ·) (show low.ncard = 92 from hlow) (show band.ncard = 157 from hband)

end OMA.R_oeis_a376118_R1_H2_R1

