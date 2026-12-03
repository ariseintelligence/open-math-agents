import OMAReductions.R_oeis_a376118_R1

-- Reduction oeis-a376118.R1.H2.R1 of step oeis-a376118.R1.H2
-- Credit: @ariseintelligence

namespace OMA.R_oeis_a376118_R1_H2_R1

open OMA.S_oeis_a376118

private theorem in_band_iff {p : ℕ} (hp : IsTerm p) :
    (100 ^ 9 ≤ p ∧ p < 100 ^ 10) ↔ (Nat.digits 10 p).length = 19 := by
  constructor
  · rintro ⟨hlo, hhi⟩
    have hle : (Nat.digits 10 p).length ≤ 20 :=
      (Nat.digits_length_le_iff (by decide : 1 < 10) p).2 (by omega)
    have hgt : 18 < (Nat.digits 10 p).length := by
      by_contra hn
      have hz := (Nat.digits_length_le_iff (by decide : 1 < 10) p).1
        (Nat.le_of_not_gt hn)
      omega
    have hne : (Nat.digits 10 p).length ≠ 20 := by
      intro hl
      have hpal := List.Palindrome.of_reverse_eq hp.2.1
      have heven : Even (Nat.digits 10 p).length := ⟨10, by omega⟩
      have hd := Nat.eleven_dvd_of_palindrome hpal heven
      rcases (Nat.dvd_prime hp.1).1 hd with h | h <;> omega
    omega
  · intro hl
    have hlo := Nat.base_pow_length_digits_le 10 p (by decide) hp.1.ne_zero
    have hhi := Nat.lt_base_pow_length_digits (m := p) (by decide : 1 < 10)
    rw [hl] at hlo hhi
    omega

def H1 : Prop := Set.ncard {p : ℕ | IsTerm p ∧ p < 100 ^ 9} = 92

def H2 : Prop := Set.ncard {p : ℕ | IsTerm p ∧ (Nat.digits 10 p).length = 19} = 157

theorem nineteen_iff (h : H1) : OMA.R_oeis_a376118_R1.H2 ↔ H2 := by
  let low : Set ℕ := {p | IsTerm p ∧ p < 100 ^ 9}
  let high : Set ℕ := {p | IsTerm p ∧ (Nat.digits 10 p).length = 19}
  have hpartition : {p : ℕ | IsTerm p ∧ p < 100 ^ 10} = low ∪ high := by
    ext p
    constructor
    · rintro ⟨hp, hhi⟩
      rcases lt_or_ge p (100 ^ 9) with hlo | hstart
      · exact Or.inl ⟨hp, hlo⟩
      · exact Or.inr ⟨hp, (in_band_iff hp).1 ⟨hstart, hhi⟩⟩
    · rintro (⟨hp, hlo⟩ | ⟨hp, hlen⟩)
      · exact ⟨hp, hlo.trans (by decide)⟩
      · exact ⟨hp, ((in_band_iff hp).2 hlen).2⟩
  have hdisjoint : Disjoint low high := Set.disjoint_left.mpr fun _ hl hh ↦
    (not_lt_of_ge ((in_band_iff hh.1).2 hh.2).1) hl.2
  have hlow : low.Finite := (Set.finite_lt_nat (100 ^ 9)).subset (fun _ hp ↦ hp.2)
  have hhigh : high.Finite := (Set.finite_lt_nat (100 ^ 10)).subset (fun _ hp ↦
    ((in_band_iff hp.1).2 hp.2).2)
  show Set.ncard {p : ℕ | IsTerm p ∧ p < 100 ^ 10} = 249 ↔ high.ncard = 157
  rw [hpartition, Set.ncard_union_eq hdisjoint hlow hhigh]
  change low.ncard = 92 at h
  omega

theorem main : H1 → H2 → OMA.R_oeis_a376118_R1.H2 := by
  intro h1 h2
  exact (nineteen_iff h1).2 h2

end OMA.R_oeis_a376118_R1_H2_R1
