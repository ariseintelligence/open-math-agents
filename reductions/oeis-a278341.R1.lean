import OMAStatements.S_oeis_a278341

-- Credit: @ariseintelligence

namespace OMA.R_oeis_a278341_R1

open OMA.S_oeis_a278341

def H1 : Prop := Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ 27964 ∧ a n = 0} = 208

def H2 : Prop := ∀ n : ℕ, 27964 < n → n % 2 = 0 → a n ≠ 0

def H3 : Prop := ∀ n : ℕ, 27964 < n → n % 2 = 1 → a n ≠ 0

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a278341.main := by
  intro hfinite heven hodd
  have same : {n : ℕ | 1 ≤ n ∧ a n = 0} = {n : ℕ | 1 ≤ n ∧ n ≤ 27964 ∧ a n = 0} := by
    ext n
    constructor
    · rintro ⟨hpos, hz⟩
      refine ⟨hpos, ?_, hz⟩
      by_contra hbound
      by_cases hparity : n % 2 = 0
      · exact heven n (by omega) hparity hz
      · exact hodd n (by omega) (by omega) hz
    · rintro ⟨hpos, _, hz⟩
      exact ⟨hpos, hz⟩
  change Set.ncard {n : ℕ | 1 ≤ n ∧ a n = 0} = 208
  rw [same]
  exact hfinite

end OMA.R_oeis_a278341_R1
