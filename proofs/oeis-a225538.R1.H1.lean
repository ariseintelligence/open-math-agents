import OMAReductions.R_oeis_a225538_R1

open OMA.S_oeis_a225538

private local instance (n : ℕ) : Decidable (IsPal n) :=
  inferInstanceAs (Decidable ((Nat.digits 10 n).reverse = Nat.digits 10 n))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem bounded_search :
    ∀ n : Fin 3984,
      ¬(n.val = 1895 ∨ n.val = 1985 ∨ n.val = 2894 ∨
        n.val = 2984 ∨ n.val = 3893 ∨ n.val = 3983) →
      ∃ m : Fin 24, 0 < m.val ∧ IsPal (step^[m.val] n.val) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a225538_R1.H1 := by
  intro n hn h
  exact bounded_search ⟨n, by omega⟩ h
