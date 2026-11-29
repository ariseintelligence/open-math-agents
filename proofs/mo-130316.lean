import OMAStatements.S_mo_130316

theorem OMA.solution : type_of% @OMA.S_mo_130316.main := by
  intro a b n ha hb he
  have hodd := Nat.odd_iff.mp ((by decide : Odd (3 : ℕ)).pow (n := a))
  have heven := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega : b ≠ 0))
  refine ⟨by omega, ?_⟩
  intro h
  have hs : (3 : ℕ) ∣ 2 ^ b + n := he ▸ dvd_pow_self 3 (by omega)
  have hd := Nat.dvd_sub hs (Nat.dvd_of_mod_eq_zero h)
  rw [Nat.add_sub_cancel] at hd
  exact (by decide : ¬ (3 : ℕ) ∣ 2) ((by decide : Nat.Prime 3).dvd_of_dvd_pow hd)
