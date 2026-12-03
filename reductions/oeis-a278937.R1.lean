import OMAStatements.S_oeis_a278937

-- Credit: @ariseintelligence
-- Thanks to @goncalomsdias for the cube expansion and decimal-shift argument.

/-! The known families and the complete one- and two-nonzero-digit cases of
the cube-digit conjecture A278937. -/

namespace A278937SparseCubes

private def IsTerm (k : Nat) : Prop :=
  (∀ d ∈ Nat.digits 10 (k ^ 3), d ≤ 3) ∧ ∃ d ∈ Nat.digits 10 (k ^ 3), d = 3

private instance (k : Nat) : Decidable (IsTerm k) := by
  unfold IsTerm
  infer_instance

private theorem digits_mul_pow (k j : Nat) (hk : 0 < k) :
    Nat.digits 10 ((k * 10 ^ j) ^ 3) = List.replicate (j * 3) 0 ++ Nat.digits 10 (k ^ 3) := by
  rw [mul_pow, ← pow_mul, mul_comm, Nat.digits_base_pow_mul (by decide : 1 < 10)]
  positivity

theorem isTerm_mul_pow_iff {k : Nat} (hk : 0 < k) (j : Nat) :
    IsTerm (k * 10 ^ j) ↔ IsTerm k := by
  simp only [IsTerm, digits_mul_pow k j hk]
  constructor
  · rintro ⟨h, d, hd, rfl⟩
    refine ⟨fun e he ↦ h e (List.mem_append_right _ he), 3, ?_, rfl⟩
    rcases List.mem_append.mp hd with hzero | horiginal
    · have := List.eq_of_mem_replicate hzero
      omega
    · exact horiginal
  · rintro ⟨h, d, hd, rfl⟩
    refine ⟨?_, 3, List.mem_append_right _ hd, rfl⟩
    intro e he
    rcases List.mem_append.mp he with hzero | horiginal
    · have := List.eq_of_mem_replicate hzero
      omega
    · exact h e horiginal

private theorem padded_digits {low high gap : Nat} (hlo : low < 10 ^ gap) (hhi : 0 < high) :
    Nat.digits 10 (low + 10 ^ gap * high) =
      Nat.digits 10 low ++ List.replicate (gap - (Nat.digits 10 low).length) 0 ++ Nat.digits 10 high := by
  have hlen := (Nat.digits_length_le_iff (b := 10) (by decide) low).mpr hlo
  have hgap : (Nat.digits 10 low).length + (gap - (Nat.digits 10 low).length) = gap := by omega
  simpa only [hgap] using
    (Nat.digits_append_zeroes_append_digits (n := low) (k := gap - (Nat.digits 10 low).length)
      (by decide : 1 < 10) hhi).symm

private theorem one_plus_pow (g : Nat) (hg : 0 < g) : IsTerm (1 + 10 ^ g) := by
  have hsmall : 3 < 10 ^ g := by
    have h : (10 : Nat) ^ 1 ≤ 10 ^ g := by gcongr <;> omega
    omega
  have he : (1 + 10 ^ g : Nat) ^ 3 =
      1 + 10 ^ g * (3 + 10 ^ g * (3 + 10 ^ g * 1)) := by ring
  unfold IsTerm
  rw [he, padded_digits (by omega : 1 < 10 ^ g) (by positivity),
    padded_digits hsmall (by positivity), padded_digits hsmall (by decide)]
  simp [List.mem_replicate] <;> omega

theorem known_families {k : Nat} (h : (∃ a b : Nat, a < b ∧ k = 10 ^ a + 10 ^ b) ∨
    ∃ j : Nat, k = 684917 * 10 ^ j) : IsTerm k := by
  rcases h with ⟨a, b, hab, rfl⟩ | ⟨j, rfl⟩
  · have hpow : (10 : Nat) ^ b = 10 ^ a * 10 ^ (b - a) :=
      calc
        (10 : Nat) ^ b = 10 ^ (a + (b - a)) := congrArg (fun t : Nat ↦ (10 : Nat) ^ t) (by omega)
        _ = _ := pow_add ..
    have he : 10 ^ a + 10 ^ b = (1 + (10 : Nat) ^ (b - a)) * 10 ^ a := by
      rw [hpow]
      ring
    rw [he]
    exact (isTerm_mul_pow_iff (by positivity) a).mpr (one_plus_pow _ (by omega))
  · exact (isTerm_mul_pow_iff (by decide) j).mpr (by decide +kernel)

private theorem small_digits_cube : ∀ d : Fin 9,
    (∀ e ∈ Nat.digits 10 ((d.val + 1) ^ 3), e ≤ 3) → d.val = 0 := by
  decide +kernel

private theorem encoded_small_digit {d : Nat} (hpos : 0 < d) (hbound : d < 10)
    (h : ∀ e ∈ Nat.digits 10 (d ^ 3), e ≤ 3) : d = 1 := by
  let a : Fin 9 := ⟨d - 1, by omega⟩
  have ha : a.val + 1 = d := by dsimp [a]; omega
  have he := small_digits_cube a (ha.symm ▸ h)
  omega

theorem excludes_one_nonzero_digit {a j : Nat} (ha : 0 < a) (ha10 : a < 10) :
    ¬ IsTerm (a * 10 ^ j) := by
  intro h
  have ht := (isTerm_mul_pow_iff ha j).mp h
  obtain rfl := encoded_small_digit ha ha10 ht.1
  exact (by decide +kernel : ¬ IsTerm 1) ht

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private theorem close_two_digits : ∀ a b : Fin 9, ∀ g : Fin 3,
    IsTerm (a.val + 1 + (b.val + 1) * 10 ^ (g.val + 1)) → a.val = 0 ∧ b.val = 0 := by
  decide +kernel

theorem classifies_two_nonzero_digits {a b g j : Nat} (ha : 0 < a) (ha10 : a < 10)
    (hb : 0 < b) (hb10 : b < 10) (hg : 0 < g) :
    IsTerm ((a + b * 10 ^ g) * 10 ^ j) ↔ a = 1 ∧ b = 1 := by
  rw [isTerm_mul_pow_iff (by positivity)]
  constructor
  · intro hd
    by_cases hgap : g < 4
    · let x : Fin 9 := ⟨a - 1, by omega⟩
      let y : Fin 9 := ⟨b - 1, by omega⟩
      let z : Fin 3 := ⟨g - 1, by omega⟩
      have hx : x.val + 1 = a := by dsimp [x]; omega
      have hy : y.val + 1 = b := by dsimp [y]; omega
      have hz : z.val + 1 = g := by dsimp [z]; omega
      obtain ⟨h₁, h₂⟩ := close_two_digits x y z (by simpa only [hx, hy, hz] using hd)
      omega
    · have hwide : 10000 ≤ (10 : Nat) ^ g := by
        change (10 : Nat) ^ 4 ≤ 10 ^ g
        gcongr <;> omega
      have hlo : a ^ 3 < 10 ^ g := by
        have h : a ^ 3 ≤ (9 : Nat) ^ 3 := by gcongr; omega
        omega
      have hmix₁ : 3 * a ^ 2 * b < 10 ^ g := by
        have h : 3 * a ^ 2 * b ≤ 3 * (9 : Nat) ^ 2 * 9 := by gcongr <;> omega
        omega
      have hmix₂ : 3 * a * b ^ 2 < 10 ^ g := by
        have h : 3 * a * b ^ 2 ≤ 3 * (9 : Nat) * 9 ^ 2 := by gcongr <;> omega
        omega
      have he : (a + b * 10 ^ g) ^ 3 =
          a ^ 3 + 10 ^ g * (3 * a ^ 2 * b + 10 ^ g * (3 * a * b ^ 2 + 10 ^ g * b ^ 3)) := by ring
      have hall := hd.1
      rw [he, padded_digits hlo (by positivity), padded_digits hmix₁ (by positivity),
        padded_digits hmix₂ (by positivity)] at hall
      refine ⟨encoded_small_digit ha ha10 (fun d hd ↦ hall d ?_),
        encoded_small_digit hb hb10 (fun d hd ↦ hall d ?_)⟩
      · simp [hd]
      · simp [hd]
  · rintro ⟨rfl, rfl⟩
    simpa using one_plus_pow g hg


end A278937SparseCubes


/-! Reduce A278937 to roots with at least three nonzero digits and no factor of ten. -/

namespace A278937SparseCubes

private def nonzeroCount (digits : List Nat) : Nat := (digits.filter fun d ↦ d != 0).length

private theorem of_digits_eq_zero {ds : List Nat} (h : nonzeroCount ds = 0) :
    Nat.ofDigits 10 ds = 0 := by
  induction ds with
  | nil => rfl
  | cons d tail ih =>
    have hd : d = 0 := by
      by_contra hne
      simp [nonzeroCount, hne] at h
    have ht : nonzeroCount tail = 0 := by simpa [nonzeroCount, hd] using h
    simp [Nat.ofDigits_cons, hd, ih ht]

private theorem at_most_one_digit {ds : List Nat} (h : nonzeroCount ds ≤ 1)
    (bound : ∀ d ∈ ds, d < 10) :
    Nat.ofDigits 10 ds = 0 ∨ ∃ a j : Nat, 0 < a ∧ a < 10 ∧ Nat.ofDigits 10 ds = a * 10 ^ j := by
  induction ds with
  | nil => exact Or.inl rfl
  | cons d tail ih =>
    have htail (x : Nat) (hx : x ∈ tail) : x < 10 := bound x (List.mem_cons_of_mem _ hx)
    by_cases he : d = 0
    · have ht : nonzeroCount tail ≤ 1 := by simpa [nonzeroCount, he] using h
      rcases ih ht htail with hz | ⟨a, j, ha, ha10, heq⟩
      · exact Or.inl (by simp [Nat.ofDigits_cons, he, hz])
      · refine Or.inr ⟨a, j + 1, ha, ha10, ?_⟩
        rw [Nat.ofDigits_cons, he, zero_add, heq, pow_succ]
        ring
    · have ht : nonzeroCount tail = 0 := by
        have hs : nonzeroCount (d :: tail) = nonzeroCount tail + 1 := by simp [nonzeroCount, he]
        omega
      exact Or.inr ⟨d, 0, Nat.pos_of_ne_zero he, bound d (by simp),
        by simp [Nat.ofDigits_cons, of_digits_eq_zero ht]⟩

private theorem sparse_without_trailing_zero {k : Nat} (hk : 0 < k) (hn : ¬ 10 ∣ k)
    (h : nonzeroCount (Nat.digits 10 k) ≤ 2) :
    (∃ a : Nat, 0 < a ∧ a < 10 ∧ k = a) ∨
    (∃ a b g : Nat, 0 < a ∧ a < 10 ∧ 0 < b ∧ b < 10 ∧ 0 < g ∧ k = a + b * 10 ^ g) := by
  cases he : Nat.digits 10 k with
  | nil => exact (hk.ne' (Nat.digits_eq_nil_iff_eq_zero.mp he)).elim
  | cons a tail =>
    have hvalue := Nat.ofDigits_digits 10 k
    rw [he, Nat.ofDigits_cons] at hvalue
    have ha : a ≠ 0 := by
      intro hz
      rw [hz, zero_add] at hvalue
      exact hn ⟨Nat.ofDigits 10 tail, hvalue.symm⟩
    have hamem : a ∈ Nat.digits 10 k := by rw [he]; exact List.mem_cons_self
    have ha10 : a < 10 := Nat.digits_lt_base (by decide : 1 < 10) hamem
    have htail (d : Nat) (hd : d ∈ tail) : d < 10 :=
      Nat.digits_lt_base (by decide : 1 < 10) (by rw [he]; exact List.mem_cons_of_mem _ hd)
    have hs : nonzeroCount (Nat.digits 10 k) = nonzeroCount tail + 1 := by
      simp [he, nonzeroCount, ha]
    rcases at_most_one_digit (by omega : nonzeroCount tail ≤ 1) htail with hz | ⟨b, j, hb, hb10, hv⟩
    · exact Or.inl ⟨a, Nat.pos_of_ne_zero ha, ha10, by simpa [hz] using hvalue.symm⟩
    · refine Or.inr ⟨a, b, j + 1, Nat.pos_of_ne_zero ha, ha10, hb, hb10, by omega, ?_⟩
      rw [← hvalue, hv, pow_succ]
      ring

private theorem strip_tens (k : Nat) (h : 0 < k) :
    ∃ u j : Nat, 0 < u ∧ ¬ 10 ∣ u ∧ k = u * 10 ^ j := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hd : 10 ∣ k
    · obtain ⟨v, hv⟩ := hd
      obtain ⟨u, j, hu, hdiv, hj⟩ := ih v (by omega) (by omega)
      refine ⟨u, j + 1, hu, hdiv, ?_⟩
      rw [hv, hj, pow_succ]
      ring
    · exact ⟨k, 0, h, hd, by simp⟩

private def DenseCase : Prop :=
  ∀ u : Nat, ¬ 10 ∣ u → 3 ≤ nonzeroCount (Nat.digits 10 u) → IsTerm u → u = 684917

/-- The conjecture follows once the normalized roots with at least three
nonzero digits are classified. -/
theorem reduces_to_dense (h : DenseCase) (k : Nat) :
    IsTerm k ↔ ((∃ a b : Nat, a < b ∧ k = 10 ^ a + 10 ^ b) ∨
      ∃ j : Nat, k = 684917 * 10 ^ j) := by
  refine ⟨?_, known_families⟩
  intro ht
  have hk : 0 < k := by
    by_contra! hzero
    have he : k = 0 := by omega
    rw [he] at ht
    exact (by decide +kernel : ¬ IsTerm 0) ht
  obtain ⟨u, j, hu, hdiv, rfl⟩ := strip_tens k hk
  have hs := (isTerm_mul_pow_iff hu j).mp ht
  by_cases hc : 3 ≤ nonzeroCount (Nat.digits 10 u)
  · exact Or.inr ⟨j, by rw [h u hdiv hc hs]⟩
  · rcases sparse_without_trailing_zero hu hdiv (by omega) with
      ⟨a, ha, ha10, rfl⟩ | ⟨a, b, g, ha, ha10, hb, hb10, hg, rfl⟩
    · exact (excludes_one_nonzero_digit ha ha10 ht).elim
    · obtain ⟨rfl, rfl⟩ := (classifies_two_nonzero_digits ha ha10 hb hb10 hg).mp ht
      refine Or.inl ⟨j, g + j, by omega, ?_⟩
      rw [pow_add]
      ring


end A278937SparseCubes


namespace OMA.R_oeis_a278937_R1

open A278937SparseCubes

/-- No normalized root with exactly three nonzero digits qualifies. -/
def H1 : Prop :=
  ∀ u : ℕ, ¬ 10 ∣ u → ((Nat.digits 10 u).filter fun d ↦ d != 0).length = 3 →
    ¬ ((∀ d ∈ Nat.digits 10 (u ^ 3), d ≤ 3) ∧ ∃ d ∈ Nat.digits 10 (u ^ 3), d = 3)

/-- No normalized root with four or five nonzero digits qualifies. -/
def H2 : Prop :=
  ∀ u : ℕ, ¬ 10 ∣ u → 4 ≤ ((Nat.digits 10 u).filter fun d ↦ d != 0).length →
    ((Nat.digits 10 u).filter fun d ↦ d != 0).length ≤ 5 →
    ¬ ((∀ d ∈ Nat.digits 10 (u ^ 3), d ≤ 3) ∧ ∃ d ∈ Nat.digits 10 (u ^ 3), d = 3)

/-- The listed exception is the only normalized root with six or more
nonzero digits. -/
def H3 : Prop :=
  ∀ u : ℕ, ¬ 10 ∣ u → 6 ≤ ((Nat.digits 10 u).filter fun d ↦ d != 0).length →
    ((∀ d ∈ Nat.digits 10 (u ^ 3), d ≤ 3) ∧ ∃ d ∈ Nat.digits 10 (u ^ 3), d = 3) → u = 684917

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a278937.main := by
  intro h1 h2 h3 k
  apply reduces_to_dense _ k
  intro u hdiv hcount hterm
  change 3 ≤ ((Nat.digits 10 u).filter fun d ↦ d != 0).length at hcount
  by_cases hthree : ((Nat.digits 10 u).filter fun d ↦ d != 0).length = 3
  · exact (h1 u hdiv hthree hterm).elim
  by_cases hsmall : ((Nat.digits 10 u).filter fun d ↦ d != 0).length ≤ 5
  · exact (h2 u hdiv (by omega) hsmall hterm).elim
  exact h3 u hdiv (by omega) hterm

end OMA.R_oeis_a278937_R1
