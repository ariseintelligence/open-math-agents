import OMAStatements.S_oeis_a401905

namespace A401905Dyadic

open OMA.S_oeis_a401905

/-- Every fusible rational has a nonnegative numerator over a power of two. -/
theorem fusible_dyadic {x : ℚ} (hx : Fusible x) :
    ∃ m k : ℕ, x = (m : ℚ) / 2 ^ k := by
  apply hx {y | ∃ m k : ℕ, y = (m : ℚ) / 2 ^ k}
  · exact ⟨0, 0, by norm_num⟩
  · rintro a ⟨m, i, rfl⟩ b ⟨n, j, rfl⟩ _
    refine ⟨m * 2 ^ j + n * 2 ^ i + 2 ^ (i + j), i + j + 1, ?_⟩
    push_cast
    rw [pow_succ, pow_add]
    field_simp

def bitValue (positions : List ℕ) : ℚ :=
  (positions.map fun e => 1 / (2 : ℚ) ^ e).sum

theorem bitValue_shift (positions : List ℕ) :
    bitValue (positions.map Nat.succ) = bitValue positions / 2 := by
  induction positions with
  | nil => norm_num [bitValue]
  | cons e rest ih =>
    change 1 / (2 : ℚ) ^ (e + 1) + bitValue (rest.map Nat.succ) =
      (1 / (2 : ℚ) ^ e + bitValue rest) / 2
    rw [ih, pow_succ]
    field_simp

/-- A nonnegative dyadic below one has a finite ordered fractional binary
expansion, with no bit later than the given denominator exponent. -/
theorem fractional_binary_expansion {m k : ℕ} (hm : m < 2 ^ k) :
    ∃ positions : List ℕ, positions.Pairwise (· < ·) ∧
      (∀ e ∈ positions, 0 < e ∧ e ≤ k) ∧ bitValue positions = (m : ℚ) / 2 ^ k := by
  induction k generalizing m with
  | zero =>
    have hzero : m = 0 := by simpa using Nat.lt_succ_iff.mp hm
    exact ⟨[], List.Pairwise.nil, by simp, by norm_num [bitValue, hzero]⟩
  | succ k ih =>
    have hshifted {t : ℕ} (ht : t < 2 ^ k) :
        ∃ positions : List ℕ, positions.Pairwise (· < ·) ∧
          (∀ e ∈ positions, 1 < e ∧ e ≤ k + 1) ∧
            bitValue positions = (t : ℚ) / 2 ^ (k + 1) := by
      obtain ⟨positions, hs, hp, hv⟩ := ih ht
      refine ⟨positions.map Nat.succ, ?_, ?_, ?_⟩
      · exact List.pairwise_map.mpr (hs.imp fun h => Nat.succ_lt_succ h)
      · intro e he
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
        have h := hp d hd
        omega
      · rw [bitValue_shift, hv, pow_succ]
        field_simp
    by_cases hlow : m < 2 ^ k
    · obtain ⟨positions, hs, hp, hv⟩ := hshifted hlow
      exact ⟨positions, hs, fun e he => ⟨(hp e he).1.pos, (hp e he).2⟩, hv⟩
    have hrem : m - 2 ^ k < 2 ^ k := by
      rw [pow_succ] at hm
      omega
    obtain ⟨positions, hs, hp, hv⟩ := hshifted hrem
    refine ⟨1 :: positions, List.pairwise_cons.mpr ⟨fun e he => (hp e he).1, hs⟩,
      ?_, ?_⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · omega
      · exact ⟨(hp e he).1.pos, (hp e he).2⟩
    · change 1 / (2 : ℚ) ^ 1 + bitValue positions = (m : ℚ) / 2 ^ (k + 1)
      rw [hv, Nat.cast_sub (Nat.le_of_not_gt hlow), pow_succ]
      push_cast
      field_simp
      ring


/-- Subtracting a smaller nonnegative dyadic preserves the representation. -/
theorem dyadic_sub {a b : ℚ} (ha : ∃ m i : ℕ, a = (m : ℚ) / 2 ^ i)
    (hb : ∃ n j : ℕ, b = (n : ℚ) / 2 ^ j) (hle : b ≤ a) :
    ∃ m k : ℕ, a - b = (m : ℚ) / 2 ^ k := by
  obtain ⟨m, i, rfl⟩ := ha
  obtain ⟨n, j, rfl⟩ := hb
  have hmul : (n : ℚ) * 2 ^ i ≤ (m : ℚ) * 2 ^ j :=
    (div_le_div_iff₀ (by positivity) (by positivity)).mp hle
  have hnat : n * 2 ^ i ≤ m * 2 ^ j := by exact_mod_cast hmul
  refine ⟨m * 2 ^ j - n * 2 ^ i, i + j, ?_⟩
  rw [Nat.cast_sub hnat, pow_add]
  push_cast
  field_simp

/-- The binary deficit tests are defined on actual finite expansions for
fusible inputs. This establishes their dyadic prerequisite. -/
theorem fusible_deficit_expansion {x t : ℚ} (hx : Fusible x)
    (ht : ∃ m k : ℕ, t = (m : ℚ) / 2 ^ k) (hle : x ≤ t) (hs : t - x < 1) :
    ∃ positions : List ℕ, positions.Pairwise (· < ·) ∧
      (∀ e ∈ positions, 0 < e) ∧ bitValue positions = t - x := by
  obtain ⟨m, k, heq⟩ := dyadic_sub ht (fusible_dyadic hx) hle
  rw [heq] at hs
  have hq : (m : ℚ) < 2 ^ k := (div_lt_one (by positivity)).mp hs
  have hm : m < 2 ^ k := by exact_mod_cast hq
  obtain ⟨positions, hsort, hpos, hvalue⟩ := fractional_binary_expansion hm
  exact ⟨positions, hsort, fun e he => (hpos e he).1, hvalue.trans heq.symm⟩


private def unitBit (n : ℕ) : ℚ := 1 / 2 ^ n

private theorem unitBit_pos (n : ℕ) : 0 < unitBit n := by
  unfold unitBit
  positivity

private theorem unitBit_le {i j : ℕ} (h : i ≤ j) : unitBit j ≤ unitBit i :=
  one_div_pow_le_one_div_pow_of_le (show (1 : ℚ) ≤ 2 by norm_num) h

private theorem unitBit_succ (n : ℕ) : unitBit (n + 1) = unitBit n / 2 := by
  unfold unitBit
  rw [pow_succ]
  field_simp

private theorem fuse {a b : ℚ} (ha : Fusible a) (hb : Fusible b)
    (hbnd : |a - b| < 1) : Fusible ((a + b + 1) / 2) := by
  intro S hz hf
  exact hf a (ha S hz hf) b (hb S hz hf) hbnd

private theorem zero_fusible : Fusible 0 := fun _ hz _ => hz

private theorem parents_strictly_smaller {a b : ℚ} (hbnd : |a - b| < 1) :
    a < (a + b + 1) / 2 ∧ b < (a + b + 1) / 2 := by
  obtain ⟨hl, hr⟩ := abs_lt.mp hbnd
  exact ⟨by linarith, by linarith⟩

private theorem at_least_half_of_nonzero_initial {a : ℚ} (ha : a ≠ 0)
    (h : ∃ n : ℕ, a = 1 - unitBit n) : (1 / 2 : ℚ) ≤ a := by
  obtain ⟨n, rfl⟩ := h
  have hn : 1 ≤ n := by
    by_contra! hn
    have : n = 0 := by omega
    subst n
    norm_num [unitBit] at ha
  have hle := unitBit_le hn
  rw [show unitBit 1 = (1 / 2 : ℚ) by norm_num [unitBit]] at hle
  linarith

/-- The fusible rationals below one are 0, 1/2, 3/4, 7/8, and so on. -/
theorem fusible_below_one {x : ℚ} (hx : x < 1) :
    Fusible x ↔ ∃ n : ℕ, x = 1 - unitBit n := by
  constructor
  · intro hf
    let allowed : Set ℚ := {y | y < 1 → ∃ n : ℕ, y = 1 - unitBit n}
    have hzero : (0 : ℚ) ∈ allowed := by
      intro _
      exact ⟨0, by norm_num [unitBit]⟩
    have hclosed : ∀ a ∈ allowed, ∀ b ∈ allowed, |a - b| < 1 →
        (a + b + 1) / 2 ∈ allowed := by
      intro a ha b hb hab hc
      obtain ⟨ha', hb'⟩ := parents_strictly_smaller hab
      have hA := ha (ha'.trans hc)
      have hB := hb (hb'.trans hc)
      by_cases ha0 : a = 0
      · obtain ⟨n, hn⟩ := hB
        refine ⟨n + 1, ?_⟩
        rw [ha0, hn, unitBit_succ]
        ring
      have hb0 : b = 0 := by
        by_contra hb0
        have haHalf := at_least_half_of_nonzero_initial ha0 hA
        have hbHalf := at_least_half_of_nonzero_initial hb0 hB
        linarith
      obtain ⟨n, hn⟩ := hA
      refine ⟨n + 1, ?_⟩
      rw [hb0, hn, unitBit_succ]
      ring
    exact hf allowed hzero hclosed hx
  · clear hx
    intro h
    obtain ⟨n, rfl⟩ := h
    induction n with
    | zero => simpa [unitBit] using zero_fusible
    | succ n ih =>
      have hpos := unitBit_pos n
      have hle := unitBit_le (Nat.zero_le n)
      rw [show unitBit 0 = (1 : ℚ) by norm_num [unitBit]] at hle
      have hdist : |(0 : ℚ) - (1 - unitBit n)| < 1 := by
        rw [abs_lt]
        constructor <;> linarith
      convert fuse zero_fusible ih hdist using 1
      rw [unitBit_succ]
      ring


def singleBit (x : ℚ) : Prop := x = 0 ∨ ∃ n : ℕ, x = unitBit n

def atMostTwoBits (x : ℚ) : Prop :=
  ∃ a b, singleBit a ∧ singleBit b ∧ x = a + b

private theorem singleBit_nonneg {x : ℚ} (h : singleBit x) : 0 ≤ x := by
  rcases h with rfl | ⟨n, rfl⟩
  · exact le_rfl
  · exact (unitBit_pos n).le

private theorem singleBit_div_two {x : ℚ} (h : singleBit x) : singleBit (x / 2) := by
  rcases h with rfl | ⟨n, rfl⟩
  · exact Or.inl (by norm_num)
  · exact Or.inr ⟨n + 1, (unitBit_succ n).symm⟩

private theorem twoBits_of_single {x : ℚ} (h : singleBit x) : atMostTwoBits x :=
  ⟨x, 0, h, Or.inl rfl, by simp⟩

private theorem twoBits_div_two {x : ℚ} (h : atMostTwoBits x) : atMostTwoBits (x / 2) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := h
  exact ⟨a / 2, b / 2, singleBit_div_two ha, singleBit_div_two hb, by ring⟩

private theorem singleBit_discrete_bound {x : ℚ} {k : ℕ}
    (hx : singleBit x) (h : x < unitBit k) : x ≤ unitBit (k + 1) := by
  rcases hx with rfl | ⟨n, rfl⟩
  · exact (unitBit_pos _).le
  · have hkn : k < n := by
      by_contra! hc
      exact (not_le_of_gt h) (unitBit_le hc)
    exact unitBit_le hkn

private theorem twoBits_between_quarters {d : ℚ} (hd : atMostTwoBits d)
    (hlo : 1 / 4 < d) (hhi : d < 1 / 2) :
    ∃ v, singleBit v ∧ v ≤ 1 / 8 ∧ d = 1 / 4 + v := by
  obtain ⟨a, b, ha, hb, hsum⟩ := hd
  have horder : ∃ u v, v ≤ u ∧ singleBit u ∧ singleBit v ∧ d = u + v := by
    rcases le_total a b with h | h
    · exact ⟨b, a, h, hb, ha, by rwa [add_comm]⟩
    · exact ⟨a, b, h, ha, hb, hsum⟩
  obtain ⟨u, v, huv, hu, hv, rfl⟩ := horder
  have hv0 := singleBit_nonneg hv
  have hulo : (1 / 4 : ℚ) ≤ u := by
    by_contra! h
    have hbound : u ≤ unitBit 3 := singleBit_discrete_bound hu
      (by rwa [show unitBit 2 = (1 / 4 : ℚ) by norm_num [unitBit]])
    rw [show unitBit 3 = (1 / 8 : ℚ) by norm_num [unitBit]] at hbound
    linarith
  have huhi : u < unitBit 1 := by
    rw [show unitBit 1 = (1 / 2 : ℚ) by norm_num [unitBit]]
    linarith
  have huEq : u = 1 / 4 := le_antisymm
    (by
      have h := singleBit_discrete_bound hu huhi
      rwa [show unitBit (1 + 1) = (1 / 4 : ℚ) by norm_num [unitBit]] at h) hulo
  have hvhi : v < unitBit 2 := by
    rw [show unitBit 2 = (1 / 4 : ℚ) by norm_num [unitBit]]
    linarith
  have hv8 := singleBit_discrete_bound hv hvhi
  rw [show unitBit (2 + 1) = (1 / 8 : ℚ) by norm_num [unitBit]] at hv8
  exact ⟨v, hv, hv8, by rw [huEq]⟩

/-- The mixed-input fusion below 3/2 preserves the two-bit test. -/
private theorem twoBits_mixed_fusion {d : ℚ} {n : ℕ}
    (hd : atMostTwoBits d) (hhi : d ≤ 1 / 2) (hn : 1 ≤ n)
    (hpos : (1 / 2 : ℚ) < d + unitBit n) :
    atMostTwoBits ((d + unitBit n - 1 / 2) / 2) := by
  by_cases hn1 : n = 1
  · subst n
    rw [show unitBit 1 = (1 / 2 : ℚ) by norm_num [unitBit], add_sub_cancel_right]
    exact twoBits_div_two hd
  by_cases heq : d = 1 / 2
  · rw [heq, add_comm, add_sub_cancel_right]
    exact twoBits_of_single (singleBit_div_two (Or.inr ⟨n, rfl⟩))
  have hn2 : 2 ≤ n := by omega
  have hbit : unitBit n ≤ 1 / 4 := by
    calc
      _ ≤ unitBit 2 := unitBit_le hn2
      _ = _ := by norm_num [unitBit]
  have hquarter : (1 / 4 : ℚ) < d := by linarith
  obtain ⟨v, hv, hv8, hdv⟩ := twoBits_between_quarters hd hquarter (lt_of_le_of_ne hhi heq)
  have hnEq : n = 2 := by
    by_contra h
    have hn3 : 3 ≤ n := by omega
    have hb : unitBit n ≤ 1 / 8 := by
      calc
        _ ≤ unitBit 3 := unitBit_le hn3
        _ = _ := by norm_num [unitBit]
    linarith
  subst n
  rw [hdv, show unitBit 2 = (1 / 4 : ℚ) by norm_num [unitBit]]
  convert twoBits_of_single (singleBit_div_two hv) using 1
  ring

/-- For fusible inputs from 1 to 3/2, the deficit from 3/2 uses at most two bits. -/
theorem fusible_deficit_below_three_halves {x : ℚ} (hx : Fusible x)
    (hlo : 1 ≤ x) (hhi : x < 3 / 2) : atMostTwoBits (3 / 2 - x) := by
  let allowed : Set ℚ := {y | Fusible y ∧ (1 ≤ y → y < 3 / 2 → atMostTwoBits (3 / 2 - y))}
  have hzero : (0 : ℚ) ∈ allowed := ⟨zero_fusible, by norm_num⟩
  have ordered {a b : ℚ} (ha : a ∈ allowed) (hb : b ∈ allowed) (hab : a ≤ b)
      (hdist : |a - b| < 1) : (a + b + 1) / 2 ∈ allowed := by
    refine ⟨fuse ha.1 hb.1 hdist, ?_⟩
    intro _ hc
    have ha1 : a < 1 := by linarith
    obtain ⟨m, hm⟩ := (fusible_below_one ha1).mp ha.1
    by_cases hb1 : b < 1
    · obtain ⟨n, hn⟩ := (fusible_below_one hb1).mp hb.1
      refine ⟨unitBit (m + 1), unitBit (n + 1), Or.inr ⟨_, rfl⟩, Or.inr ⟨_, rfl⟩, ?_⟩
      rw [hm, hn, unitBit_succ, unitBit_succ]
      ring
    have hb15 := (parents_strictly_smaller hdist).2.trans hc
    have hbge := le_of_not_gt hb1
    have hdeficit := hb.2 hbge hb15
    have hm1 : 1 ≤ m := by
      by_contra! h
      have hzeroM : m = 0 := by omega
      rw [hzeroM] at hm
      norm_num [unitBit] at hm
      have habs := (abs_lt.mp hdist).1
      linarith
    have hgap : (1 / 2 : ℚ) < (3 / 2 - b) + unitBit m := by linarith
    have hgood := twoBits_mixed_fusion hdeficit (by linarith) hm1 hgap
    convert hgood using 1
    rw [hm]
    ring
  have hclosed : ∀ a ∈ allowed, ∀ b ∈ allowed, |a - b| < 1 →
      (a + b + 1) / 2 ∈ allowed := by
    intro a ha b hb hab
    rcases le_total a b with h | h
    · exact ordered ha hb h hab
    · rw [add_comm a b]
      exact ordered hb ha h (by rwa [abs_sub_comm])
  exact (hx allowed hzero hclosed).2 hlo hhi

end A401905Dyadic

#print axioms A401905Dyadic.fusible_dyadic
#print axioms A401905Dyadic.fractional_binary_expansion

#print axioms A401905Dyadic.fusible_deficit_expansion

#print axioms A401905Dyadic.fusible_below_one

#print axioms A401905Dyadic.fusible_deficit_below_three_halves