import Dyadic
import LowerClosure

namespace A401905LowerRule

open OMA.S_oeis_a401905 A401905Dyadic A401905Prefix A401905LowerClosure

private def budget (s : Finset ℕ) : Prop :=
  ∀ e ∈ s, 0 < e ∧ s.card ≤ e + 2

private def shift (s : Finset ℕ) : Finset ℕ :=
  s.map ⟨Nat.succ, fun _ _ h => Nat.succ.inj h⟩

@[simp] private theorem card_shift (s : Finset ℕ) : (shift s).card = s.card :=
  Finset.card_map _

private theorem value_shift (s : Finset ℕ) :
    setValue (shift s) = setValue s / 2 := by
  unfold shift setValue
  rw [Finset.sum_map, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  change bit (i + 1) = bit i / 2
  linarith [bit_succ i]

private theorem shift_budget {s : Finset ℕ} (hb : ∀ e ∈ s, s.card ≤ e + 3) :
    budget (shift s) := by
  intro e he
  obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp he
  have hbound := hb d hd
  change 0 < d + 1 ∧ (shift s).card ≤ d + 1 + 2
  rw [card_shift]
  omega

private theorem bit_le_value {s : Finset ℕ} {e : ℕ} (he : e ∈ s) :
    bit e ≤ setValue s :=
  Finset.single_le_sum (f := bit) (fun i _ => (bit_pos i).le) he

private theorem all_ge_of_small {s : Finset ℕ} {p : ℕ}
    (h : setValue s < 2 * bit p) :
    ∀ e ∈ s, p ≤ e := by
  intro e he
  by_contra! hel
  have hb := bit_le_value he
  have hm : bit p ≤ bit (e + 1) := bit_mono (by omega)
  linarith [bit_succ e]

private theorem sorted_positions (s : Finset ℕ) :
    (s.sort).Pairwise (· < ·) := by
  have hle : (s.sort).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hne : (s.sort).Nodup := Finset.sort_nodup _ _
  exact (List.pairwise_and_iff.mpr ⟨hle, hne⟩).imp fun h => lt_of_le_of_ne h.1 h.2

private theorem value_lt_set_tail {s : Finset ℕ} {p : ℕ}
    (h : ∀ e ∈ s, p ≤ e) : setValue s < 2 * bit p := by
  have hsort := sorted_positions s
  have hval := value_toFinset hsort
  rw [Finset.sort_toFinset] at hval
  rw [hval]
  apply value_lt_tail hsort
  intro e he
  have hmem : e ∈ (s.sort).toFinset := List.mem_toFinset.mpr he
  rw [Finset.sort_toFinset] at hmem
  exact h e hmem

private theorem nonempty_from_positive {s : Finset ℕ} (h : 0 < setValue s) :
    s.Nonempty := by
  by_contra! hz
  rw [hz] at h
  simp [setValue] at h

private theorem single_as_set {x : ℚ} (hx : singleBit x) :
    ∃ s : Finset ℕ, setValue s = x ∧ s.card ≤ 1 := by
  rcases hx with rfl | ⟨n, rfl⟩
  · exact ⟨∅, by simp [setValue], by simp⟩
  · refine ⟨{n}, ?_, by simp⟩
    change setValue {n} = bit n
    simp [setValue]

private theorem two_as_set {x : ℚ} (hx : atMostTwoBits x) (hsmall : x < 1) :
    ∃ s : Finset ℕ, setValue s = x ∧ s.card ≤ 2 := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hx
  obtain ⟨s, hs, hcs⟩ := single_as_set ha
  obtain ⟨t, ht, hct⟩ := single_as_set hb
  obtain ⟨u, hu, hcount⟩ := add_bits (positions := s) (addend := t)
    (by rwa [hs, ht])
  have hcu := total_le_of_all_prefixes hcount
  exact ⟨u, by rwa [hs, ht] at hu, by omega⟩

private theorem middle_as_set {x : ℚ} (hx : Fusible x)
    (hlo : 1 < x) (hhi : x ≤ 3 / 2) :
    ∃ s : Finset ℕ, setValue s = 3 / 2 - x ∧ s.card ≤ 2 := by
  rcases eq_or_lt_of_le hhi with rfl | hlt
  · exact ⟨∅, by norm_num [setValue], by simp⟩
  exact two_as_set (fusible_deficit_below_three_halves hx hlo.le hlt) (by linarith)

private theorem deficit_budget_middle {x : ℚ} (hx : Fusible x)
    (hlo : 1 < x) (hhi : x ≤ 3 / 2) :
    ∃ s : Finset ℕ, budget s ∧ setValue s = 2 - x := by
  obtain ⟨s, hs, hc⟩ := middle_as_set hx hlo hhi
  have hsmall : setValue s < 2 * bit 2 := by
    rw [hs, show 2 * bit 2 = (1 / 2 : ℚ) by norm_num [bit]]
    linarith
  have hmin := all_ge_of_small hsmall
  have h1 : 1 ∉ s := fun h => by have hd := hmin 1 h; omega
  refine ⟨insert 1 s, ?_, ?_⟩
  · intro e he
    have hl := Finset.card_insert_le 1 s
    rcases Finset.mem_insert.mp he with rfl | he
    · omega
    · have hd := hmin e he
      omega
  · change (∑ e ∈ insert 1 s, bit e) = _
    rw [Finset.sum_insert h1]
    change bit 1 + setValue s = _
    rw [hs, show bit 1 = (1 / 2 : ℚ) by norm_num [bit]]
    ring


private theorem div_two_budget {s : Finset ℕ} (hs : budget s) :
    budget (shift s) :=
  shift_budget fun q hq => (hs q hq).2.trans (by omega)

private theorem add_one_then_halve {s : Finset ℕ} {n : ℕ}
    (hs : budget s) (hpos : 0 < setValue s) (hlt : bit n < setValue s)
    (hsmall : setValue s + bit n < 1) :
    ∃ t : Finset ℕ, budget t ∧ setValue t = (setValue s + bit n) / 2 := by
  have hsne := nonempty_from_positive hpos
  let p := s.min' hsne
  have hp : p ∈ s := Finset.min'_mem _ _
  have hmin : ∀ q ∈ s, p ≤ q := fun q hq => Finset.min'_le s q hq
  have htail := value_lt_set_tail hmin
  have hpn : p ≤ n := by
    by_contra! hnp
    have hm : bit p ≤ bit (n + 1) := bit_mono (by omega)
    linarith [bit_succ n]
  obtain ⟨t, _, ht, hbound⟩ :=
    add_later_bit_then_halve (hs p hp).1 hpn hmin (hs p hp).2 htail hsmall
  exact ⟨shift t, shift_budget hbound, by rw [value_shift, ht]⟩

private theorem small_pair_then_halve {s t : Finset ℕ} (hs : s.card ≤ 2) (ht : t.card ≤ 2)
    (hsmall : setValue s + setValue t < 1) :
    ∃ r : Finset ℕ, budget r ∧ setValue r = (setValue s + setValue t) / 2 := by
  obtain ⟨u, huv, hcount⟩ := add_bits hsmall
  have hcu := total_le_of_all_prefixes hcount
  have hsmall' : setValue u < 2 * bit 1 := by
    rw [huv, show 2 * bit 1 = (1 : ℚ) by norm_num [bit]]
    exact hsmall
  refine ⟨shift u, shift_budget ?_, by rw [value_shift, huv]⟩
  intro q hq
  have hq' := all_ge_of_small hsmall' q hq
  omega

private theorem smaller_pair_after_leading_one {s t : Finset ℕ}
    (hs : budget s) (hs0 : 0 < setValue s) (ht : t.card ≤ 2) (htVal : setValue t < 1 / 2)
    (hlo : (1 / 2 : ℚ) < setValue s + setValue t) (hhi : setValue s + setValue t < 1) :
    ∃ u : Finset ℕ, budget u ∧ setValue u = (setValue s + setValue t - 1 / 2) / 2 := by
  have hsne := nonempty_from_positive hs0
  let p := s.min' hsne
  have hp : p ∈ s := Finset.min'_mem _ _
  have hmin : ∀ q ∈ s, p ≤ q := fun q hq => Finset.min'_le s q hq
  have hsTail := value_lt_set_tail hmin
  have hcs := (hs p hp).2
  obtain ⟨u, hu, hcount⟩ := add_bits hhi
  have hcu := total_le_of_all_prefixes hcount
  have h1 : 1 ∈ u := by
    by_contra h
    have hsmall : setValue u < 2 * bit 1 := by
      rw [hu, show 2 * bit 1 = (1 : ℚ) by norm_num [bit]]
      exact hhi
    have hmin2 : ∀ q ∈ u, 2 ≤ q := by
      intro q hq
      have hq1 := all_ge_of_small hsmall q hq
      have hqne : q ≠ 1 := fun heq => h (heq ▸ hq)
      omega
    have hbound := value_lt_set_tail hmin2
    rw [hu, show 2 * bit 2 = (1 / 2 : ℚ) by norm_num [bit]] at hbound
    exact (not_lt_of_ge hlo.le) hbound
  have hErase : setValue (u.erase 1) + bit 1 = setValue u :=
    Finset.sum_erase_add _ _ h1
  have hv : setValue (u.erase 1) = setValue s + setValue t - 1 / 2 := by
    rw [hu, show bit 1 = (1 / 2 : ℚ) by norm_num [bit]] at hErase
    linarith
  have hbound : setValue (u.erase 1) < 2 * bit p := by
    rw [hv]
    linarith
  refine ⟨shift (u.erase 1), shift_budget ?_, by rw [value_shift, hv]⟩
  intro q hq
  have hqmin := all_ge_of_small hbound q hq
  have hcu' : 0 < u.card := Finset.card_pos.mpr ⟨1, h1⟩
  rw [Finset.card_erase_of_mem h1]
  omega

private theorem lower_budget {x : ℚ} (hx : Fusible x) (hxlo : 3 / 2 < x) (hxhi : x < 2) :
    ∃ s : Finset ℕ, budget s ∧ setValue s = 2 - x := by
  let allowed : Set ℚ := {x | Fusible x ∧
    (3 / 2 < x → x < 2 → ∃ s : Finset ℕ, budget s ∧ setValue s = 2 - x)}
  have hzero : (0 : ℚ) ∈ allowed := ⟨fun _ hz _ => hz, by norm_num⟩
  have ordered {a b : ℚ} (ha : a ∈ allowed) (hb : b ∈ allowed) (hab : a ≤ b)
      (hd : |a - b| < 1) : (a + b + 1) / 2 ∈ allowed := by
    refine ⟨fun S hz hf => hf a (ha.1 S hz hf) b (hb.1 S hz hf) hd, ?_⟩
    intro hlo hhi
    have hdist := (abs_lt.mp hd).1
    have ha15 : a < 3 / 2 := by linarith
    have hb1 : 1 < b := by linarith
    have hb2 : b < 2 := by linarith
    have hwb : ∃ s : Finset ℕ, budget s ∧ setValue s = 2 - b := by
      by_cases hb15 : 3 / 2 < b
      · exact hb.2 hb15 hb2
      · exact deficit_budget_middle hb.1 hb1 (le_of_not_gt hb15)
    obtain ⟨s, hs, hvs⟩ := hwb
    by_cases haHigh : 1 < a
    · obtain ⟨t, hvt, hct⟩ := middle_as_set ha.1 haHigh ha15.le
      by_cases hbMid : b ≤ 3 / 2
      · obtain ⟨v, hv, hcv⟩ := middle_as_set hb.1 hb1 hbMid
        obtain ⟨u, hu, hvu⟩ := small_pair_then_halve hct hcv (by rw [hvt, hv]; linarith)
        exact ⟨u, hu, by rw [hvu, hvt, hv]; ring⟩
      obtain ⟨u, hu, hval⟩ := smaller_pair_after_leading_one hs
        (by rw [hvs]; linarith) hct (by rw [hvt]; linarith)
        (by rw [hvs, hvt]; linarith) (by rw [hvs, hvt]; linarith)
      exact ⟨u, hu, by rw [hval, hvs, hvt]; ring⟩
    rcases lt_or_eq_of_le (le_of_not_gt haHigh) with haLow | haEq
    · obtain ⟨n, hn⟩ := (fusible_below_one haLow).mp ha.1
      change a = 1 - bit n at hn
      obtain ⟨t, ht, hval⟩ := add_one_then_halve hs
        (by rw [hvs]; linarith) (by rw [hvs]; linarith)
        (by rw [hvs]; linarith)
      exact ⟨t, ht, by rw [hval, hvs, hn]; ring⟩
    · exact ⟨shift s, div_two_budget hs, by rw [value_shift, hvs, haEq]; ring⟩
  have hclosed : ∀ a ∈ allowed, ∀ b ∈ allowed, |a - b| < 1 →
      (a + b + 1) / 2 ∈ allowed := by
    intro a ha b hb hd
    rcases le_total a b with h | h
    · exact ordered ha hb h hd
    · rw [add_comm a b]
      exact ordered hb ha h (by rwa [abs_sub_comm])
  exact (hx allowed hzero hclosed).2 hxlo hxhi

/-- The lower binary deficit rule for fusible rationals above 3/2 and at most 2. -/
theorem fusible_lower_deficit {x : ℚ} (hx : Fusible x) (hlo : 3 / 2 < x) (hhi : x ≤ 2) :
    lowerDeficit (2 - x) := by
  rcases eq_or_lt_of_le hhi with rfl | hlt
  · exact Or.inl (by norm_num)
  obtain ⟨s, hs, hv⟩ := lower_budget hx hlo hlt
  have hsort := sorted_positions s
  have hnodup : (s.sort).Nodup := Finset.sort_nodup _ _
  have hsrt : (s.sort).toFinset = s := Finset.sort_toFinset _ _
  have hsum : value (s.sort) = 2 - x := by
    rw [← value_toFinset hsort, hsrt, hv]
  cases heq : s.sort with
  | nil =>
    rw [heq] at hsum
    simp [value] at hsum
    linarith
  | cons p rest =>
    have hmem {e : ℕ} (he : e ∈ p :: rest) : e ∈ s := by
      rw [← heq] at he
      exact hsrt ▸ List.mem_toFinset.mpr he
    have hlen : (p :: rest).length = s.card := by
      rw [← heq, ← List.toFinset_card_of_nodup hnodup, hsrt]
    refine Or.inr ⟨by linarith, by linarith, p, rest, ?_, ?_, ?_, ?_⟩
    · rwa [← heq]
    · exact fun e he => (hs e (hmem he)).1
    · rwa [← heq]
    · rw [hlen]
      exact (hs p (hmem List.mem_cons_self)).2

end A401905LowerRule

#print axioms A401905LowerRule.fusible_lower_deficit