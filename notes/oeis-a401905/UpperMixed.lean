import Dyadic
import UpperChain
import UpperCarry

namespace A401905UpperMixed

open A401905Prefix A401905UpperChain A401905UpperCarry A401905Dyadic

theorem prefix_at_index {positions : List ℕ} {i e : ℕ}
    (hsort : positions.Pairwise (· < ·)) (hget : positions[i]? = some e) :
    prefixCount positions.toFinset e = i := by
  induction positions generalizing i with
  | nil => simp at hget
  | cons p rest ih =>
    obtain ⟨hfirst, hrest⟩ := List.pairwise_cons.mp hsort
    cases i with
    | zero =>
      have hp : p = e := by simpa using hget
      subst e
      have hz : (p :: rest).toFinset.filter (· < p) = ∅ := by
        ext q
        constructor
        · intro hq
          have ⟨hm, hlt⟩ := Finset.mem_filter.mp hq
          rcases List.mem_cons.mp (List.mem_toFinset.mp hm) with rfl | hq'
          · omega
          · exact ((hfirst q hq').not_ge hlt.le).elim
        · simp
      unfold prefixCount
      rw [hz]
      rfl
    | succ i =>
      have hget' : rest[i]? = some e := by simpa using hget
      have hpe := hfirst e (List.mem_of_getElem? hget')
      have hnomem : p ∉ rest.toFinset := by
        intro hp
        exact lt_irrefl _ (hfirst p (List.mem_toFinset.mp hp))
      have hl := ih hrest hget'
      unfold prefixCount at hl ⊢
      rw [List.toFinset_cons, Finset.filter_insert, if_pos hpe,
        Finset.card_insert_of_notMem (fun h => hnomem (Finset.mem_filter.mp h).1), hl]

theorem prefix_after_index {positions : List ℕ} {i e cutoff : ℕ}
    (hsort : positions.Pairwise (· < ·)) (hget : positions[i]? = some e)
    (he : e < cutoff) : i + 1 ≤ prefixCount positions.toFinset cutoff := by
  have hmem := List.mem_toFinset.mpr (List.mem_of_getElem? hget)
  have hsub : positions.toFinset.filter (· < e) ⊂ positions.toFinset.filter (· < cutoff) := by
    apply lt_of_le_not_ge
    · intro j hj
      have ⟨hm, hj'⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨hm, hj'.trans he⟩
    · intro hrev
      have hh := hrev (Finset.mem_filter.mpr ⟨hmem, he⟩)
      exact lt_irrefl _ (Finset.mem_filter.mp hh).2
  have hlt := Finset.card_lt_card hsub
  change prefixCount positions.toFinset e < prefixCount positions.toFinset cutoff at hlt
  rw [prefix_at_index hsort hget] at hlt
  exact hlt

theorem delayed_from_prefix_counts {orig shifted : List ℕ} {extra delta : ℕ}
    (hshift : shifted.Pairwise (· < ·))
    (hcount : ∀ i e : ℕ, 2 ≤ i → orig[i - 1]? = some e →
      prefixCount shifted.toFinset (e + delta) ≤ i - 1 + extra) :
    bits_delayed orig shifted extra delta := by
  intro i k e f hi hik he hf
  by_contra! h
  have hr := prefix_after_index hshift hf h
  have hl := hcount i e hi he
  omega

private def shifted (s : Finset ℕ) : Finset ℕ :=
  s.map ⟨Nat.succ, fun _ _ h => Nat.succ.inj h⟩

private theorem map_sort_toFinset (s : Finset ℕ) :
    ((s.sort).map Nat.succ).toFinset = shifted s := by
  ext e
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    refine Finset.mem_map.mpr ⟨i, ?_, rfl⟩
    simpa only [Finset.sort_toFinset] using List.mem_toFinset.mpr hi
  · intro h
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp h
    apply List.mem_toFinset.mpr
    refine List.mem_map.mpr ⟨i, ?_, rfl⟩
    apply List.mem_toFinset.mp
    rwa [Finset.sort_toFinset]

theorem prefix_shifted_sort (s : Finset ℕ) (cutoff : ℕ) :
    prefixCount ((s.sort).map Nat.succ).toFinset (cutoff + 1) = prefixCount s cutoff := by
  rw [map_sort_toFinset]
  have hfilter : (shifted s).filter (· < cutoff + 1) = shifted (s.filter (· < cutoff)) := by
    ext e
    constructor
    · intro he
      obtain ⟨hm, hlt⟩ := Finset.mem_filter.mp he
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hm
      refine Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, ?_⟩, rfl⟩
      change i + 1 < cutoff + 1 at hlt
      omega
    · intro he
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp he
      obtain ⟨hi, hlt⟩ := Finset.mem_filter.mp hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨i, hi, rfl⟩, ?_⟩
      change i + 1 < cutoff + 1
      omega
  unfold prefixCount
  rw [hfilter]
  exact Finset.card_map _

theorem sorted_set (s : Finset ℕ) : (s.sort).Pairwise (· < ·) := by
  have hle : (s.sort).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hn : (s.sort).Nodup := Finset.sort_nodup _ _
  exact (List.pairwise_and_iff.mpr ⟨hle, hn⟩).imp fun h => lt_of_le_of_ne h.1 h.2

theorem set_value_lt_tail {s : Finset ℕ} {p : ℕ}
    (hmin : ∀ e ∈ s, p ≤ e) : setValue s < 2 * bit p := by
  rw [← Finset.sort_toFinset s (· ≤ ·), value_toFinset (sorted_set s)]
  refine value_lt_tail (sorted_set s) fun e he => hmin e ?_
  simpa only [Finset.sort_toFinset] using List.mem_toFinset.mpr he

theorem min_of_set_value_lt {s : Finset ℕ} {p : ℕ} (hv : setValue s < 2 * bit p) :
    ∀ e ∈ s, p ≤ e := by
  intro e he
  by_contra! h
  have hle : bit e ≤ setValue s :=
    Finset.single_le_sum (f := bit) (fun q _ => (bit_pos q).le) he
  have hb : bit p ≤ bit (e + 1) := bit_mono (by omega)
  linarith [bit_succ e]

theorem one_in_sum {s : Finset ℕ}
    (hlo : (1 / 2 : ℚ) < setValue s) (hhi : setValue s < 1) : 1 ∈ s := by
  by_contra hn
  have hsmall : setValue s < 2 * bit 1 := by
    rw [show 2 * bit 1 = (1 : ℚ) by norm_num [bit]]
    exact hhi
  have hmin : ∀ e ∈ s, 2 ≤ e := by
    intro e he
    have hp := min_of_set_value_lt hsmall e he
    have hne : e ≠ 1 := fun heq => hn (heq ▸ he)
    omega
  have h := set_value_lt_tail hmin
  rw [show 2 * bit 2 = (1 / 2 : ℚ) by norm_num [bit]] at h
  exact (not_lt_of_ge hlo.le) h

theorem list_min {p : ℕ} {tail : List ℕ} (hsort : (p :: tail).Pairwise (· < ·)) :
    ∀ e ∈ p :: tail, p ≤ e := by
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · rfl
  · exact ((List.pairwise_cons.mp hsort).1 _ he).le

theorem value_shifted_sort (s : Finset ℕ) :
    value ((s.sort).map Nat.succ) = setValue s / 2 := by
  have h : value ((s.sort).map Nat.succ) = value (s.sort) / 2 := bitValue_shift _
  have hs : value (s.sort) = setValue s := by
    rw [← value_toFinset (sorted_set s), Finset.sort_toFinset]
  rw [h, hs]


/-- The mixed fusion rule when both deficits lie strictly below one half. -/
theorem upper_mixed_small {u C : ℚ}
    (hu : upperDeficit u) (huSmall : u < 1 / 2) (hC : lowerDeficit C)
    (hlarge : (1 / 2 : ℚ) < u + C) :
    upperDeficit ((u + C - 1 / 2) / 2) := by
  have hCSmall : C < 1 / 2 := by
    rcases hC with rfl | ⟨_, h, _⟩
    · norm_num
    · exact h
  have huPos : 0 < u := by linarith
  have hCPos : 0 < C := by linarith
  rcases hu with rfl | ⟨_, _, p, ps, hpu, hppos, hvu, hcap⟩
  · linarith
  rcases hC with rfl | ⟨_, _, q, qs, hqC, hqpos, hvC, hqcap⟩
  · linarith
  let U := p :: ps
  let D := q :: qs
  change U.Pairwise (· < ·) at hpu
  change D.Pairwise (· < ·) at hqC
  change value U = u at hvu
  change value D = C at hvC
  change D.length ≤ q + 2 at hqcap
  have hU2 : ∀ e ∈ U, 2 ≤ e :=
    mem_value_lt_half hpu hppos (by rwa [hvu])
  have hD2 : ∀ e ∈ D, 2 ≤ e :=
    mem_value_lt_half hqC hqpos (by rwa [hvC])
  have hp : 2 ≤ p := hU2 p List.mem_cons_self
  have hq : 2 ≤ q := hD2 q List.mem_cons_self
  have htailU : u < 2 * bit p := hvu ▸ value_lt_tail hpu (list_min hpu)
  have htailC : C < 2 * bit q := hvC ▸ value_lt_tail hqC (list_min hqC)
  have hUval : setValue U.toFinset = u := (value_toFinset hpu).trans hvu
  have hDval : setValue D.toFinset = C := (value_toFinset hqC).trans hvC
  have hUc : U.toFinset.card = U.length :=
    List.toFinset_card_of_nodup (hpu.imp fun h => ne_of_lt h)
  have hDc : D.toFinset.card = D.length :=
    List.toFinset_card_of_nodup (hqC.imp fun h => ne_of_lt h)
  obtain ⟨sum, hsum, _, hsave⟩ := add_bits_with_prefix_saving
    (s := U.toFinset) (t := D.toFinset) (by rw [hUval, hDval]; linarith)
  have hsumVal : setValue sum = u + C := by rwa [hUval, hDval] at hsum
  have h1 : 1 ∈ sum := one_in_sum (by rwa [hsumVal]) (by rw [hsumVal]; linarith)
  have hsave' (cutoff : ℕ) (hc : 2 < cutoff) :
      prefixCount sum cutoff + 1 ≤ prefixCount U.toFinset cutoff + D.length := by
    rw [← hDc]
    exact hsave 2 cutoff hc
      (fun e he => hU2 e (List.mem_toFinset.mp he))
      (fun e he => hD2 e (List.mem_toFinset.mp he)) ⟨1, h1, by decide⟩
  have hTotal : sum.card + 1 ≤ U.length + D.length := by
    rw [← hUc]
    exact card_saving_from_prefixes hsave'
  let residue := sum.erase 1
  let newPositions := residue.sort.map Nat.succ
  have hres : setValue residue = u + C - 1 / 2 := by
    have h := Finset.sum_erase_add sum bit h1
    change setValue residue + bit 1 = setValue sum at h
    rw [hsumVal, show bit 1 = (1 / 2 : ℚ) by norm_num [bit]] at h
    linarith
  have hnewVal : value newPositions = (u + C - 1 / 2) / 2 := by
    rw [show value newPositions = setValue residue / 2 from value_shifted_sort residue, hres]
  have hnewSort : newPositions.Pairwise (· < ·) :=
    List.pairwise_map.mpr ((sorted_set residue).imp fun h => Nat.succ_lt_succ h)
  have hnewPos : ∀ e ∈ newPositions, 0 < e := by
    intro e he
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
    exact Nat.succ_pos _
  let extra := D.length - 2
  have hnewLen : newPositions.length ≤ U.length + extra := by
    change (residue.sort.map Nat.succ).length ≤ _
    rw [List.length_map, Finset.length_sort]
    change (sum.erase 1).card ≤ _
    rw [Finset.card_erase_of_mem h1]
    omega
  have hdelay : bits_delayed U newPositions extra 1 := by
    apply delayed_from_prefix_counts hnewSort
    intro i e hi hget
    have hE2 : 2 ≤ e := hU2 e (List.mem_of_getElem? hget)
    have hprefix := prefix_at_index hpu hget
    have hCut : 2 < e := by
      by_contra! h
      have heq : e = 2 := by omega
      subst e
      have hz : U.toFinset.filter (· < 2) = ∅ := by
        ext x
        constructor
        · intro hx
          obtain ⟨hm, hlt⟩ := Finset.mem_filter.mp hx
          exact (not_lt_of_ge (hU2 x (List.mem_toFinset.mp hm)) hlt).elim
        · simp
      unfold prefixCount at hprefix
      rw [hz, Finset.card_empty] at hprefix
      omega
    have hclear := prefix_erase_one h1 (by omega : 1 < e)
    have hsaveAt := hsave' e hCut
    rw [hprefix] at hsaveAt
    change prefixCount ((residue.sort).map Nat.succ).toFinset (e + 1) ≤ _
    rw [prefix_shifted_sort]
    change prefixCount (sum.erase 1) e ≤ _
    omega
  have hx : 0 < value newPositions := by rw [hnewVal]; linarith
  have hxU : value newPositions < bit p := by rw [hnewVal]; linarith
  have hxD : value newPositions < bit q := by rw [hnewVal]; linarith
  cases hnew : newPositions with
  | nil =>
    rw [hnew] at hx
    simp [value] at hx
  | cons r rs =>
    have hrBit : bit r ≤ value newPositions := by
      have hrMem : r ∈ newPositions.toFinset := List.mem_toFinset.mpr (hnew ▸ List.mem_cons_self)
      have hh := Finset.single_le_sum (f := bit) (fun e _ => (bit_pos e).le) hrMem
      rwa [← show setValue newPositions.toFinset = value newPositions from
        value_toFinset hnewSort]
    have hpr : p + 1 ≤ r := by
      by_contra! hn
      have hb : bit p ≤ bit r := bit_mono (by omega)
      linarith
    have hqr : q + 1 ≤ r := by
      by_contra! hn
      have hb : bit q ≤ bit r := bit_mono (by omega)
      linarith
    let shiftAmount := r - p
    have hshiftEq : p + shiftAmount = r := by dsimp [shiftAmount]; omega
    have hshiftPos : 1 ≤ shiftAmount := by dsimp [shiftAmount]; omega
    have hgap : extra ≤ shiftAmount + 1 := by
      by_cases hq2 : q = 2
      · dsimp [extra]
        omega
      have hq3 : 3 ≤ q := by omega
      have hC14 : C < 1 / 4 := by
        have hb : bit q ≤ bit 3 := bit_mono hq3
        rw [show bit 3 = (1 / 8 : ℚ) by norm_num [bit]] at hb
        linarith
      have hp2 : p = 2 := by
        by_contra h
        have hb : bit p ≤ bit 3 := bit_mono (by omega)
        rw [show bit 3 = (1 / 8 : ℚ) by norm_num [bit]] at hb
        linarith
      dsimp [extra, shiftAmount]
      omega
    have hstart : extra ≤ shiftAmount * (shiftAmount + 1) := by
      apply hgap.trans
      have h := Nat.mul_le_mul_right (shiftAmount + 1) hshiftPos
      simpa using h
    have hmin : ∀ e ∈ newPositions, p + shiftAmount ≤ e := by
      rw [hshiftEq, hnew]
      apply list_min
      rwa [← hnew]
    have hacc : accepts newPositions (p + shiftAmount) :=
      acceptance_of_insertion hpu (list_min hpu) hnewSort hmin hnewLen hdelay
        hstart hgap hcap
    rw [hshiftEq, hnew] at hacc
    refine Or.inr ⟨by linarith, by linarith, r, rs, ?_, ?_, ?_, hacc⟩
    · rwa [← hnew]
    · rwa [← hnew]
    · rwa [← hnew]


/-- The mixed fusion rule covers every admissible upper deficit up to one half
when the smaller input has a deficit below one half. -/
theorem upper_mixed_of_lower_deficit {u C : ℚ}
    (hu : upperDeficit u) (hC : lowerDeficit C)
    (hlarge : (1 / 2 : ℚ) < u + C) :
    upperDeficit ((u + C - 1 / 2) / 2) := by
  by_cases hsmall : u < 1 / 2
  · exact upper_mixed_small hu hsmall hC hlarge
  have hupper : u ≤ 1 / 2 := by
    rcases hu with rfl | ⟨_, hub, _⟩
    · norm_num
    · exact hub
  have heq : u = 1 / 2 := le_antisymm hupper (le_of_not_gt hsmall)
  subst u
  rw [show ((1 / 2 : ℚ) + C - 1 / 2) / 2 = C / 2 by ring]
  rcases hC with rfl | ⟨hpos, hlt, p, ps, hsorted, hpositions, hval, hlen⟩
  · norm_num at hlarge
  let shifted := (p :: ps).map Nat.succ
  have hsort : shifted.Pairwise (· < ·) :=
    List.pairwise_map.mpr (hsorted.imp fun h => Nat.succ_lt_succ h)
  have hlead : ∀ e ∈ shifted, p + 1 ≤ e := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
    exact Nat.succ_le_succ (list_min hsorted i hi)
  have hvalues : value shifted = C / 2 := by
    have hv : value shifted = value (p :: ps) / 2 := bitValue_shift _
    rwa [hval] at hv
  have hacc : accepts shifted (p + 1) := by
    apply enough_room_for_short_list hsort hlead
    have hsz := hlen
    have hmul := Nat.mul_le_mul_right (p + 1 + 1) (show 1 ≤ p + 1 by omega)
    change ((p :: ps).map Nat.succ).length ≤ _
    rw [List.length_map]
    omega
  exact Or.inr ⟨by linarith, by linarith, p + 1, ps.map Nat.succ,
    hsort, fun e he => lt_of_lt_of_le (by omega) (hlead e he), hvalues, hacc⟩

end A401905UpperMixed

#print axioms A401905UpperMixed.delayed_from_prefix_counts

#print axioms A401905UpperMixed.upper_mixed_small
#print axioms A401905UpperMixed.upper_mixed_of_lower_deficit
