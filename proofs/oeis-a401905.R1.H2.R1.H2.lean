import OMAReductions.R_oeis_a401905_R1_H2_R1

namespace A401905Prefix

def bit (e : ℕ) : ℚ := 1 / 2 ^ e

def value (positions : List ℕ) : ℚ := (positions.map bit).sum

theorem bit_pos (e : ℕ) : 0 < bit e := by
  unfold bit
  positivity

theorem bit_mono {e f : ℕ} (h : e ≤ f) : bit f ≤ bit e :=
  one_div_pow_le_one_div_pow_of_le (by norm_num : (1 : ℚ) ≤ 2) h

theorem bit_succ (e : ℕ) : 2 * bit (e + 1) = bit e := by
  unfold bit
  rw [pow_succ]
  field_simp

/-- A finite list of distinct bits at positions at least k has value
strictly below the sum of the full infinite tail. -/
theorem value_lt_tail {positions : List ℕ} {k : ℕ}
    (hsort : positions.Pairwise (· < ·)) (hmin : ∀ e ∈ positions, k ≤ e) :
    value positions < 2 * bit k := by
  induction positions generalizing k with
  | nil =>
    change 0 < 2 * bit k
    linarith [bit_pos k]
  | cons e rest ih =>
    obtain ⟨hfirst, hrest⟩ := List.pairwise_cons.mp hsort
    have htail := ih (k := e + 1) hrest fun f hf => hfirst f hf
    rw [bit_succ] at htail
    have hek := bit_mono (hmin e List.mem_cons_self)
    change bit e + value rest < 2 * bit k
    linarith

/-- Being close enough to the full binary tail forces all its first n bits. -/
theorem prefix_of_large_value {positions : List ℕ} {k n : ℕ}
    (hsort : positions.Pairwise (· < ·)) (hmin : ∀ e ∈ positions, k ≤ e)
    (hlarge : 2 * bit k - 2 * bit (k + n) < value positions) :
    List.range' k n <+: positions := by
  induction n generalizing k positions with
  | zero => simp
  | succ n ih =>
    have hsmall : 2 * bit (k + (n + 1)) ≤ bit k := by
      rw [Nat.add_succ, bit_succ]
      exact bit_mono (by omega)
    have habove : bit k < value positions := by linarith
    cases positions with
    | nil =>
      change bit k < 0 at habove
      exact (not_lt_of_ge (bit_pos k).le habove).elim
    | cons first rest =>
      have heq : first = k := by
        have hfirst := hmin first List.mem_cons_self
        by_contra hne
        have ht := value_lt_tail (k := k + 1) hsort (by
          intro e he
          rcases List.mem_cons.mp he with rfl | he
          · omega
          · have hle := (List.pairwise_cons.mp hsort).1 e he
            omega)
        rw [bit_succ] at ht
        exact (not_lt_of_ge ht.le habove)
      subst first
      obtain ⟨hfirst, hrest⟩ := List.pairwise_cons.mp hsort
      change 2 * bit k - 2 * bit (k + (n + 1)) < bit k + value rest at hlarge
      have hl : 2 * bit (k + 1) - 2 * bit (k + 1 + n) < value rest := by
        rw [bit_succ, show k + 1 + n = k + (n + 1) by omega]
        linarith
      rw [List.range'_succ]
      obtain ⟨suffix, hsuffix⟩ := ih hrest (fun e he => hfirst e he) hl
      exact ⟨suffix, congrArg (List.cons k) hsuffix⟩

def capacityIndex (positions : List ℕ) (leading : ℕ) : ℕ → Option ℕ
  | 0 => some 2
  | i + 1 => do
    let index ← capacityIndex positions leading i
    let position ← positions[index - 1]?
    pure (position + 3 + 2 * i - leading)

def upperDeficit (u : ℚ) : Prop :=
  u = 0 ∨ 0 < u ∧ u ≤ 1 / 2 ∧ ∃ p rest,
    let positions := p :: rest
    positions.Pairwise (· < ·) ∧ (∀ e ∈ positions, 0 < e) ∧ value positions = u ∧
      ∀ j, capacityIndex positions p p = some j → positions.length ≤ j + 1

/-- The lower deficit is too small to make a permissible upper deficit
reach the forbidden interval. This covers leading positions at least 13,
and the zero lower deficit. -/
theorem excludes_small_lower_deficit {A u : ℚ} (ha0 : 0 ≤ A) (ha : A ≤ bit 12)
    (hu : upperDeficit u) (hl : 1 / 2 - bit 50 < A + u)
    (hr : A + u < 1 / 2) : False := by
  have hleft : 2 * bit 2 - 2 * bit (2 + 10) < u := by
    norm_num [bit] at ha hl ⊢
    linarith
  have hu2 : u < 1 / 2 := by linarith
  rcases hu with rfl | ⟨_, _, p, rest, hsort, hpos, hval, hcapacity⟩
  · norm_num [bit] at hleft
  have hnotone : p ≠ 1 := by
    intro heq
    subst p
    have hnonneg : 0 ≤ value rest := by
      unfold value
      exact List.sum_nonneg (by
        intro x hx
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
        exact (bit_pos e).le)
    change bit 1 + value rest = u at hval
    norm_num [bit] at hval
    linarith
  have hp : 2 ≤ p := by
    have hp := hpos p List.mem_cons_self
    omega
  have hmin : ∀ e ∈ p :: rest, 2 ≤ e := by
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact hp
    · exact hp.trans ((List.pairwise_cons.mp hsort).1 e he).le
  rw [← hval] at hleft
  have hprefix := prefix_of_large_value hsort hmin hleft
  obtain ⟨tail, htail⟩ := hprefix
  have hlist : p :: rest = 2 :: 3 :: 4 :: 5 :: 6 :: 7 :: 8 :: 9 :: 10 :: 11 :: tail := by
    exact htail.symm
  have hp2 : p = 2 := (List.cons.inj hlist).1
  have hcap : capacityIndex (p :: rest) p p = some 8 := by
    rw [hlist, hp2]
    rfl
  have hlength := hcapacity 8 hcap
  rw [hlist] at hlength
  simp only [List.length_cons] at hlength
  omega

/-- The value of a finite set of binary positions. -/
def setValue (positions : Finset ℕ) : ℚ :=
  ∑ e ∈ positions, bit e

def prefixCount (positions : Finset ℕ) (cutoff : ℕ) : ℕ :=
  (positions.filter (· < cutoff)).card

theorem setValue_nonneg (positions : Finset ℕ) : 0 ≤ setValue positions :=
  Finset.sum_nonneg fun e _ => (bit_pos e).le

/-- Adding one bit and propagating carries increases each prefix count
by at most one. The bound below one keeps all bit positions positive. -/
theorem add_bit {positions : Finset ℕ} {e : ℕ}
    (hsmall : setValue positions + bit e < 1) :
    ∃ result : Finset ℕ, setValue result = setValue positions + bit e ∧
      ∀ cutoff, prefixCount result cutoff ≤ prefixCount positions cutoff + 1 := by
  induction e generalizing positions with
  | zero =>
    have hnonneg := setValue_nonneg positions
    norm_num [bit] at hsmall
    linarith
  | succ e ih =>
    by_cases he : e + 1 ∈ positions
    · have herase : setValue (positions.erase (e + 1)) + bit (e + 1) =
          setValue positions :=
        Finset.sum_erase_add _ _ he
      have hvalue : setValue (positions.erase (e + 1)) + bit e =
          setValue positions + bit (e + 1) := by
        linarith [bit_succ e]
      obtain ⟨result, hsum, hcount⟩ := ih (hvalue ▸ hsmall)
      refine ⟨result, hsum.trans hvalue, ?_⟩
      intro cutoff
      have hmono : prefixCount (positions.erase (e + 1)) cutoff ≤
          prefixCount positions cutoff :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))
      have hstep := hcount cutoff
      omega
    · refine ⟨insert (e + 1) positions, ?_, ?_⟩
      · simp [setValue, Finset.sum_insert he, add_comm]
      · intro cutoff
        unfold prefixCount
        rw [Finset.filter_insert]
        split
        · exact Finset.card_insert_le _ _
        · omega

/-- A finite addition increases every prefix population by at most the
number of bits in the addend. -/
theorem add_bits {positions addend : Finset ℕ}
    (hsmall : setValue positions + setValue addend < 1) :
    ∃ result : Finset ℕ, setValue result = setValue positions + setValue addend ∧
      ∀ cutoff, prefixCount result cutoff ≤ prefixCount positions cutoff + addend.card := by
  induction addend using Finset.induction_on with
  | empty =>
    exact ⟨positions, by simp [setValue], by simp⟩
  | insert e rest he ih =>
    have hinsert : setValue (insert e rest) = bit e + setValue rest := by
      simp [setValue, Finset.sum_insert he]
    rw [hinsert] at hsmall
    obtain ⟨middle, hmiddle, hcount⟩ := ih (by linarith [bit_pos e])
    obtain ⟨result, hresult, hresultCount⟩ := add_bit (positions := middle) (e := e)
      (by rw [hmiddle]; linarith)
    refine ⟨result, ?_, ?_⟩
    · rw [hresult, hmiddle, hinsert]
      ring
    · intro cutoff
      have ha := hresultCount cutoff
      have hb := hcount cutoff
      rw [Finset.card_insert_of_notMem he]
      omega


theorem value_toFinset {positions : List ℕ} (hsort : positions.Pairwise (· < ·)) :
    setValue positions.toFinset = value positions :=
  List.sum_toFinset bit (hsort.imp fun h => ne_of_lt h)

/-- Every position in the forced prefix contributes to its population. -/
theorem many_initial_bits {positions : Finset ℕ} {k n cutoff : ℕ}
    (hmin : ∀ e ∈ positions, k ≤ e)
    (hlarge : 2 * bit k - 2 * bit (k + n) < setValue positions)
    (hcutoff : cutoff ≤ k + n) : cutoff - k ≤ prefixCount positions cutoff := by
  let sorted := positions.sort
  have hlt : sorted.Pairwise (· < ·) := by
    have hle : sorted.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
    have hne : sorted.Nodup := Finset.sort_nodup _ _
    exact (List.pairwise_and_iff.mpr ⟨hle, hne⟩).imp fun h =>
      lt_of_le_of_ne h.1 h.2
  have hset : sorted.toFinset = positions := Finset.sort_toFinset _ _
  have hlistMin : ∀ e ∈ sorted, k ≤ e := by
    intro e he
    exact hmin e (hset ▸ List.mem_toFinset.mpr he)
  have hlistLarge : 2 * bit k - 2 * bit (k + n) < value sorted := by
    rw [← value_toFinset hlt, hset]
    exact hlarge
  obtain ⟨tail, htail⟩ := prefix_of_large_value hlt hlistMin hlistLarge
  have hsubset : Finset.Ico k cutoff ⊆ positions.filter (· < cutoff) := by
    intro e he
    obtain ⟨hek, hec⟩ := Finset.mem_Ico.mp he
    have hel : e ∈ List.range' k n := List.mem_range'_1.mpr ⟨hek, hec.trans_le hcutoff⟩
    have hem : e ∈ sorted := htail ▸ List.mem_append_left tail hel
    exact Finset.mem_filter.mpr ⟨hset ▸ List.mem_toFinset.mpr hem, hec⟩
  simpa [prefixCount, Nat.card_Ico] using Finset.card_le_card hsubset

/-- When a sum is in the proposed gap, any addend can account for at most
its own number of bits in the long initial run of ones. -/
theorem many_bits_after_add {A u : List ℕ}
    (hA : A.Pairwise (· < ·)) (hu : u.Pairwise (· < ·))
    (hlarge : 1 / 2 - bit 50 < value A + value u) (hsmall : value A + value u < 1 / 2)
    {cutoff : ℕ} (hc : cutoff ≤ 51) : cutoff - 2 ≤ prefixCount u.toFinset cutoff + A.length := by
  have hsum : setValue u.toFinset + setValue A.toFinset < 1 := by
    rw [value_toFinset hu, value_toFinset hA]
    linarith
  obtain ⟨result, hval, hcount⟩ := add_bits hsum
  rw [value_toFinset hu, value_toFinset hA, add_comm] at hval
  have hmin : ∀ e ∈ result, 2 ≤ e := by
    intro e he
    have hbit : bit e ≤ setValue result :=
      Finset.single_le_sum (f := bit) (fun j _ => (bit_pos j).le) he
    by_contra! h
    have hmono : bit 1 ≤ bit e := bit_mono (by omega)
    have hge : (1 / 2 : ℚ) ≤ setValue result := by
      rw [show (1 / 2 : ℚ) = bit 1 by norm_num [bit]]
      exact hmono.trans hbit
    rw [hval] at hge
    exact (not_le_of_gt hsmall) hge
  have hnear : 2 * bit 2 - 2 * bit (2 + 49) < setValue result := by
    rw [hval]
    norm_num [bit] at hlarge ⊢
    exact hlarge
  have hlow := many_initial_bits hmin hnear hc
  have hup := hcount cutoff
  rw [List.toFinset_card_of_nodup (hA.imp fun h => ne_of_lt h)] at hup
  omega


theorem mem_value_lt_half {positions : List ℕ} (hsort : positions.Pairwise (· < ·))
    (hpos : ∀ e ∈ positions, 0 < e) (hsmall : value positions < 1 / 2) :
    ∀ e ∈ positions, 2 ≤ e := by
  intro e he
  have hsum : bit e ≤ setValue positions.toFinset :=
    Finset.single_le_sum (f := bit) (fun j _ => (bit_pos j).le) (List.mem_toFinset.mpr he)
  rw [value_toFinset hsort] at hsum
  by_contra! h
  have he1 : e = 1 := by have hm := hpos e he; omega
  subst e
  exact (not_le_of_gt hsmall) (by simpa [bit] using hsum)

theorem short_capacity_of_dense_prefix {p : ℕ} {rest : List ℕ}
    (hsort : (p :: rest).Pairwise (· < ·)) (hpos : ∀ e ∈ p :: rest, 0 < e)
    (hlarge : (15 / 32 : ℚ) < value (p :: rest)) (hsmall : value (p :: rest) < 1 / 2)
    (hcapacity : ∀ j, capacityIndex (p :: rest) p p = some j → (p :: rest).length ≤ j + 1) :
    (p :: rest).length ≤ 9 := by
  have hnear : 2 * bit 2 - 2 * bit (2 + 4) < value (p :: rest) := by
    norm_num [bit]
    exact hlarge
  obtain ⟨tail, htail⟩ := prefix_of_large_value hsort
    (mem_value_lt_half hsort hpos hsmall) hnear
  have hlist : p :: rest = 2 :: 3 :: 4 :: 5 :: tail := htail.symm
  have hp : p = 2 := (List.cons.inj hlist).1
  exact hcapacity 8 (by rw [hlist, hp]; rfl)

theorem excludes_late_leading_position {p : ℕ} {rest : List ℕ} {u : ℚ}
    (hp : 7 ≤ p) (hAsort : (p :: rest).Pairwise (· < ·))
    (hAcap : (p :: rest).length ≤ p + 2)
    (hu : upperDeficit u)
    (hlarge : 1 / 2 - bit 50 < value (p :: rest) + u)
    (hsmall : value (p :: rest) + u < 1 / 2) : False := by
  have hmin : ∀ e ∈ p :: rest, p ≤ e := by
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · rfl
    · exact ((List.pairwise_cons.mp hAsort).1 _ he).le
  have hAtail := value_lt_tail hAsort hmin
  have hA0 : 0 ≤ value (p :: rest) := by rw [← value_toFinset hAsort]; exact setValue_nonneg _
  by_cases hbig : 13 ≤ p
  · have hA : value (p :: rest) ≤ bit 12 := by
      have hbit : bit p ≤ bit 13 := bit_mono hbig
      have hshift : 2 * bit 13 = bit 12 := bit_succ 12
      linarith
    exact excludes_small_lower_deficit hA0 hA hu hlarge hsmall
  have huv : (15 / 32 : ℚ) < u := by
    have hbit : bit p ≤ bit 7 := bit_mono hp
    norm_num [bit] at hbit hAtail hlarge
    linarith
  have hus : u < 1 / 2 := by linarith
  rcases hu with rfl | ⟨_, _, q, tail, hsort, hpos, hval, hcap⟩
  · norm_num at huv
  rw [← hval] at huv hus hlarge hsmall
  have hlen := short_capacity_of_dense_prefix hsort hpos huv hus hcap
  have hbits := many_bits_after_add hAsort hsort hlarge hsmall (cutoff := 51) (by decide)
  have hcount : prefixCount (q :: tail).toFinset 51 ≤ (q :: tail).length := by
    exact (Finset.card_filter_le _ _).trans
      (List.toFinset_card_of_nodup (hsort.imp fun h => ne_of_lt h)).le
  omega


theorem filter_prefix {positions : List ℕ} (hsort : positions.Pairwise (· < ·)) (cutoff : ℕ) :
    positions.filter (fun e => decide (e < cutoff)) <+: positions := by
  induction positions with
  | nil => exact ⟨[], rfl⟩
  | cons head rest ih =>
    obtain ⟨hhead, hrest⟩ := List.pairwise_cons.mp hsort
    by_cases h : head < cutoff
    · obtain ⟨suffix, hsuffix⟩ := ih hrest
      exact ⟨suffix, by simp [h, hsuffix]⟩
    · have hnil : rest.filter (fun e => decide (e < cutoff)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro e he
        simp only [decide_eq_true_eq]
        exact fun hlt => h ((hhead e he).trans hlt)
      exact ⟨head :: rest, by simp [h, hnil]⟩

theorem position_before_cutoff {positions : List ℕ} (hsort : positions.Pairwise (· < ·))
    {i cutoff : ℕ} (hi : 0 < i) (hsize : i ≤ prefixCount positions.toFinset cutoff) :
    ∃ e, positions[i - 1]? = some e ∧ e < cutoff := by
  let kept := positions.filter (fun e => decide (e < cutoff))
  have hnd : positions.Nodup := hsort.imp fun h => ne_of_lt h
  have hcard : kept.length = prefixCount positions.toFinset cutoff := by
    rw [← List.toFinset_card_of_nodup (hnd.filter _)]
    simp [prefixCount, List.toFinset_filter]
  have hp : kept <+: positions := filter_prefix hsort cutoff
  have hik : i - 1 < kept.length := by omega
  have hip : i - 1 < positions.length := hik.trans_le hp.length_le
  refine ⟨kept[i-1], ?_, ?_⟩
  · rw [List.getElem?_eq_getElem hip]
    exact congrArg some (hp.getElem hik).symm
  · exact of_decide_eq_true (List.mem_filter.mp (List.getElem_mem hik)).2

theorem prefixCount_le_length {positions : List ℕ} (hsort : positions.Pairwise (· < ·))
    (cutoff : ℕ) : prefixCount positions.toFinset cutoff ≤ positions.length :=
  (Finset.card_filter_le _ _).trans
    (List.toFinset_card_of_nodup (hsort.imp fun h => ne_of_lt h)).le

/-- The largest possible value for this many bits places them consecutively
starting at the first allowable position. -/
theorem value_le_prefix_size {positions : List ℕ} {k : ℕ}
    (hsort : positions.Pairwise (· < ·)) (hmin : ∀ e ∈ positions, k ≤ e) :
    value positions ≤ 2 * bit k - 2 * bit (k + positions.length) := by
  induction positions generalizing k with
  | nil =>
    change 0 ≤ 2 * bit k - 2 * bit (k + 0)
    simp
  | cons e rest ih =>
    obtain ⟨hfirst, hrest⟩ := List.pairwise_cons.mp hsort
    have he := hmin e List.mem_cons_self
    have htail := ih (k := k + 1) hrest fun f hf => by
      have hlt := hfirst f hf
      omega
    rw [bit_succ] at htail
    change bit e + value rest ≤ 2 * bit k - 2 * bit (k + (rest.length + 1))
    rw [show k + (rest.length + 1) = k + 1 + rest.length by omega]
    linarith [bit_mono he]

theorem head_is_two {q : ℕ} {tail : List ℕ}
    (hsort : (q :: tail).Pairwise (· < ·)) (hpos : ∀ e ∈ q :: tail, 0 < e)
    (hlo : (1 / 4 : ℚ) < value (q :: tail)) (hhi : value (q :: tail) < 1 / 2) : q = 2 := by
  have hq := mem_value_lt_half hsort hpos hhi q List.mem_cons_self
  by_contra hneq
  have hmin : ∀ e ∈ q :: tail, 3 ≤ e := by
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · omega
    · have hlt := (List.pairwise_cons.mp hsort).1 e he
      omega
  have hlt := value_lt_tail hsort hmin
  norm_num [bit] at hlt
  linarith

theorem excludes_middle_leading_position {p : ℕ} {rest : List ℕ} {u : ℚ}
    (hp3 : 3 ≤ p) (hp6 : p ≤ 6) (hAsort : (p :: rest).Pairwise (· < ·))
    (hAcap : (p :: rest).length ≤ p + 2)
    (hu : upperDeficit u) (hlarge : 1 / 2 - bit 50 < value (p :: rest) + u)
    (hsmall : value (p :: rest) + u < 1 / 2) : False := by
  have hmin : ∀ e ∈ p :: rest, p ≤ e := by
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · rfl
    · exact ((List.pairwise_cons.mp hAsort).1 _ he).le
  have hA : value (p :: rest) ≤ (1 / 4 - 1 / 128 : ℚ) := by
    by_cases h : p = 3
    · subst p
      have hcut := value_le_prefix_size hAsort hmin
      have hlast : bit 8 ≤ bit (3 + (3 :: rest).length) := bit_mono (by omega)
      norm_num [bit] at hcut hlast
      linarith
    · have hcut := value_lt_tail hAsort hmin
      have hb : bit p ≤ bit 4 := bit_mono (by omega)
      norm_num [bit] at hcut hb
      linarith
  have hAz : 0 ≤ value (p :: rest) := by rw [← value_toFinset hAsort]; exact setValue_nonneg _
  have hu4 : (1 / 4 : ℚ) < u := by norm_num [bit] at hlarge; linarith
  have hus : u < 1 / 2 := by linarith
  rcases hu with rfl | ⟨_, _, q, tail, hsort, hpos, hval, hcap⟩
  · norm_num at hu4
  rw [← hval] at hu4 hus hlarge hsmall
  have hq : q = 2 := head_is_two hsort hpos hu4 hus
  subst q
  have hbefore {i : ℕ} (hi : 0 < i) (hi41 : i ≤ 41) :
      ∃ e, (2 :: tail)[i - 1]? = some e ∧ e < i + 10 := by
    apply position_before_cutoff hsort hi
    have hb := many_bits_after_add hAsort hsort hlarge hsmall
      (cutoff := i + 10) (by omega)
    omega
  obtain ⟨e₂, he₂, h₂⟩ := hbefore (i := 2) (by decide) (by decide)
  obtain ⟨e, he, hₑ⟩ := hbefore (i := e₂ + 1) (by omega) (by omega)
  have hfirst : capacityIndex (2 :: tail) 2 1 = some (e₂ + 1) := by
    change (do
      let position ← (2 :: tail)[2 - 1]?
      pure (position + 3 + 2 * 0 - 2)) = some (e₂ + 1)
    rw [he₂]
    change some (e₂ + 3 + 2 * 0 - 2) = some (e₂ + 1)
    congr 1
  have hcapacity : capacityIndex (2 :: tail) 2 2 = some (e + 3) := by
    rw [capacityIndex, hfirst]
    change (do
      let position ← (2 :: tail)[e₂ + 1 - 1]?
      pure (position + 3 + 2 * 1 - 2)) = some (e + 3)
    rw [he]
    change some (e + 3 + 2 * 1 - 2) = some (e + 3)
    congr 1
  have hlen := hcap _ hcapacity
  have hbits := many_bits_after_add hAsort hsort hlarge hsmall (cutoff := 51) (by decide)
  have hcount := prefixCount_le_length hsort 51
  omega


theorem range_value (k n : ℕ) : value (List.range' k n) = 2 * bit k - 2 * bit (k + n) := by
  induction n generalizing k with
  | zero => simp [value]
  | succ n ih =>
    rw [List.range'_succ]
    change bit k + value (List.range' (k + 1) n) = _
    rw [ih, bit_succ, show k + 1 + n = k + (n + 1) by omega]
    ring

theorem card_gt_prefix_size {positions : Finset ℕ} {k n : ℕ}
    (hmin : ∀ e ∈ positions, k ≤ e)
    (hlarge : 2 * bit k - 2 * bit (k + n) < setValue positions) :
    n < positions.card := by
  let sorted := positions.sort
  have hle : sorted.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hd : sorted.Nodup := Finset.sort_nodup _ _
  have hlt : sorted.Pairwise (· < ·) :=
    (List.pairwise_and_iff.mpr ⟨hle, hd⟩).imp fun h => lt_of_le_of_ne h.1 h.2
  have hset : sorted.toFinset = positions := Finset.sort_toFinset _ _
  have hlistMin : ∀ e ∈ sorted, k ≤ e := by
    intro e he
    exact hmin e (hset ▸ List.mem_toFinset.mpr he)
  have hlistLarge : 2 * bit k - 2 * bit (k + n) < value sorted := by
    rw [← value_toFinset hlt, hset]
    exact hlarge
  obtain ⟨tail, htail⟩ := prefix_of_large_value hlt hlistMin hlistLarge
  have hnonempty : tail ≠ [] := by
    intro he
    rw [he, List.append_nil] at htail
    rw [← htail, range_value] at hlistLarge
    exact lt_irrefl _ hlistLarge
  have hcard : sorted.length = positions.card := by
    rw [← hset, List.toFinset_card_of_nodup hd]
  rw [← hcard, ← htail, List.length_append, List.length_range']
  cases tail with
  | nil => exact (hnonempty rfl).elim
  | cons _ _ => simp

theorem total_le_of_all_prefixes {positions result : Finset ℕ} {a : ℕ}
    (h : ∀ cutoff, prefixCount result cutoff ≤ prefixCount positions cutoff + a) :
    result.card ≤ positions.card + a := by
  let cutoff := max (result.sup id) (positions.sup id) + 1
  have hresult : result.filter (· < cutoff) = result := by
    apply Finset.filter_true_of_mem
    intro e he
    exact Nat.lt_succ_of_le ((Finset.le_sup (f := id) he).trans (le_max_left _ _))
  have hpositions : positions.filter (· < cutoff) = positions := by
    apply Finset.filter_true_of_mem
    intro e he
    exact Nat.lt_succ_of_le ((Finset.le_sup (f := id) he).trans (le_max_right _ _))
  have hbound := h cutoff
  simpa [prefixCount, hresult, hpositions] using hbound

/-- A sum strictly between a finite run of ones and its limit forces both
the run and at least one later bit. -/
theorem bit_counts_of_near_sum {A u : List ℕ} {k n : ℕ}
    (hA : A.Pairwise (· < ·)) (hu : u.Pairwise (· < ·)) (hk : 0 < k)
    (hlarge : 2 * bit k - 2 * bit (k + n) < value A + value u)
    (hsmall : value A + value u < 2 * bit k) :
    (∀ cutoff ≤ k + n, cutoff - k ≤ prefixCount u.toFinset cutoff + A.length) ∧
      n < u.length + A.length := by
  have hb : 2 * bit k ≤ 1 := by
    rw [← Nat.sub_add_cancel (show 1 ≤ k by omega), bit_succ]
    have h := bit_mono (Nat.zero_le (k - 1))
    simpa [bit] using h
  have hsum : setValue u.toFinset + setValue A.toFinset < 1 := by
    rw [value_toFinset hu, value_toFinset hA, add_comm]
    exact hsmall.trans_le hb
  obtain ⟨result, hval, hcount⟩ := add_bits hsum
  rw [value_toFinset hu, value_toFinset hA, add_comm] at hval
  have hmin : ∀ e ∈ result, k ≤ e := by
    intro e he
    have hbit : bit e ≤ setValue result :=
      Finset.single_le_sum (f := bit) (fun j _ => (bit_pos j).le) he
    by_contra! he'
    have hbound : 2 * bit k ≤ bit e := by
      rw [← Nat.sub_add_cancel (show 1 ≤ k by omega), bit_succ]
      exact bit_mono (by omega)
    rw [hval] at hbit
    exact (not_le_of_gt hsmall) (hbound.trans hbit)
  have hnear : 2 * bit k - 2 * bit (k + n) < setValue result := by rwa [hval]
  have hcardA : A.toFinset.card = A.length :=
    List.toFinset_card_of_nodup (hA.imp fun h => ne_of_lt h)
  have hcardu : u.toFinset.card = u.length :=
    List.toFinset_card_of_nodup (hu.imp fun h => ne_of_lt h)
  refine ⟨?_, ?_⟩
  · intro cutoff hcutoff
    have hlow := many_initial_bits hmin hnear hcutoff
    have hup := hcount cutoff
    rw [hcardA] at hup
    omega
  · have hlo := card_gt_prefix_size hmin hnear
    have hup := total_le_of_all_prefixes hcount
    rw [hcardA, hcardu] at hup
    omega

def indexBound (p : ℕ) : ℕ → ℕ
  | 0 => 2
  | i + 1 => indexBound p i + 8 + 2 * i - p

theorem indexBound_le {p i : ℕ} (hp3 : 3 ≤ p) (hp6 : p ≤ 6) (hi : i ≤ p) :
    indexBound p i ≤ 44 := by
  have hi6 : i ≤ 6 := hi.trans hp6
  interval_cases p <;> interval_cases i <;> decide

theorem capacity_bounded {p : ℕ} {rest : List ℕ}
    (hp3 : 3 ≤ p) (hp6 : p ≤ 6) (hsort : (p :: rest).Pairwise (· < ·))
    (hbefore : ∀ i, 1 ≤ i → i ≤ 45 → ∃ e, (p :: rest)[i - 1]? = some e ∧ e < i + 6) :
    ∃ j, capacityIndex (p :: rest) p p = some j ∧ j ≤ 44 := by
  have hiter : ∀ i ≤ p, ∃ j, capacityIndex (p :: rest) p i = some j ∧
      2 ≤ j ∧ j ≤ indexBound p i := by
    intro i hi
    induction i with
    | zero => exact ⟨2, rfl, le_rfl, le_rfl⟩
    | succ i ih =>
      obtain ⟨j, hj, hj2, hjBound⟩ := ih (by omega)
      have hj44 := hjBound.trans (indexBound_le hp3 hp6 (by omega : i ≤ p))
      obtain ⟨e, he, heBound⟩ := hbefore j (by omega) (by omega)
      have hem : e ∈ p :: rest := List.mem_of_getElem? he
      have hep : p ≤ e := by
        rcases List.mem_cons.mp hem with rfl | hem
        · rfl
        · exact ((List.pairwise_cons.mp hsort).1 e hem).le
      refine ⟨e + 3 + 2 * i - p, ?_, by omega, ?_⟩
      · simp [capacityIndex, hj, he]
      · rw [indexBound]
        omega
  obtain ⟨j, hj, _, hjBound⟩ := hiter p le_rfl
  exact ⟨j, hj, hjBound.trans (indexBound_le hp3 hp6 le_rfl)⟩


theorem excludes_leading_two {rest : List ℕ} {u : ℚ}
    (hAsort : (2 :: rest).Pairwise (· < ·)) (hAcap : (2 :: rest).length ≤ 4)
    (hu : upperDeficit u) (hlarge : 1 / 2 - bit 50 < value (2 :: rest) + u)
    (hsmall : value (2 :: rest) + u < 1 / 2) : False := by
  obtain ⟨hhead, hrest⟩ := List.pairwise_cons.mp hAsort
  have hrestLen : rest.length ≤ 3 := by simp only [List.length_cons] at hAcap; omega
  have hRestValue := value_le_prefix_size hrest (k := 3) fun e he => hhead e he
  have hlast : bit 6 ≤ bit (3 + rest.length) := bit_mono (by omega)
  have hRestBound : value rest ≤ (7 / 32 : ℚ) := by
    norm_num [bit] at hRestValue hlast
    linarith
  have hRestNonneg : 0 ≤ value rest := by rw [← value_toFinset hrest]; exact setValue_nonneg _
  change 1 / 2 - bit 50 < bit 2 + value rest + u at hlarge
  change bit 2 + value rest + u < 1 / 2 at hsmall
  rw [show bit 2 = (1 / 4 : ℚ) by norm_num [bit]] at hlarge hsmall
  have hbig : 1 / 4 - bit 50 < value rest + u := by linarith
  have hsmall' : value rest + u < 1 / 4 := by linarith
  have hulo : (1 / 64 : ℚ) < u := by norm_num [bit] at hbig; linarith
  have huhi : u < 1 / 4 := by linarith
  rcases hu with rfl | ⟨_, _, q, tail, hsort, _, hval, hcap⟩
  · norm_num at hulo
  rw [← hval] at hbig hsmall' hulo huhi
  have hq3 : 3 ≤ q := by
    by_contra! hq
    have hb : bit 2 ≤ bit q := bit_mono (by omega)
    have hnonneg : 0 ≤ value tail :=
      (value_toFinset (List.pairwise_cons.mp hsort).2) ▸ setValue_nonneg _
    change bit q + value tail < 1 / 4 at huhi
    rw [show bit 2 = (1 / 4 : ℚ) by norm_num [bit]] at hb
    linarith
  have hq6 : q ≤ 6 := by
    by_contra! hq
    have hmin : ∀ e ∈ q :: tail, q ≤ e := by
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · rfl
      · exact ((List.pairwise_cons.mp hsort).1 _ he).le
    have htail := value_lt_tail hsort hmin
    have hb : bit q ≤ bit 7 := bit_mono (by omega)
    norm_num [bit] at htail hb
    linarith
  have hnear : 2 * bit 3 - 2 * bit (3 + 48) < value rest + value (q :: tail) := by
    norm_num [bit] at hbig ⊢
    exact hbig
  have hshort : value rest + value (q :: tail) < 2 * bit 3 := by
    norm_num [bit]
    exact hsmall'
  obtain ⟨hprefix, hlength⟩ := bit_counts_of_near_sum hrest hsort (by decide) hnear hshort
  have hbefore (i : ℕ) (hi : 1 ≤ i) (hi45 : i ≤ 45) :
      ∃ e, (q :: tail)[i - 1]? = some e ∧ e < i + 6 := by
    apply position_before_cutoff hsort hi
    have hb := hprefix (i + 6) (by omega)
    omega
  obtain ⟨j, hj, hj44⟩ := capacity_bounded hq3 hq6 hsort hbefore
  have hshort := hcap j hj
  omega

def lowerDeficit (A : ℚ) : Prop :=
  A = 0 ∨ 0 < A ∧ A < 1 / 2 ∧ ∃ p rest,
    (p :: rest).Pairwise (· < ·) ∧ (∀ e ∈ p :: rest, 0 < e) ∧ value (p :: rest) = A ∧
      (p :: rest).length ≤ p + 2

/-- Ferudun's binary endpoint exclusion, valid for all finite binary expansions. -/
theorem binary_endpoint_separation (A u : ℚ) (hA : lowerDeficit A) (hu : upperDeficit u)
    (hlarge : 1 / 2 - bit 50 < A + u) (hsmall : A + u < 1 / 2) : False := by
  rcases hA with rfl | ⟨_, hAsmall, p, rest, hsort, hpos, hval, hlen⟩
  · exact excludes_small_lower_deficit le_rfl (bit_pos 12).le hu hlarge hsmall
  rw [← hval] at hAsmall hlarge hsmall
  have hp := mem_value_lt_half hsort hpos hAsmall p List.mem_cons_self
  by_cases hlate : 7 ≤ p
  · exact excludes_late_leading_position hlate hsort hlen hu hlarge hsmall
  by_cases heq : p = 2
  · subst p
    exact excludes_leading_two hsort hlen hu hlarge hsmall
  exact excludes_middle_leading_position (by omega) (by omega) hsort hlen hu hlarge hsmall

end A401905Prefix

/-!
The endpoint exclusion is Lemma 8.1 in Alper Ferudun's notes on A400972:
https://oeis.org/A400972/a400972.txt
The carry argument uses finite sets of bit positions, so the theorem has
no fixed-denominator bound.
-/

private theorem capacityIndex_rec (positions : List ℕ) (leading i : ℕ) :
    A401905Prefix.capacityIndex positions leading i =
      Nat.rec (some 2) (fun k previous => do
        let index ← previous
        let position ← positions[index - 1]?
        pure (position + 3 + 2 * k - leading)) i := by
  induction i with
  | zero => rfl
  | succ k ih => rw [A401905Prefix.capacityIndex, ih]

theorem OMA.solution : OMA.R_oeis_a401905_R1_H2_R1.H2 := by
  have hbit : A401905Prefix.bit = (fun e : ℕ => (1 : ℚ) / 2 ^ e) := rfl
  simpa only [OMA.R_oeis_a401905_R1_H2_R1.H2, A401905Prefix.lowerDeficit,
    A401905Prefix.upperDeficit, A401905Prefix.value, A401905Prefix.bit, hbit,
    capacityIndex_rec, and_assoc] using
      A401905Prefix.binary_endpoint_separation