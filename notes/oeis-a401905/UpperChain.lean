import BinarySeparation

namespace A401905UpperChain

open A401905Prefix

/-- The upper rule accepts when its terminal index leaves room for every bit.
A missing indexed bit accepts automatically. -/
def accepts (positions : List ℕ) (leading : ℕ) : Prop :=
  ∀ j, capacityIndex positions leading leading = some j → positions.length ≤ j + 1

private theorem indexed_bit_lower {positions : List ℕ} {leading i bitPos : ℕ}
    (horder : positions.Pairwise (· < ·)) (hmin : ∀ q ∈ positions, leading ≤ q)
    (hbit : positions[i]? = some bitPos) : leading + i ≤ bitPos := by
  induction positions generalizing i leading with
  | nil => simp at hbit
  | cons a tail ih =>
    cases i with
    | zero =>
      have h : a = bitPos := by simpa using hbit
      subst bitPos
      simpa using hmin a List.mem_cons_self
    | succ i =>
      have htail : ∀ q ∈ tail, leading + 1 ≤ q := by
        intro q hq
        have ha := hmin a List.mem_cons_self
        have hb := (List.pairwise_cons.mp horder).1 q hq
        omega
      have h := ih (leading := leading + 1) (i := i)
        (List.pairwise_cons.mp horder).2 htail (by simpa using hbit)
      omega

theorem capacity_step {positions : List ℕ} {leading i j : ℕ}
    (hj : capacityIndex positions leading (i + 1) = some j) :
    ∃ before bitPos, capacityIndex positions leading i = some before ∧
      positions[before - 1]? = some bitPos ∧ j = bitPos + 3 + 2 * i - leading := by
  cases hbefore : capacityIndex positions leading i with
  | none => simp [capacityIndex, hbefore] at hj
  | some before =>
    cases hbit : positions[before - 1]? with
    | none => simp [capacityIndex, hbefore, hbit] at hj
    | some bitPos =>
      refine ⟨before, bitPos, rfl, hbit, ?_⟩
      have h := hj
      simp [capacityIndex, hbefore, hbit] at h
      exact h.symm

theorem capacity_lower {positions : List ℕ} {leading i j : ℕ}
    (horder : positions.Pairwise (· < ·)) (hmin : ∀ q ∈ positions, leading ≤ q)
    (h : capacityIndex positions leading i = some j) :
    2 + i * (i + 1) ≤ j := by
  induction i generalizing j with
  | zero =>
    simp [capacityIndex] at h
    subst j
    decide
  | succ i ih =>
    obtain ⟨before, bitPos, hbefore, hbit, rfl⟩ := capacity_step h
    have hb := ih hbefore
    have hbitPos := indexed_bit_lower horder hmin hbit
    have hmul : (i + 1) * (i + 1 + 1) = i * (i + 1) + 2 * i + 2 := by ring
    rw [hmul]
    omega

theorem enough_room_for_short_list {positions : List ℕ} {leading : ℕ}
    (horder : positions.Pairwise (· < ·)) (hmin : ∀ q ∈ positions, leading ≤ q)
    (hlen : positions.length ≤ 3 + leading * (leading + 1)) :
    accepts positions leading := by
  intro j hj
  have hbound := capacity_lower horder hmin hj
  omega

/-- The old indexed bit has moved right by at least delta, after allowing
b additional bits before it in the new list. -/
def bits_delayed (original shifted : List ℕ) (b delta : ℕ) : Prop :=
  ∀ i k e f : ℕ, 2 ≤ i → i + b ≤ k →
    original[i - 1]? = some e → shifted[k - 1]? = some f → e + delta ≤ f

/-- A finite new index gives a finite old index, smaller by at least b. -/
def dominates_at (original shifted : List ℕ) (p h b i : ℕ) : Prop :=
  ∀ j, capacityIndex shifted (p + h) (h + i) = some j →
    ∃ k, capacityIndex original p i = some k ∧ k + b ≤ j

theorem dominates_next {original shifted : List ℕ} {p h b delta i : ℕ}
    (horig : original.Pairwise (· < ·)) (horigMin : ∀ e ∈ original, p ≤ e)
    (hshiftMin : ∀ e ∈ shifted, p + h ≤ e) (hlen : shifted.length ≤ original.length + b)
    (hdelay : bits_delayed original shifted b delta) (hgap : b ≤ h + delta)
    (hprev : dominates_at original shifted p h b i) :
    dominates_at original shifted p h b (i + 1) := by
  intro j hj
  change capacityIndex shifted (p + h) ((h + i) + 1) = some j at hj
  obtain ⟨newIndex, newBit, hnew, hnewBit, rfl⟩ := capacity_step hj
  obtain ⟨oldIndex, hold, hle⟩ := hprev _ hnew
  have hold2 : 2 ≤ oldIndex := (by
    have hh := capacity_lower horig horigMin hold
    omega)
  have hnewLt : newIndex - 1 < shifted.length := by
    by_contra! hc
    simp [List.getElem?_eq_none hc] at hnewBit
  have holdLt : oldIndex - 1 < original.length := by omega
  let oldBit := original[oldIndex - 1]
  have holdBit : original[oldIndex - 1]? = some oldBit := List.getElem?_eq_getElem holdLt
  have horder := hdelay oldIndex newIndex oldBit newBit hold2 hle holdBit hnewBit
  have ha := horigMin oldBit (List.mem_of_getElem? holdBit)
  have hb := hshiftMin newBit (List.mem_of_getElem? hnewBit)
  refine ⟨oldBit + 3 + 2 * i - p, ?_, by omega⟩
  simp [capacityIndex, hold, holdBit]

/-- Moving the start h places to the right leaves enough room for b inserted
bits when the later positions meet the stated position bound. -/
theorem acceptance_of_insertion {original shifted : List ℕ} {p h b delta : ℕ}
    (horig : original.Pairwise (· < ·)) (horigMin : ∀ e ∈ original, p ≤ e)
    (hshift : shifted.Pairwise (· < ·)) (hshiftMin : ∀ e ∈ shifted, p + h ≤ e)
    (hlen : shifted.length ≤ original.length + b) (hdelay : bits_delayed original shifted b delta)
    (hstart : b ≤ h * (h + 1)) (hgap : b ≤ h + delta) (haccept : accepts original p) :
    accepts shifted (p + h) := by
  have hcompare (i : ℕ) : dominates_at original shifted p h b i := by
    induction i with
    | zero =>
      intro j hj
      simp only [Nat.add_zero] at hj
      have hbound := capacity_lower hshift hshiftMin hj
      exact ⟨2, rfl, by omega⟩
    | succ i ih =>
      exact dominates_next horig horigMin hshiftMin hlen hdelay hgap ih
  intro j hj
  have hj' : capacityIndex shifted (p + h) (h + p) = some j := by simpa [Nat.add_comm] using hj
  obtain ⟨k, hk, hbound⟩ := hcompare p _ hj'
  have hk' := haccept k hk
  omega

end A401905UpperChain

#print axioms A401905UpperChain.capacity_lower
#print axioms A401905UpperChain.acceptance_of_insertion