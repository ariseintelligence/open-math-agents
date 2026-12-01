import BinarySeparation

namespace A401905UpperCarry

open A401905Prefix

theorem prefix_erase_one {s : Finset ℕ} {e cutoff : ℕ}
    (he : e ∈ s) (hlt : e < cutoff) :
    prefixCount (s.erase e) cutoff + 1 = prefixCount s cutoff := by
  have hfilter : (s.erase e).filter (· < cutoff) = (s.filter (· < cutoff)).erase e := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_erase]
    tauto
  have hf : e ∈ s.filter (· < cutoff) := Finset.mem_filter.mpr ⟨he, hlt⟩
  have hp : 0 < (s.filter (· < cutoff)).card := Finset.card_pos.mpr ⟨e, hf⟩
  unfold prefixCount
  rw [hfilter, Finset.card_erase_of_mem hf]
  omega

private theorem prefix_erase_le (s : Finset ℕ) (e cutoff : ℕ) :
    prefixCount (s.erase e) cutoff ≤ prefixCount s cutoff :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))

/-- A carry from positions at least k to a position before k clears a bit
inside every prefix ending strictly after k. -/
theorem add_bit_with_prefix_saving {s : Finset ℕ} {e : ℕ}
    (hsmall : setValue s + bit e < 1) :
    ∃ r : Finset ℕ, setValue r = setValue s + bit e ∧
      (∀ cutoff, prefixCount r cutoff ≤ prefixCount s cutoff + 1) ∧
      (∀ k cutoff, k ≤ e → k < cutoff → (∀ q ∈ s, k ≤ q) →
        (∃ q ∈ r, q < k) → prefixCount r cutoff ≤ prefixCount s cutoff) := by
  induction e generalizing s with
  | zero =>
    have hzero : bit 0 = (1 : ℚ) := by norm_num [bit]
    rw [hzero] at hsmall
    linarith [setValue_nonneg s]
  | succ e ih =>
    by_cases he : e + 1 ∈ s
    · have hv : setValue (s.erase (e + 1)) + bit e = setValue s + bit (e + 1) := by
        have hh : setValue (s.erase (e + 1)) + bit (e + 1) = setValue s :=
          Finset.sum_erase_add _ _ he
        linarith [bit_succ e]
      obtain ⟨r, hr, hcount, hsave⟩ := ih (hv ▸ hsmall)
      refine ⟨r, hr.trans hv, ?_, ?_⟩
      · intro cutoff
        have hle := prefix_erase_le s (e + 1) cutoff
        have hc := hcount cutoff
        omega
      · intro k cutoff hk hcut hs hcross
        by_cases hk' : k ≤ e
        · exact (hsave k cutoff hk' hcut
            (fun q hq => hs q (Finset.mem_of_mem_erase hq)) hcross).trans
              (prefix_erase_le s (e + 1) cutoff)
        have heq : e + 1 = k := by omega
        have hclear := prefix_erase_one he (heq ▸ hcut)
        have hc := hcount cutoff
        omega
    · refine ⟨insert (e + 1) s, ?_, ?_, ?_⟩
      · rw [setValue, Finset.sum_insert he]
        exact add_comm _ _
      · intro cutoff
        unfold prefixCount
        rw [Finset.filter_insert]
        split
        · exact Finset.card_insert_le _ _
        · omega
      · rintro k _ hk _ hs ⟨q, hq, hlt⟩
        rcases Finset.mem_insert.mp hq with rfl | hq
        · omega
        · exact (not_lt_of_ge (hs q hq) hlt).elim

/-- After adding a set of bits, every prefix grows by at most that set's
size. A leading carry saves one whenever both inputs started at or after k. -/
theorem add_bits_with_prefix_saving {s t : Finset ℕ}
    (hsmall : setValue s + setValue t < 1) :
    ∃ r : Finset ℕ, setValue r = setValue s + setValue t ∧
      (∀ cutoff, prefixCount r cutoff ≤ prefixCount s cutoff + t.card) ∧
      (∀ k cutoff, k < cutoff → (∀ q ∈ s, k ≤ q) → (∀ q ∈ t, k ≤ q) →
        (∃ q ∈ r, q < k) → prefixCount r cutoff + 1 ≤ prefixCount s cutoff + t.card) := by
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨s, by simp [setValue], by simp, ?_⟩
    rintro k _ _ hs _ ⟨q, hq, hlt⟩
    exact (not_lt_of_ge (hs q hq) hlt).elim
  | insert e rest he ih =>
    have heq : setValue (insert e rest) = bit e + setValue rest := by
      simp [setValue, Finset.sum_insert he]
    rw [heq] at hsmall
    obtain ⟨u, hu, huCount, huSave⟩ := ih (by linarith [bit_pos e])
    obtain ⟨r, hr, hrCount, hrSave⟩ := add_bit_with_prefix_saving
      (s := u) (e := e) (by rw [hu]; linarith)
    refine ⟨r, ?_, ?_, ?_⟩
    · rw [hr, hu, heq]
      ring
    · intro cutoff
      rw [Finset.card_insert_of_notMem he]
      have hc := huCount cutoff
      have hc' := hrCount cutoff
      omega
    · intro k cutoff hcut hs ht hcross
      have hrest : ∀ q ∈ rest, k ≤ q := fun q hq => ht q (Finset.mem_insert_of_mem hq)
      rw [Finset.card_insert_of_notMem he]
      by_cases hnew : ∃ q ∈ u, q < k
      · have hc := huSave k cutoff hcut hs hrest hnew
        have hc' := hrCount cutoff
        omega
      have hmin : ∀ q ∈ u, k ≤ q := by
        intro q hq
        exact le_of_not_gt fun hlt => hnew ⟨q, hq, hlt⟩
      have hc := huCount cutoff
      have hc' := hrSave k cutoff (ht e (Finset.mem_insert_self _ _)) hcut hmin hcross
      omega

theorem card_saving_from_prefixes {s r : Finset ℕ} {b k : ℕ}
    (h : ∀ cutoff, k < cutoff → prefixCount r cutoff + 1 ≤ prefixCount s cutoff + b) :
    r.card + 1 ≤ s.card + b := by
  let cutoff := max k (max (r.sup id) (s.sup id)) + 1
  have hr : r.filter (· < cutoff) = r := by
    apply Finset.filter_true_of_mem
    intro e he
    exact Nat.lt_succ_of_le (((Finset.le_sup (f := id) he).trans (le_max_left _ _)).trans
      (le_max_right _ _))
  have hs : s.filter (· < cutoff) = s := by
    apply Finset.filter_true_of_mem
    intro e he
    exact Nat.lt_succ_of_le (((Finset.le_sup (f := id) he).trans (le_max_right _ _)).trans
      (le_max_right _ _))
  have hc : k < cutoff := Nat.lt_succ_of_le (le_max_left _ _)
  simpa [prefixCount, hr, hs] using h cutoff hc

end A401905UpperCarry

#print axioms A401905UpperCarry.add_bits_with_prefix_saving
#print axioms A401905UpperCarry.card_saving_from_prefixes