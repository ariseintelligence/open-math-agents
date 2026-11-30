import BinarySeparation

/-!
This companion file uses the checked separation proof as a library.
Build proofs/oeis-a401905.R1.H2.R1.H2.lean under the module name
BinarySeparation against the paired reduction before checking this file.
-/


namespace A401905LowerClosure

open A401905Prefix

/-- If a deficit with leading bit p meets the lower rule, adding a bit
at or after p and then dividing by two preserves the rule, provided the
unhalved sum is below one. The returned positions are before the final
shift, so the bit at q becomes the bit at q+1 in the new deficit. -/
theorem add_later_bit_then_halve {positions : Finset ℕ} {p e : ℕ}
    (hp : 0 < p) (hle : p ≤ e) (hmin : ∀ q ∈ positions, p ≤ q)
    (hlen : positions.card ≤ p + 2) (hval : setValue positions < 2 * bit p)
    (hsmall : setValue positions + bit e < 1) :
    ∃ result : Finset ℕ, result.Nonempty ∧
      setValue result = setValue positions + bit e ∧
      ∀ q ∈ result, result.card ≤ q + 1 + 2 := by
  by_cases he : e ∈ positions
  · have hePos : 0 < e := hp.trans_le hle
    have herase : setValue (positions.erase e) + bit e = setValue positions :=
      Finset.sum_erase_add _ _ he
    have hdouble : 2 * bit e = bit (e - 1) := by
      have h := bit_succ (e - 1)
      rwa [Nat.sub_add_cancel hePos] at h
    have hsum : setValue (positions.erase e) + bit (e - 1) =
        setValue positions + bit e := by linarith
    obtain ⟨result, hresult, hcount⟩ := add_bit (e := e - 1) (hsum ▸ hsmall)
    rw [hsum] at hresult
    have hn : result.Nonempty := by
      by_contra! hn
      have hz : setValue (∅ : Finset ℕ) = 0 := by simp [setValue]
      rw [hn, hz] at hresult
      linarith [setValue_nonneg positions, bit_pos e]
    refine ⟨result, hn, hresult, ?_⟩
    intro q hq
    have hcard := total_le_of_all_prefixes hcount
    rw [Finset.card_erase_of_mem he] at hcard
    have hposCard : 0 < positions.card := Finset.card_pos.mpr ⟨e, he⟩
    have hbit_le : bit q ≤ setValue result :=
      Finset.single_le_sum (f := bit) (fun r _ => (bit_pos r).le) hq
    have hshifted : bit (q + 1) ≤ (setValue positions + bit e) / 2 := by
      rw [hresult] at hbit_le
      linarith [bit_succ q]
    have hqBound : p ≤ q + 1 := by
      by_contra! hq'
      have hbb : bit p ≤ bit (q + 1 + 1) := bit_mono (by omega)
      have hpp : 2 * bit p ≤ bit (q + 1) := by
        linarith [bit_succ (q + 1)]
      linarith [bit_mono hle, bit_pos p]
    omega
  · refine ⟨insert e positions, ⟨e, Finset.mem_insert_self _ _⟩, ?_, ?_⟩
    · rw [setValue, Finset.sum_insert he]
      exact add_comm _ _
    · intro q hq
      have hq' : p ≤ q := by
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact hle
        · exact hmin q hq
      have hcard := Finset.card_insert_le e positions
      omega

end A401905LowerClosure

#print axioms A401905LowerClosure.add_later_bit_then_halve