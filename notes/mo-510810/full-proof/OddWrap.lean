import OddLadder

namespace CycleReturn

open Function OMA.S_mo_510810

private theorem realizable_odd_path {h : ℕ} (hh : 2 ≤ h) {s t : OddPair}
    (path : OddSectionPath h s t) :
    Reaches (2*h+1) (residues (2*h+1) (s.1,s.2,0)) (residues (2*h+1) (t.1,t.2,0)) := by
  induction path with
  | refl => exact Reaches.refl _
  | @tail u v _ edge ih =>
      obtain ⟨hu,rfl⟩ := edge
      exact ih.trans (reaches_odd_next h u.1 u.2 hh hu)

set_option maxRecDepth 2560 in
private theorem verified_modulus_three :
    ∀ b c : ZMod 3, ¬ marked 3 b.val c.val →
      ∃ k : Fin 27, (step 3)^[k.val] (0,0,0) = (b,c,0) := by
  decide

/-- The odd-modulus hypothesis of the submitted MO-510810 reduction. -/
theorem all_odd_wrap_states :
    ∀ (m : ℕ), 1 < m → m % 2 = 1 → ∀ b c : ZMod m, ¬ marked m b.val c.val →
      ∃ k : ℕ, (step m)^[k] (0,0,0) = (b,c,0) := by
  intro m hm hmOdd b c unmarked
  obtain ⟨h,rfl⟩ : ∃ h : ℕ, m = 2*h+1 := ⟨m/2,by omega⟩
  by_cases one : h = 1
  · subst h
    obtain ⟨n,hn⟩ := verified_modulus_three b c unmarked
    exact ⟨n.val,hn⟩
  have hh : 2 ≤ h := by omega
  letI : NeZero (2*h+1) := ⟨by omega⟩
  have zeroUnmarked : OddUnmarked h 0 0 := by
    simp [OddUnmarked,marked_odd] <;> omega
  let start : OddCell h := ⟨(0,0),zeroUnmarked⟩
  let finish : OddCell h := ⟨(b.val,c.val),ZMod.val_lt b,ZMod.val_lt c,unmarked⟩
  have route := all_odd_sections_connected h hh start finish
  have checked := realizable_odd_path hh (odd_path_of_iterate route)
  simpa [Reaches,residues,start,finish] using checked

#print axioms all_odd_wrap_states

end CycleReturn
