import EvenReturnMap

namespace CycleReturn

abbrev SectionPair := ℕ × ℕ

def SectionUnmarked (h : ℕ) (s : SectionPair) : Prop := EvenUnmarked h s.1 s.2

def sectionNext (h : ℕ) (s : SectionPair) : SectionPair := evenNext h s.1 s.2

def SectionEdge (h : ℕ) (s t : SectionPair) : Prop :=
  SectionUnmarked h s ∧ t = sectionNext h s

abbrev SectionPath (h : ℕ) : SectionPair → SectionPair → Prop :=
  Relation.ReflTransGen (SectionEdge h)

theorem section_step {h : ℕ} {s t : SectionPair}
    (hs : SectionUnmarked h s) (ht : t = sectionNext h s) : SectionPath h s t :=
  Relation.ReflTransGen.single ⟨hs, ht⟩

local macro "prove_section_edge" : tactic => `(tactic|
  (apply section_step
   · simp [SectionUnmarked, EvenUnmarked, marked_even] <;> omega
   · simp only [sectionNext, evenNext, evenSchedule]
     split_ifs <;> simp <;> omega))

private theorem start_to_top (h : ℕ) (hh : 2 ≤ h) :
    SectionPath h (1,1) (2*h-2,2*h-1) := by
  refine section_step ⟨by omega, by omega, ?_⟩ ?_
  · rw [marked_even]
    omega
  · have hn : ¬ h ≤ 1 := by omega
    simp [sectionNext, evenNext, evenSchedule, hn]
    all_goals omega

private theorem top_to_right (h p : ℕ) (hh : 2 ≤ h) (hp : h ≤ p) (hp' : p < 2*h-1) :
    SectionPath h (p,2*h-1) (2*h-1,2*h-p) := by prove_section_edge

private theorem right_to_left (h q : ℕ) (hh : 2 ≤ h) (hq : 1 ≤ q) (hq' : q ≤ 2*h-2) :
    SectionPath h (2*h-1,q) (q,0) := by prove_section_edge

private theorem start_to_right_two (h : ℕ) (hh : 2 ≤ h) :
    SectionPath h (1,1) (2*h-1,2) := by
  exact (start_to_top h hh).trans (by
    have next := top_to_right h (2*h-2) hh (by omega) (by omega)
    simpa only [show 2*h-(2*h-2) = 2 by omega] using next)

private theorem start_to_left_two (h : ℕ) (hh : 2 ≤ h) : SectionPath h (1,1) (2,0) :=
  (start_to_right_two h hh).trans (right_to_left h 2 hh (by omega) (by omega))

private theorem large_left_to_bottom (h k : ℕ) (hh : 2 ≤ h)
    (hk : h-1 ≤ k) (hk' : k ≤ 2*h-2) :
    SectionPath h (k,0) (0,2*h-2-k) := by prove_section_edge

private theorem small_left_to_top (h k : ℕ) (hh : 2 ≤ h)
    (hk : 1 ≤ k) (hk' : k+1 < h) :
    SectionPath h (k,0) (2*h-2-k,2*h-1) := by prove_section_edge

private theorem bottom_to_right (h q : ℕ) (hh : 2 ≤ h) (hq : 2 ≤ q) (hq' : q < h) :
    SectionPath h (0,q) (2*h-1,2*h-q) := by prove_section_edge

private theorem bottom_zero_to_corner (h : ℕ) (hh : 2 ≤ h) :
    SectionPath h (0,0) (2*h-1,2*h-1) := by prove_section_edge

private theorem corner_to_right_one (h : ℕ) (hh : 2 ≤ h) :
    SectionPath h (2*h-1,2*h-1) (2*h-1,1) := by prove_section_edge

private theorem zero_to_left_one (h : ℕ) (hh : 2 ≤ h) : SectionPath h (0,0) (1,0) :=
  (bottom_zero_to_corner h hh).trans ((corner_to_right_one h hh).trans
    (right_to_left h 1 hh (by omega) (by omega)))

private theorem left_end_to_zero (h : ℕ) (hh : 2 ≤ h) : SectionPath h (2*h-2,0) (0,0) := by
  have step := large_left_to_bottom h (2*h-2) hh (by omega) (by omega)
  simpa using step

private theorem bottom_one_to_exit (h : ℕ) (hh : 2 ≤ h) :
    SectionPath h (0,1) (2*h-2,2*h-2) := by
  refine section_step ⟨by omega, by omega, ?_⟩ ?_
  · rw [marked_even]
    omega
  · have hn : ¬ h ≤ 0 := by omega
    simp [sectionNext, evenNext, evenSchedule, hn]

private theorem left_odd_end_to_exit (h : ℕ) (hh : 2 ≤ h) :
    SectionPath h (2*h-3,0) (2*h-2,2*h-2) := by
  have step := large_left_to_bottom h (2*h-3) hh (by omega) (by omega)
  rw [show 2*h-2-(2*h-3) = 1 by omega] at step
  exact step.trans (bottom_one_to_exit h hh)

private theorem left_to_next_right (h k : ℕ) (hh : 2 ≤ h)
    (hk : 1 ≤ k) (hk' : k+2 ≤ 2*h-2) :
    SectionPath h (k,0) (2*h-1,k+2) := by
  by_cases low : k+1 < h
  · have first := small_left_to_top h k hh hk low
    have second := top_to_right h (2*h-2-k) hh (by omega) (by omega)
    rw [show 2*h-(2*h-2-k) = k+2 by omega] at second
    exact first.trans second
  · have first := large_left_to_bottom h k hh (by omega) (by omega)
    have second := bottom_to_right h (2*h-2-k) hh (by omega) (by omega)
    rw [show 2*h-(2*h-2-k) = k+2 by omega] at second
    exact first.trans second

private theorem left_add_two (h k : ℕ) (hh : 2 ≤ h) (hk : 1 ≤ k) (hk' : k+2 ≤ 2*h-2) :
    SectionPath h (k,0) (k+2,0) :=
  (left_to_next_right h k hh hk hk').trans (right_to_left h (k+2) hh (by omega) hk')

private theorem walk_left (h k j : ℕ) (hh : 2 ≤ h)
    (hk : 1 ≤ k) (hb : k+2*j ≤ 2*h-2) :
    SectionPath h (k,0) (k+2*j,0) := by
  induction j with
  | zero =>
      simpa using (Relation.ReflTransGen.refl : SectionPath h (k,0) (k,0))
  | succ j ih =>
      have pref := ih (by omega)
      have step := left_add_two h (k+2*j) hh (by omega) (by omega)
      simpa only [show k+2*j+2 = k+2*(j+1) by omega] using pref.trans step

private theorem start_to_even_end (h : ℕ) (hh : 2 ≤ h) :
    SectionPath h (1,1) (2*h-2,0) := by
  have rest := walk_left h 2 (h-2) hh (by omega) (by omega)
  rw [show 2+2*(h-2) = 2*h-2 by omega] at rest
  exact (start_to_left_two h hh).trans rest

private theorem start_to_left (h k : ℕ) (hh : 2 ≤ h) (hk : k ≤ 2*h-2) :
    SectionPath h (1,1) (k,0) := by
  by_cases zero : k = 0
  · subst k
    exact (start_to_even_end h hh).trans (left_end_to_zero h hh)
  by_cases even : k % 2 = 0
  · have rest := walk_left h 2 ((k-2)/2) hh (by omega) (by omega)
    rw [show 2+2*((k-2)/2) = k by omega] at rest
    exact (start_to_left_two h hh).trans rest
  · have pref := (start_to_even_end h hh).trans ((left_end_to_zero h hh).trans (zero_to_left_one h hh))
    have rest := walk_left h 1 ((k-1)/2) hh (by omega) (by omega)
    rw [show 1+2*((k-1)/2) = k by omega] at rest
    exact pref.trans rest

private theorem odd_left_to_exit (h k : ℕ) (hh : 2 ≤ h) (hk : k ≤ 2*h-2)
    (odd : k % 2 = 1) : SectionPath h (k,0) (2*h-2,2*h-2) := by
  have rest := walk_left h k ((2*h-3-k)/2) hh (by omega) (by omega)
  rw [show k+2*((2*h-3-k)/2) = 2*h-3 by omega] at rest
  exact rest.trans (left_odd_end_to_exit h hh)

private theorem left_to_exit (h k : ℕ) (hh : 2 ≤ h) (hk : k ≤ 2*h-2) :
    SectionPath h (k,0) (2*h-2,2*h-2) := by
  by_cases zero : k = 0
  · subst k
    exact (zero_to_left_one h hh).trans (odd_left_to_exit h 1 hh (by omega) (by omega))
  by_cases even : k % 2 = 0
  · have rest := walk_left h k ((2*h-2-k)/2) hh (by omega) (by omega)
    rw [show k+2*((2*h-2-k)/2) = 2*h-2 by omega] at rest
    exact rest.trans ((left_end_to_zero h hh).trans
      ((zero_to_left_one h hh).trans (odd_left_to_exit h 1 hh (by omega) (by omega))))
  · exact odd_left_to_exit h k hh hk (by omega)

private theorem start_to_right (h q : ℕ) (hh : 2 ≤ h) (hq : 1 ≤ q) (hq' : q < 2*h) :
    SectionPath h (1,1) (2*h-1,q) := by
  by_cases last : q = 2*h-1
  · subst q
    exact (start_to_left h 0 hh (by omega)).trans (bottom_zero_to_corner h hh)
  by_cases one : q = 1
  · subst q
    exact ((start_to_left h 0 hh (by omega)).trans (bottom_zero_to_corner h hh)).trans
      (corner_to_right_one h hh)
  by_cases two : q = 2
  · subst q
    exact start_to_right_two h hh
  · have jump := left_to_next_right h (q-2) hh (by omega) (by omega)
    rw [show q-2+2 = q by omega] at jump
    exact (start_to_left h (q-2) hh (by omega)).trans jump

private theorem right_to_exit (h q : ℕ) (hh : 2 ≤ h) (hq : 1 ≤ q) (hq' : q < 2*h) :
    SectionPath h (2*h-1,q) (2*h-2,2*h-2) := by
  by_cases last : q = 2*h-1
  · subst q
    exact (corner_to_right_one h hh).trans
      ((right_to_left h 1 hh (by omega) (by omega)).trans (left_to_exit h 1 hh (by omega)))
  · exact (right_to_left h q hh hq (by omega)).trans (left_to_exit h q hh (by omega))

private theorem start_to_bottom (h q : ℕ) (hh : 2 ≤ h) (hq : q < h) :
    SectionPath h (1,1) (0,q) := by
  have step := large_left_to_bottom h (2*h-2-q) hh (by omega) (by omega)
  rw [show 2*h-2-(2*h-2-q) = q by omega] at step
  exact (start_to_left h (2*h-2-q) hh (by omega)).trans step

private theorem bottom_to_exit (h q : ℕ) (hh : 2 ≤ h) (hq : q < h) :
    SectionPath h (0,q) (2*h-2,2*h-2) := by
  by_cases zero : q = 0
  · subst q
    exact left_to_exit h 0 hh (by omega)
  by_cases one : q = 1
  · subst q
    exact bottom_one_to_exit h hh
  · exact (bottom_to_right h q hh (by omega) hq).trans
      (right_to_exit h (2*h-q) hh (by omega) (by omega))

private theorem start_to_top_row (h p : ℕ) (hh : 2 ≤ h) (hp : h ≤ p) (hp' : p < 2*h) :
    SectionPath h (1,1) (p,2*h-1) := by
  by_cases last : p = 2*h-1
  · subst p
    exact start_to_right h (2*h-1) hh (by omega) (by omega)
  by_cases previous : p = 2*h-2
  · subst p
    exact start_to_top h hh
  · have step := small_left_to_top h (2*h-2-p) hh (by omega) (by omega)
    rw [show 2*h-2-(2*h-2-p) = p by omega] at step
    exact (start_to_left h (2*h-2-p) hh (by omega)).trans step

private theorem top_to_exit (h p : ℕ) (hh : 2 ≤ h) (hp : h ≤ p) (hp' : p < 2*h) :
    SectionPath h (p,2*h-1) (2*h-2,2*h-2) := by
  by_cases last : p = 2*h-1
  · subst p
    exact right_to_exit h (2*h-1) hh (by omega) (by omega)
  · exact (top_to_right h p hh hp (by omega)).trans
      (right_to_exit h (2*h-p) hh (by omega) (by omega))

/-- Subdividing the interior arrow from `(1,1)` visits every available boundary
position before returning to `(2*h-2,2*h-2)`. -/
theorem even_boundary_paths (h p q : ℕ) (hh : 2 ≤ h) (hs : SectionUnmarked h (p,q))
    (outer : p = 0 ∨ q = 0 ∨ p = 2*h-1 ∨ q = 2*h-1) :
    SectionPath h (1,1) (p,q) ∧ SectionPath h (p,q) (2*h-2,2*h-2) := by
  change EvenUnmarked h p q at hs
  obtain ⟨hp,hq,hn⟩ := hs
  rw [marked_even] at hn
  rcases outer with he | he | he | he
  · subst p
    have hLow : q < h := by omega
    exact ⟨start_to_bottom h q hh hLow,bottom_to_exit h q hh hLow⟩
  · subst q
    have hp' : p ≤ 2*h-2 := by omega
    exact ⟨start_to_left h p hh hp',left_to_exit h p hh hp'⟩
  · subst p
    have hq' : 1 ≤ q := by omega
    exact ⟨start_to_right h q hh hq' hq,right_to_exit h q hh hq' hq⟩
  · subst q
    have hp' : h ≤ p := by omega
    exact ⟨start_to_top_row h p hh hp' hp,top_to_exit h p hh hp' hp⟩

theorem even_detour (h : ℕ) (hh : 2 ≤ h) : SectionPath h (1,1) (2*h-2,2*h-2) :=
  (start_to_even_end h hh).trans (left_to_exit h (2*h-2) hh (by omega))

#print axioms even_boundary_paths
#print axioms even_detour

end CycleReturn
