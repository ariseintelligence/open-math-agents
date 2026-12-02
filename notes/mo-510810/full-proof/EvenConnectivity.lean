import EvenSectionPaths

namespace CycleReturn

open OMA.S_mo_510810

def shiftPair (s : SectionPair) : SectionPair := (s.1+1,s.2+1)

theorem unmarked_shift (h : ℕ) (s : SectionPair)
    (pInside : s.1 < 2*h) (qInside : s.2 < 2*h) :
    SectionUnmarked (h+1) (shiftPair s) ↔ SectionUnmarked h s := by
  rcases s with ⟨p,q⟩
  change (p+1 < 2*(h+1) ∧ q+1 < 2*(h+1) ∧ ¬ marked (2*(h+1)) (p+1) (q+1)) ↔
    p < 2*h ∧ q < 2*h ∧ ¬ marked (2*h) p q
  rw [marked_even (h+1), marked_even h]
  constructor <;> rintro ⟨hp,hq,hn⟩
  all_goals
    refine ⟨by omega,by omega,?_⟩
    intro markedCell
    apply hn
    rcases markedCell with ⟨hl,hu,hc⟩ | ⟨hu,hb,diagonal⟩
    · exact Or.inl ⟨by omega, by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega, by omega⟩

private theorem zero_unmarked (h : ℕ) (hh : 1 ≤ h) : SectionUnmarked h (0,0) := by
  simp [SectionUnmarked, EvenUnmarked, marked_even]
  all_goals omega

private theorem corner_unmarked (h : ℕ) (hh : 1 ≤ h) :
    SectionUnmarked h (2*h-1,2*h-1) := by
  simp [SectionUnmarked, EvenUnmarked, marked_even]
  all_goals omega

private theorem zero_next (h : ℕ) (hh : 1 ≤ h) : sectionNext h (0,0) = (2*h-1,2*h-1) := by
  simp [sectionNext, evenNext, evenSchedule, show ¬ h ≤ 0 by omega]

set_option maxHeartbeats 4500000 in
private theorem shift_next (h : ℕ) (hh : 1 ≤ h) (s : SectionPair)
    (hs : SectionUnmarked h s) (different : s ≠ (0,0)) :
    sectionNext (h+1) (shiftPair s) = shiftPair (sectionNext h s) := by
  rcases s with ⟨p,q⟩
  change EvenUnmarked h p q at hs
  obtain ⟨hp,hq,hu⟩ := hs
  have nonzero : ¬ (p = 0 ∧ q = 0) := by
    rintro ⟨rfl,rfl⟩
    exact different rfl
  have high : (h+1 ≤ p+1) ↔ h ≤ p := by omega
  have below : (q+1 < 2*(h+1)-1-(p+1)) ↔ q < 2*h-1-p := by omega
  have upper : (h+1 < q+1 ∧ p+1 ≤ q+1) ↔ h < q ∧ p ≤ q := by omega
  have left : (q+1 < p+1) ↔ q < p := by omega
  have lastLow : (p+1+1 = h+1) ↔ p+1 = h := by omega
  have equal : (q+1 = p+1) ↔ q = p := by omega
  have next : (q+1 = p+1+1) ↔ q = p+1 := by omega
  have shiftedNonzero : p+1 ≠ 0 := by omega
  simp only [sectionNext, evenNext, shiftPair, evenSchedule, high, below, upper, left,
    lastLow, equal, next, shiftedNonzero, if_false]
  split_ifs <;> simp <;> omega

private theorem shift_edge (h : ℕ) (hh : 1 ≤ h) {s t : SectionPair}
    (edge : SectionEdge h s t) : SectionPath (h+1) (shiftPair s) (shiftPair t) := by
  obtain ⟨hs, ht⟩ := edge
  by_cases root : s = (0,0)
  · subst s
    rw [zero_next h hh] at ht
    subst t
    have hEnd : 2*(h+1)-2 = 2*h-1+1 := by omega
    simpa only [shiftPair, Nat.zero_add, hEnd] using even_detour (h+1) (by omega)
  · apply section_step ((unmarked_shift h s hs.1 hs.2.1).mpr hs)
    rw [ht, shift_next h hh s hs root]

theorem shift_path (h : ℕ) (hh : 1 ≤ h) {s t : SectionPair}
    (path : SectionPath h s t) : SectionPath (h+1) (shiftPair s) (shiftPair t) := by
  induction path with
  | refl => exact .refl
  | tail _ edge ih => exact ih.trans (shift_edge h hh edge)

private def Boundary (h : ℕ) (s : SectionPair) : Prop :=
  s.1 = 0 ∨ s.2 = 0 ∨ s.1 = 2*h-1 ∨ s.2 = 2*h-1

private theorem interior_or_boundary (h : ℕ) (s : SectionPair)
    (hs : SectionUnmarked (h+1) s) :
    (∃ t, SectionUnmarked h t ∧ s = shiftPair t) ∨ Boundary (h+1) s := by
  by_cases outer : Boundary (h+1) s
  · exact Or.inr outer
  · left
    rcases s with ⟨p,q⟩
    let t := (p-1,q-1)
    have hp : p ≠ 0 := fun he => outer (Or.inl he)
    have hq : q ≠ 0 := fun he => outer (Or.inr (Or.inl he))
    have eq : shiftPair t = (p,q) := by
      simp [shiftPair,t]
      all_goals omega
    have pBound : p < 2*(h+1) := hs.1
    have qBound : q < 2*(h+1) := hs.2.1
    have pNotLast : p ≠ 2*(h+1)-1 := fun he => outer (Or.inr (Or.inr (Or.inl he)))
    have qNotLast : q ≠ 2*(h+1)-1 := fun he => outer (Or.inr (Or.inr (Or.inr he)))
    have tp : t.1 < 2*h := by
      dsimp [t]
      omega
    have tq : t.2 < 2*h := by
      dsimp [t]
      omega
    exact ⟨t,(unmarked_shift h t tp tq).mp (eq.symm ▸ hs),eq.symm⟩

private theorem base_cycle (s : SectionPair) (hs : SectionUnmarked 1 s) :
    SectionPath 1 (0,0) s ∧ SectionPath 1 s (0,0) := by
  have next₁ : SectionPath 1 (0,0) (1,1) :=
    section_step (zero_unmarked 1 (by decide)) (by rfl)
  have next₂ : SectionPath 1 (1,1) (1,0) :=
    section_step (corner_unmarked 1 (by decide)) (by rfl)
  have next₃ : SectionPath 1 (1,0) (0,0) := by
    apply section_step
    · simp [SectionUnmarked, EvenUnmarked, marked]
    · rfl
  have choose : s = (0,0) ∨ s = (1,0) ∨ s = (1,1) := by
    rcases s with ⟨p,q⟩
    change EvenUnmarked 1 p q at hs
    obtain ⟨hp,hq,hu⟩ := hs
    interval_cases p <;> interval_cases q <;> simp_all [marked]
  rcases choose with rfl | rfl | rfl
  · exact ⟨.refl,.refl⟩
  · exact ⟨next₁.trans next₂,next₃⟩
  · exact ⟨next₁,next₂.trans next₃⟩

/-- The even return table gives a path between any two points of the wrap section. -/
theorem even_section_connected (h : ℕ) (hh : 1 ≤ h) (s t : SectionPair)
    (hs : SectionUnmarked h s) (ht : SectionUnmarked h t) : SectionPath h s t := by
  induction h generalizing s t with
  | zero => omega
  | succ h ih =>
      by_cases zero : h = 0
      · subst h
        exact (base_cycle s hs).2.trans (base_cycle t ht).1
      have pos : 1 ≤ h := by omega
      let enter : SectionPair := (1,1)
      let leave : SectionPair := (2*(h+1)-2,2*(h+1)-2)
      let corner : SectionPair := (2*h-1,2*h-1)
      have hEnter : shiftPair (0,0) = enter := rfl
      have hLeave : shiftPair corner = leave := by
        simp [shiftPair,corner,leave]
        all_goals omega
      have hRoot := zero_unmarked h pos
      have hCorner := corner_unmarked h pos
      have cycleBack : SectionPath (h+1) leave enter := by
        have path := shift_path h pos (ih pos corner (0,0) hCorner hRoot)
        rwa [hEnter,hLeave] at path
      have visits (a : SectionPair) (ha : SectionUnmarked (h+1) a) :
          SectionPath (h+1) enter a ∧ SectionPath (h+1) a leave := by
        rcases interior_or_boundary h a ha with ⟨x,hx,eq⟩ | external
        · subst a
          have incoming := shift_path h pos (ih pos (0,0) x hRoot hx)
          have outgoing := shift_path h pos (ih pos x corner hx hCorner)
          rw [hEnter] at incoming
          rw [hLeave] at outgoing
          exact ⟨incoming,outgoing⟩
        · exact even_boundary_paths (h+1) a.1 a.2 (by omega) ha external
      exact (visits s hs).2.trans (cycleBack.trans (visits t ht).1)

private theorem realizes_path {h : ℕ} (hh : 1 ≤ h) {s t : SectionPair}
    (path : SectionPath h s t) :
    Reaches (2*h) (residues (2*h) (s.1,s.2,0)) (residues (2*h) (t.1,t.2,0)) := by
  induction path with
  | refl => exact Reaches.refl _
  | @tail u v _ edge ih =>
      obtain ⟨hu, eq⟩ := edge
      subst v
      exact ih.trans (reaches_even_next h u.1 u.2 hh hu)

/-- The even-modulus hypothesis of the submitted MO-510810 reduction. -/
theorem all_even_wrap_states :
    ∀ (m : ℕ), 1 < m → m % 2 = 0 → ∀ b c : ZMod m, ¬ marked m b.val c.val →
      ∃ k : ℕ, (step m)^[k] (0,0,0) = (b,c,0) := by
  intro m hm even b c hu
  obtain ⟨h, rfl⟩ := (Nat.dvd_iff_mod_eq_zero.mpr even : 2 ∣ m)
  have hh : 1 ≤ h := by omega
  let : NeZero (2*h) := ⟨by omega⟩
  have dst : SectionUnmarked h (b.val,c.val) := ⟨ZMod.val_lt b, ZMod.val_lt c, hu⟩
  have route := even_section_connected h hh (0,0) (b.val,c.val) (zero_unmarked h hh) dst
  simpa [Reaches, residues] using realizes_path hh route

#print axioms all_even_wrap_states

end CycleReturn
