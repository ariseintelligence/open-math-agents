import OddBoundaryPaths
import CycleSplice

namespace CycleReturn

open Function

abbrev OddCell (k : ℕ) := {s : OddPair // OddUnmarked k s.1 s.2}

set_option maxHeartbeats 2500000 in
theorem odd_next_unmarked (k p q : ℕ) (hk : 2 ≤ k) (hu : OddUnmarked k p q) :
    OddUnmarked k (oddNext k p q).1 (oddNext k p q).2 := by
  simp only [OddUnmarked, marked_odd] at hu ⊢
  simp only [oddNext, oddSchedule]
  split_ifs <;> simp at * <;> omega

def oddSuccessor (k : ℕ) (hk : 2 ≤ k) (s : OddCell k) : OddCell k :=
  ⟨oddNext k s.val.1 s.val.2, odd_next_unmarked k _ _ hk s.property⟩

theorem odd_path_of_iterate {k : ℕ} {hk : 2 ≤ k} {s t : OddCell k}
    (route : ∃ n : ℕ, (oddSuccessor k hk)^[n] s = t) :
    OddSectionPath k s.val t.val := by
  obtain ⟨n,rfl⟩ := route
  induction n with
  | zero => exact .refl
  | succ n ih =>
      rw [iterate_succ_apply']
      exact ih.trans (odd_section_step ((oddSuccessor k hk)^[n] s).property rfl)

theorem odd_iterate_of_path {k : ℕ} (hk : 2 ≤ k) {s t : OddCell k}
    (route : OddSectionPath k s.val t.val) :
    ∃ n : ℕ, (oddSuccessor k hk)^[n] s = t := by
  have walk {b : OddPair} (path : OddSectionPath k s.val b) :
      ∃ n : ℕ, ((oddSuccessor k hk)^[n] s).val = b := by
    induction path with
    | refl => exact ⟨0,rfl⟩
    | tail _ edge ih =>
        obtain ⟨n,rfl⟩ := ih
        exact ⟨n+1, by rw [iterate_succ_apply']; exact edge.2.symm⟩
  obtain ⟨n,ending⟩ := walk route
  exact ⟨n,Subtype.ext ending⟩

def oddEmbed (k : ℕ) (s : OddPair) : OddPair :=
  if s = (0,k) then twistedEntry (k+1) else (s.1+1,s.2+1)

private theorem odd_shift_unmarked (k p q : ℕ) (hk : 2 ≤ k) (hp : p ≤ 2*k) (hq : q ≤ 2*k) :
    OddUnmarked (k+1) (p+1) (q+1) ↔
      (p = 2*k ∧ q = k) ∨ (OddUnmarked k p q ∧ ¬ (p = 0 ∧ q = k)) := by
  simp only [OddUnmarked, marked_odd]
  omega

theorem odd_interior_preimage (k : ℕ) (hk : 2 ≤ k) (p q : ℕ)
    (hu : OddUnmarked (k+1) p q) (hp : 0 < p) (hq : 0 < q)
    (hp' : p < 2*(k+1)) (hq' : q < 2*(k+1)) :
    ∃ s : OddCell k, oddEmbed k s.val = (p,q) := by
  have ep : p-1+1 = p := by omega
  have eq : q-1+1 = q := by omega
  have shift := (odd_shift_unmarked k (p-1) (q-1) hk (by omega) (by omega)).mp (by rwa [ep,eq])
  rcases shift with ⟨twistedP,twistedQ⟩ | ⟨ordinary,notTwisted⟩
  · have valid : OddUnmarked k 0 k := by simp [OddUnmarked, marked_odd]; omega
    refine ⟨⟨(0,k),valid⟩,?_⟩
    simp [oddEmbed,twistedEntry]
    omega
  · refine ⟨⟨(p-1,q-1),ordinary⟩,?_⟩
    simp [oddEmbed,notTwisted,ep,eq]

theorem odd_embed_unmarked (k : ℕ) (hk : 2 ≤ k) (s : OddCell k) :
    OddUnmarked (k+1) (oddEmbed k s.val).1 (oddEmbed k s.val).2 := by
  rcases s with ⟨⟨p,q⟩,valid⟩
  by_cases special : p = 0 ∧ q = k
  · simp [oddEmbed,twistedEntry,special,OddUnmarked,marked_odd]
    omega
  · simpa [oddEmbed,special] using (odd_shift_unmarked k p q hk
      (by have := valid.1; omega) (by have := valid.2.1; omega)).mpr (Or.inr ⟨valid,special⟩)

def OddCut (k p q : ℕ) : Prop :=
  (q = 0 ∧ p < k-1) ∨ (p = 0 ∧ q = k-1) ∨ (p = k+1 ∧ q = 2*k) ∨
    (p = k ∧ q = 2*k) ∨ (p = 0 ∧ q = k)

set_option maxHeartbeats 5000000 in
theorem odd_unchanged (k : ℕ) (hk : 2 ≤ k) (s : OddCell k)
    (outside : ¬ OddCut k s.val.1 s.val.2) :
    OddSectionEdge (k+1) (oddEmbed k s.val) (oddEmbed k (oddSuccessor k hk s).val) := by
  refine ⟨odd_embed_unmarked k hk s,?_⟩
  rcases s with ⟨⟨p,q⟩,valid⟩
  change oddEmbed k (oddNext k p q) =
    oddNext (k+1) (oddEmbed k (p,q)).1 (oddEmbed k (p,q)).2
  change ¬ OddCut k p q at outside
  obtain ⟨hp,hq,hu⟩ := valid
  rw [marked_odd] at hu
  have np : p+1 ≠ 0 := by omega
  have nq : q+1 ≠ 0 := by omega
  have last₁ : 2*k+1-1 = 2*k := by omega
  have last₂ : 2*(k+1)+1-1 = 2*k+2 := by omega
  have notTwisted : ¬ (p = 0 ∧ q = k) := by
    intro he
    exact outside (Or.inr (Or.inr (Or.inr (Or.inr he))))
  have notOrigin : ¬ (p = 0 ∧ q = 0) := by
    intro ⟨he₁,he₂⟩
    exact outside (Or.inl ⟨he₂,by omega⟩)
  have notLowPort : ¬ (p = 0 ∧ q+1 = k) := by
    intro ⟨he₁,he₂⟩
    exact outside (Or.inr (Or.inl ⟨he₁,by omega⟩))
  have notCorner : ¬ (p = k+1 ∧ q = 2*k) :=
    fun he => outside (Or.inr (Or.inr (Or.inl he)))
  have notHighPort : ¬ (p = k ∧ q = 2*k) :=
    fun he => outside (Or.inr (Or.inr (Or.inr (Or.inl he))))
  have nlast : q+1 ≠ 2*k+2 := by omega
  have high : (k+1 ≤ p+1) ↔ k ≤ p := by omega
  have mid : (p+1 = k+1) ↔ p = k := by omega
  have highQ : (k+1 < q+1) ↔ k < q := by omega
  have lowerQ : (q+1 < 2*k+2-(p+1)) ↔ q < 2*k-p := by omega
  have lowP : (p+1+1 = k+1) ↔ p+1 = k := by omega
  have lowQ : (q+1+1 = k+1) ↔ q+1 = k := by omega
  have nextQ : (q+1 = p+1+1) ↔ q = p+1 := by omega
  have midQ : (q+1 = k+1) ↔ q = k := by omega
  have pq : (p+1 ≤ q+1) ↔ p ≤ q := by omega
  have qp : (q+1 ≤ p+1) ↔ q ≤ p := by omega
  simp only [oddEmbed, Prod.mk.injEq, notTwisted, if_false, oddNext, oddSchedule,
    last₁,last₂,high,mid,highQ,lowerQ,lowP,lowQ,nextQ,midQ,pq,qp,np,nq,nlast,
    notOrigin,notLowPort,notCorner,notHighPort,false_and,and_false]
  simp only [OddCut] at outside
  split_ifs <;> simp at * <;> omega

#print axioms odd_unchanged

end CycleReturn
