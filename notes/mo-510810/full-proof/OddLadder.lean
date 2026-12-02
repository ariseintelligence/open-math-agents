import OddInterior

namespace CycleReturn

open Function

private def oldA (k : ℕ) (hk : 2 ≤ k) (i : ℕ) (hi : i ≤ k-1) : OddCell k :=
  ⟨(i,0), by simp [OddUnmarked,marked_odd] <;> omega⟩

private def oldB (k : ℕ) (hk : 2 ≤ k) (i : ℕ) (hi : i ≤ k-1) : OddCell k :=
  ⟨(2*k-i,2*k), by simp [OddUnmarked,marked_odd] <;> omega⟩

private def oldC (k : ℕ) (hk : 2 ≤ k) (i : ℕ) (hi : i < k-1) : OddCell k :=
  ⟨(2*k,i+1), by simp [OddUnmarked,marked_odd] <;> omega⟩

private def oldL (k : ℕ) (hk : 2 ≤ k) : OddCell k :=
  ⟨(0,k-1), by simp [OddUnmarked,marked_odd] <;> omega⟩

private def oldU (k : ℕ) (hk : 2 ≤ k) : OddCell k :=
  ⟨(k,2*k), by simp [OddUnmarked,marked_odd] <;> omega⟩

private def oldD (k : ℕ) (hk : 2 ≤ k) : OddCell k :=
  ⟨(0,k), by simp [OddUnmarked,marked_odd] <;> omega⟩

private def oldV (k : ℕ) (hk : 2 ≤ k) : OddCell k :=
  ⟨(k,2*k-1), by simp [OddUnmarked,marked_odd] <;> omega⟩

private abbrev oldCorner (k : ℕ) (hk : 2 ≤ k) := oldB k hk (k-1) le_rfl

local macro "old_edge" : tactic => `(tactic|
  (apply Subtype.ext
   simp only [oldA,oldB,oldC,oldL,oldU,oldD,oldV,oddSuccessor,oddNext,oddSchedule]
   split_ifs <;> simp at * <;> omega))

private theorem oldA_to_B (k : ℕ) (hk : 2 ≤ k) (i : ℕ) (hi : i < k-1) :
    oddSuccessor k hk (oldA k hk i (by omega)) = oldB k hk i (by omega) := by old_edge

private theorem oldB_to_C (k : ℕ) (hk : 2 ≤ k) (i : ℕ) (hi : i < k-1) :
    oddSuccessor k hk (oldB k hk i (by omega)) = oldC k hk i hi := by
  apply Subtype.ext
  have last : 2*k+1-1 = 2*k := by omega
  have high : k ≤ 2*k-i := by omega
  have mid : 2*k-i ≠ k := by omega
  have corner : 2*k-i ≠ k+1 := by omega
  have hq : 2*k ≠ k := by omega
  have hpq : 2*k-i ≤ 2*k := by omega
  have u : k < 2*k := by omega
  have below : ¬ 2*k < 2*k-(2*k-i) := by omega
  simp [oldB,oldC,oddSuccessor,oddNext,oddSchedule,last,high,mid,corner,hq,hpq,u,below]
  omega

private theorem oldC_to_A (k : ℕ) (hk : 2 ≤ k) (i : ℕ) (hi : i < k-1) :
    oddSuccessor k hk (oldC k hk i hi) = oldA k hk (i+1) (by omega) := by
  apply Subtype.ext
  have last : 2*k+1-1 = 2*k := by omega
  have high : k ≤ 2*k := by omega
  have mid : 2*k ≠ k := by omega
  have corner : 2*k ≠ k+1 := by omega
  have hq : i+1 ≠ k := by omega
  have u : ¬ k < i+1 := by omega
  simp [oldC,oldA,oddSuccessor,oddNext,oddSchedule,last,high,mid,corner,hq,u]

private theorem oldL_to_corner (k : ℕ) (hk : 2 ≤ k) :
    oddSuccessor k hk (oldL k hk) = oldCorner k hk := by old_edge

private theorem oldCorner_to_U (k : ℕ) (hk : 2 ≤ k) :
    oddSuccessor k hk (oldCorner k hk) = oldU k hk := by old_edge

private theorem oldU_to_D (k : ℕ) (hk : 2 ≤ k) :
    oddSuccessor k hk (oldU k hk) = oldD k hk := by old_edge

private theorem oldD_to_V (k : ℕ) (hk : 2 ≤ k) :
    oddSuccessor k hk (oldD k hk) = oldV k hk := by old_edge

private theorem ladder_avoids (k : ℕ) (hk : 2 ≤ k) (i : ℕ) (hi : i < k-1) :
    let good := fun x : OddCell k => x ≠ oldL k hk ∧ x ≠ oldV k hk
    good (oldA k hk i (by omega)) ∧ good (oldB k hk i (by omega)) ∧
      good (oldC k hk i hi) := by
  dsimp
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> intro equal
  all_goals
    have e := congrArg Subtype.val equal
    simp [oldA,oldB,oldC,oldL,oldV] at e
    omega

private theorem ladder_endpoint_avoids (k : ℕ) (hk : 2 ≤ k) (i : ℕ) (hi : i ≤ k-1) :
    oldA k hk i hi ≠ oldL k hk ∧ oldA k hk i hi ≠ oldV k hk := by
  constructor <;> intro equal
  all_goals
    have e := congrArg Subtype.val equal
    simp [oldA,oldL,oldV] at e
    omega

private theorem old_ladder (k : ℕ) (hk : 2 ≤ k) (d i : ℕ) (hi : i+d ≤ k-1) :
    OrbitSegment (oddSuccessor k hk) (fun x => x ≠ oldL k hk ∧ x ≠ oldV k hk)
      (oldA k hk i (by omega)) (oldA k hk (i+d) hi) := by
  induction d generalizing i with
  | zero => exact .refl (ladder_endpoint_avoids k hk i (by omega))
  | succ d ih =>
      have ii : i < k-1 := by omega
      have ⟨okA,okB,okC⟩ := ladder_avoids k hk i ii
      have stepA := OrbitSegment.single (allowed := fun x => x ≠ oldL k hk ∧ x ≠ oldV k hk) (oldA_to_B k hk i ii) okA okB
      have stepB := OrbitSegment.single (allowed := fun x => x ≠ oldL k hk ∧ x ≠ oldV k hk) (oldB_to_C k hk i ii) okB okC
      have stepC := OrbitSegment.single (allowed := fun x => x ≠ oldL k hk ∧ x ≠ oldV k hk) (oldC_to_A k hk i ii) okC
        (ladder_endpoint_avoids k hk (i+1) (by omega))
      have rest := ih (i+1) (by omega)
      have sameEnd : oldA k hk (i+1+d) (by omega) = oldA k hk (i+(d+1)) (by omega) := by
        apply Subtype.ext
        simp [oldA] <;> omega
      rw [sameEnd] at rest
      exact stepA.trans (stepB.trans (stepC.trans rest))

private theorem oddCut_cases (k : ℕ) (hk : 2 ≤ k) (s : OddCell k)
    (hs : OddCut k s.val.1 s.val.2) :
    (∃ i, ∃ hi : i < k-1, s = oldA k hk i (by omega)) ∨ s = oldL k hk ∨
      s = oldCorner k hk ∨ s = oldU k hk ∨ s = oldD k hk := by
  rcases s with ⟨⟨p,q⟩,valid⟩
  change OddCut k p q at hs
  rcases hs with ⟨rfl,hi⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inl ⟨p,hi,rfl⟩
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl (Subtype.ext (by simp [oldB] <;> omega))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))


private theorem segment_mono {α : Type*} {f : α → α} {P Q : α → Prop}
    {a b : α} (walk : OrbitSegment f P a b) (implies : ∀ x, P x → Q x) :
    OrbitSegment f Q a b := by
  obtain ⟨n,finish,visits⟩ := walk
  exact ⟨n,finish,fun j hj => implies _ (visits j hj)⟩

private theorem special_routes (k : ℕ) (hk : 2 ≤ k) :
    let good := fun x : OddCell k => 0 < x.val.2
    let f := oddSuccessor k hk
    OrbitSegment f good (oldL k hk) (oldCorner k hk) ∧
      OrbitSegment f good (oldCorner k hk) (oldU k hk) ∧
      OrbitSegment f good (oldU k hk) (oldD k hk) ∧
      OrbitSegment f good (oldD k hk) (oldV k hk) := by
  dsimp only
  refine ⟨.single (oldL_to_corner k hk) ?_ ?_, .single (oldCorner_to_U k hk) ?_ ?_,
    .single (oldU_to_D k hk) ?_ ?_, .single (oldD_to_V k hk) ?_ ?_⟩
  all_goals simp [oldL,oldB,oldU,oldD,oldV] <;> omega

private theorem odd_two_gaps (k : ℕ) (hk : 2 ≤ k)
    (connected : ∀ a b, ∃ n : ℕ, (oddSuccessor k hk)^[n] a = b) :
    let image := fun s : OddCell k => oddEmbed k s.val
    OddSectionPath (k+1) (image (oldA k hk (k-1) le_rfl)) (image (oldL k hk)) ∧
      OddSectionPath (k+1) (image (oldV k hk)) (image (oldA k hk 0 (by omega))) := by
  let f := oddSuccessor k hk
  let image := fun s : OddCell k => oddEmbed k s.val
  let a := oldA k hk 0 (by omega)
  let e := oldA k hk (k-1) le_rfl
  let l := oldL k hk
  let v := oldV k hk
  have injective := single_orbit_injective f connected
  have ⟨lc,cu,ud,dv⟩ := special_routes k hk
  have diffE (x : OddCell k) (hx : 0 < x.val.2) : x ≠ e := by
    intro h
    simp [h,e,oldA] at hx
  have diffA (x : OddCell k) (hx : 0 < x.val.2) : x ≠ a := by
    intro h
    simp [h,a,oldA] at hx
  have lPositive : 0 < l.val.2 := by simp [l,oldL]; omega
  change OddSectionPath (k+1) (image e) (image l) ∧
    OddSectionPath (k+1) (image v) (image a)
  constructor
  · apply preserve_first_passage f injective _ image e l (connected e l)
    intro x
    by_cases cut : OddCut k x.val.1 x.val.2
    · right
      rcases oddCut_cases k hk x cut with ⟨i,hi,rfl⟩ | rfl | rfl | rfl | rfl
      · left
        constructor
        · intro eq
          have first := congrArg (fun c : OddCell k => c.val.1) eq
          simp [e,oldA] at first
          omega
        · have path := old_ladder k hk (k-1-i) i (by omega)
          have sameEnd : oldA k hk (i+(k-1-i)) (by omega) = e := by
            apply Subtype.ext
            simp [oldA,e] <;> omega
          rw [sameEnd] at path
          exact segment_mono path (fun _ h => h.1)
      · exact Or.inr (.refl (diffE _ lPositive))
      · exact Or.inr (segment_mono lc diffE)
      · exact Or.inr (segment_mono (lc.trans cu) diffE)
      · exact Or.inr (segment_mono (lc.trans (cu.trans ud)) diffE)
    · exact Or.inl (odd_unchanged k hk x cut)
  · apply preserve_first_passage f injective _ image v a (connected v a)
    intro x
    by_cases cut : OddCut k x.val.1 x.val.2
    · right
      rcases oddCut_cases k hk x cut with ⟨i,hi,rfl⟩ | rfl | rfl | rfl | rfl
      · right
        have path := old_ladder k hk i 0 (by omega)
        simpa [a] using segment_mono path (fun _ h => h.2)
      · left
        refine ⟨?_,segment_mono (lc.trans (cu.trans (ud.trans dv))) diffA⟩
        intro eq
        have eq' := congrArg (fun c : OddCell k => c.val.1) eq
        simp [oldL,oldV,v] at eq'
        omega
      · left
        refine ⟨?_,segment_mono (cu.trans (ud.trans dv)) diffA⟩
        intro eq
        have eq' := congrArg (fun c : OddCell k => c.val.1) eq
        simp [oldB,oldV,v] at eq'
        omega
      · left
        refine ⟨?_,segment_mono (ud.trans dv) diffA⟩
        intro eq
        have eq' := congrArg (fun c : OddCell k => c.val.2) eq
        simp [oldU,oldV,v] at eq'
        omega
      · left
        refine ⟨?_,segment_mono dv diffA⟩
        intro eq
        have eq' := congrArg (fun c : OddCell k => c.val.1) eq
        simp [oldD,oldV,v] at eq'
        omega
    · exact Or.inl (odd_unchanged k hk x cut)

private def newA (i : ℕ) : OddPair := (i+1,1)
private def newB (k i : ℕ) : OddPair := (2*k-i+1,2*k+1)
private def newC (k i : ℕ) : OddPair := (2*k+1,i+2)

private theorem image_A (k : ℕ) (hk : 2 ≤ k) (i : ℕ) (hi : i ≤ k-1) :
    oddEmbed k (oldA k hk i hi).val = newA i := by
  simp [oddEmbed,oldA,newA,show 0 ≠ k by omega]

private theorem image_B (k : ℕ) (hk : 2 ≤ k) (i : ℕ) (hi : i ≤ k-1) :
    oddEmbed k (oldB k hk i hi).val = newB k i := by
  simp [oddEmbed,oldB,newB,show 2*k-i ≠ 0 by omega]

private theorem image_L (k : ℕ) (hk : 2 ≤ k) :
    oddEmbed k (oldL k hk).val = lowEntry (k+1) := by
  simp [oddEmbed,oldL,lowEntry,show k-1 ≠ k by omega]
  omega

private theorem image_U (k : ℕ) (hk : 2 ≤ k) :
    oddEmbed k (oldU k hk).val = upperEntry (k+1) := by
  simp [oddEmbed,oldU,upperEntry,show k ≠ 0 by omega]
  omega

private theorem image_D (k : ℕ) (hk : 2 ≤ k) :
    oddEmbed k (oldD k hk).val = twistedEntry (k+1) := by
  simp [oddEmbed,oldD]

private theorem image_V (k : ℕ) (hk : 2 ≤ k) :
    oddEmbed k (oldV k hk).val = lowExit (k+1) := by
  simp [oddEmbed,oldV,lowExit,show k ≠ 0 by omega]
  omega

local macro "new_edge" : tactic => `(tactic|
  (apply odd_section_step
   · simp [OddUnmarked,marked_odd] <;> omega
   · simp only [oddNext,oddSchedule]
     split_ifs <;> simp at * <;> omega))

private theorem newA_to_B (k : ℕ) (hk : 2 ≤ k) (i : ℕ) (hi : i < k-1) :
    OddSectionPath (k+1) (newA i) (newB k (i+1)) := by
  unfold newA newB
  new_edge

private theorem newB_to_C (k : ℕ) (hk : 2 ≤ k) (i : ℕ) (hi : i < k-1) :
    OddSectionPath (k+1) (newB k i) (newC k i) := by
  unfold newB newC
  new_edge

private theorem newC_to_A (k : ℕ) (hk : 2 ≤ k) (i : ℕ) (hi : i < k-1) :
    OddSectionPath (k+1) (newC k i) (newA (i+1)) := by
  unfold newC newA
  new_edge

private theorem newCorner_to_D (k : ℕ) (hk : 2 ≤ k) :
    OddSectionPath (k+1) (newB k (k-1)) (twistedEntry (k+1)) := by
  unfold newB twistedEntry
  new_edge

private theorem new_strand_step (k : ℕ) (hk : 2 ≤ k) (i : ℕ) (hi : i < k-1) :
    OddSectionPath (k+1) (newA i)
      (if i+2 = k then upperEntry (k+1) else newA (i+2)) := by
  have first := newA_to_B k hk i hi
  by_cases atEnd : i+2 = k
  · rw [if_pos atEnd]
    rw [show i+1 = k-1 by omega] at first
    exact first.trans ((newCorner_to_D k hk).trans (odd_short_boundary_route (k+1) (by omega)))
  · rw [if_neg atEnd]
    exact first.trans ((newB_to_C k hk (i+1) (by omega)).trans
      (newC_to_A k hk (i+1) (by omega)))

private theorem new_strand (k : ℕ) (hk : 2 ≤ k) (d i : ℕ)
    (hi : i < k) (bound : i+2*d ≤ k) :
    OddSectionPath (k+1) (newA i)
      (if i+2*d = k then upperEntry (k+1) else newA (i+2*d)) := by
  induction d generalizing i with
  | zero => simpa [show i ≠ k by omega] using (Relation.ReflTransGen.refl :
      OddSectionPath (k+1) (newA i) (newA i))
  | succ d ih =>
      have first := new_strand_step k hk i (by omega)
      by_cases ends : i+2 = k
      · have dZero : d = 0 := by omega
        subst d
        simpa using first
      · rw [if_neg ends] at first
        have rest := ih (i+2) (by omega) (by omega)
        simpa only [show i+2+2*d = i+2*(d+1) by omega] using first.trans rest

private theorem B_zero_is_exit (k : ℕ) : newB k 0 = upperExit (k+1) := by
  simp [newB,upperExit]
  omega

/-- The two reconnected paths have the old endpoints in either parity. -/
private theorem odd_new_paths (k : ℕ) (hk : 2 ≤ k) :
    OddSectionPath (k+1) (newA 0) (newA (k-1)) ∧
      OddSectionPath (k+1) (lowEntry (k+1)) (lowExit (k+1)) ∧
      (OddSectionPath (k+1) (newA 0) (upperEntry (k+1)) ∨
        OddSectionPath (k+1) (lowEntry (k+1)) (upperEntry (k+1))) ∧
      (OddSectionPath (k+1) (upperEntry (k+1)) (newB k 0) ∨
        OddSectionPath (k+1) (lowEntry (k+1)) (newB k 0)) := by
  have routes := odd_long_boundary_routes (k+1) (by omega)
  have bToA := (newB_to_C k hk 0 (by omega)).trans (newC_to_A k hk 0 (by omega))
  rw [← B_zero_is_exit] at routes
  by_cases even : (k+1)%2 = 0
  · rw [if_pos even] at routes
    have zeroToE := new_strand k hk ((k-1)/2) 0 (by omega) (by omega)
    have oneToU := new_strand k hk ((k-1)/2) 1 (by omega) (by omega)
    rw [show 0+2*((k-1)/2) = k-1 by omega, if_neg (by omega)] at zeroToE
    rw [show 1+2*((k-1)/2) = k by omega, if_pos rfl] at oneToU
    have lToU := routes.1.trans (bToA.trans oneToU)
    exact ⟨zeroToE,lToU.trans routes.2,Or.inr lToU,Or.inr routes.1⟩
  · rw [if_neg even] at routes
    have zeroToU := new_strand k hk (k/2) 0 (by omega) (by omega)
    have oneToE := new_strand k hk ((k-2)/2) 1 (by omega) (by omega)
    rw [show 0+2*(k/2) = k by omega, if_pos rfl] at zeroToU
    rw [show 1+2*((k-2)/2) = k-1 by omega, if_neg (by omega)] at oneToE
    exact ⟨zeroToU.trans (routes.2.trans (bToA.trans oneToE)),routes.1,
      Or.inl zeroToU,Or.inl routes.2⟩

private theorem connected_of_coverage {α : Type*} (f : α → α) (a : α)
    (covers : ∀ s, ∃ n : ℕ, f^[n] a = s) (loops : ∃ n : ℕ, f^[n] (f a) = a) :
    ∀ s t, ∃ n : ℕ, f^[n] s = t := by
  have returns (j : ℕ) : ∃ n : ℕ, f^[n] (f^[j] a) = a := by
    induction j with
    | zero => exact ⟨0,rfl⟩
    | succ j ih =>
        rw [iterate_succ_apply']
        obtain ⟨n,returns⟩ := ih
        cases n with
        | zero =>
            have h : f^[j] a = a := returns
            rw [h]
            exact loops
        | succ n =>
            exact ⟨n, by simpa only [iterate_succ_apply] using returns⟩
  intro s t
  obtain ⟨j,rfl⟩ := covers s
  obtain ⟨m,hm⟩ := returns j
  obtain ⟨n,hn⟩ := covers t
  exact ⟨n+m,by rw [iterate_add_apply,hm,hn]⟩

private theorem odd_connected_succ (k : ℕ) (hk : 2 ≤ k)
    (oldConnected : ∀ a b, ∃ n : ℕ, (oddSuccessor k hk)^[n] a = b) :
    ∀ a b, ∃ n : ℕ, (oddSuccessor (k+1) (by omega))^[n] a = b := by
  let f := oddSuccessor k hk
  let a := oldA k hk 0 (by omega)
  let root : OddCell (k+1) := ⟨newA 0, by
    change OddUnmarked (k+1) 1 1
    simp [OddUnmarked,marked_odd] <;> omega⟩
  have hf : 2 ≤ k+1 := by omega
  have ⟨eToL,vToA⟩ : OddSectionPath (k+1) (newA (k-1)) (lowEntry (k+1)) ∧
      OddSectionPath (k+1) (lowExit (k+1)) (newA 0) := by
    simpa only [image_A,image_L,image_V] using odd_two_gaps k hk oldConnected
  obtain ⟨aToE,lToV,uRoute,bRoute⟩ := odd_new_paths k hk
  have aToL := aToE.trans eToL
  have aToV := aToL.trans lToV
  have aToU : OddSectionPath (k+1) (newA 0) (upperEntry (k+1)) :=
    uRoute.elim id (aToL.trans ·)
  have aToB0 : OddSectionPath (k+1) (newA 0) (newB k 0) :=
    bRoute.elim (aToU.trans ·) (aToL.trans ·)
  have atA (i : ℕ) (hi : i ≤ k-1) : OddSectionPath (k+1) (newA 0) (newA i) := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
        rcases i with _ | _ | i
        · exact .refl
        · exact aToB0.trans ((newB_to_C k hk 0 (by omega)).trans (newC_to_A k hk 0 (by omega)))
        · have route := new_strand_step k hk i (by omega)
          rw [if_neg (by omega)] at route
          exact (ih i (by omega) (by omega)).trans route
  have atB (i : ℕ) (hi : i ≤ k-1) : OddSectionPath (k+1) (newA 0) (newB k i) := by
    cases i with
    | zero => exact aToB0
    | succ i => exact (atA i (by omega)).trans (newA_to_B k hk i (by omega))
  have aToD := (atB (k-1) le_rfl).trans (newCorner_to_D k hk)
  have copied (x : OddCell k) : OddSectionPath (k+1) (newA 0) (oddEmbed k x.val) := by
    obtain ⟨n,rfl⟩ := oldConnected a x
    induction n with
    | zero =>
        simpa only [iterate_zero_apply,id_eq,a,image_A] using
          (Relation.ReflTransGen.refl : OddSectionPath (k+1) (newA 0) (newA 0))
    | succ n ih =>
        rw [iterate_succ_apply']
        let y := f^[n] a
        change OddSectionPath (k+1) (newA 0) (oddEmbed k (f y).val)
        by_cases cut : OddCut k y.val.1 y.val.2
        · rcases oddCut_cases k hk y cut with ⟨i,hi,eq⟩ | eq | eq | eq | eq
          · rw [eq, show f (oldA k hk i (by omega)) = _ from oldA_to_B k hk i hi, image_B]
            exact atB i (by omega)
          · rw [eq, show f (oldL k hk) = _ from oldL_to_corner k hk, image_B]
            exact atB (k-1) le_rfl
          · rw [eq, show f (oldCorner k hk) = _ from oldCorner_to_U k hk, image_U]
            exact aToU
          · rw [eq, show f (oldU k hk) = _ from oldU_to_D k hk, image_D]
            exact aToD
          · rw [eq, show f (oldD k hk) = _ from oldD_to_V k hk, image_V]
            exact aToV
        · exact ih.tail (odd_unchanged k hk y cut)
  have cover (x : OddCell (k+1)) : OddSectionPath (k+1) root.val x.val := by
    rcases x with ⟨⟨p,q⟩,unmarked⟩
    change OddUnmarked (k+1) p q at unmarked
    change OddSectionPath (k+1) (newA 0) (p,q)
    by_cases outer : p = 0 ∨ q = 0 ∨ p = 2*(k+1) ∨ q = 2*(k+1)
    · rcases odd_boundary_covered _ p q (by omega) unmarked outer with l | u | d
      · exact aToL.trans l
      · exact aToU.trans u
      · exact aToD.trans d
    · have hp := unmarked.1
      have hq := unmarked.2.1
      obtain ⟨old,eq⟩ := odd_interior_preimage k hk p q unmarked
        (by omega) (by omega) (by omega) (by omega)
      rw [← eq]
      exact copied old
  let landmark : OddCell (k+1) := ⟨newA (k-1), by
    change OddUnmarked (k+1) (k-1+1) 1
    simp [OddUnmarked,marked_odd] <;> omega⟩
  let g := oddSuccessor (k+1) hf
  have back : ∃ n : ℕ, g^[n] landmark = root :=
    odd_iterate_of_path hf (eToL.trans (lToV.trans vToA))
  have loop : ∃ n : ℕ, g^[n] (g root) = root := by
    obtain ⟨m, hm⟩ := odd_iterate_of_path hf (s := root) (t := landmark) aToE
    cases m with
    | zero =>
        have impossible := congrArg (fun x : OddCell (k+1) => x.val.1) hm
        change (0+1 : ℕ) = k-1+1 at impossible
        omega
    | succ m =>
        obtain ⟨n,hn⟩ := back
        rw [iterate_succ_apply] at hm
        exact ⟨n+m,by rw [iterate_add_apply,hm,hn]⟩
  exact connected_of_coverage g root (fun x => odd_iterate_of_path hf (cover x)) loop

private theorem raw_value_iterate (h : ℕ) (hh : 2 ≤ h) (s : OddCell h) (n : ℕ) :
    ((oddSuccessor h hh)^[n] s).val =
      (fun u : OddPair => oddNext h u.1 u.2)^[n] s.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [iterate_succ_apply']
      change oddNext h (((oddSuccessor h hh)^[n] s).val).1
        (((oddSuccessor h hh)^[n] s).val).2 = _
      rw [ih]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
private theorem base_five_data :
    (∀ p q : Fin 5, OddUnmarked 2 p.val q.val → ∃ n : Fin 25,
      (fun u : OddPair => oddNext 2 u.1 u.2)^[n.val] (0,0) = (p.val,q.val)) ∧
      (∃ n : Fin 25, 0 < n.val ∧ (fun u : OddPair => oddNext 2 u.1 u.2)^[n.val] (0,0) = (0,0)) := by
  simp only [OddUnmarked,marked_odd]
  decide

private theorem base_five_connected :
    ∀ a b : OddCell 2, ∃ n : ℕ, (oddSuccessor 2 (by decide))^[n] a = b := by
  let root : OddCell 2 := ⟨(0,0),by unfold OddUnmarked; decide⟩
  let f := oddSuccessor 2 (by decide)
  apply connected_of_coverage f root
  · rintro ⟨⟨p,q⟩,unmarked⟩
    obtain ⟨n,hn⟩ := base_five_data.1 ⟨p,unmarked.1⟩ ⟨q,unmarked.2.1⟩ unmarked
    exact ⟨n.val, Subtype.ext ((raw_value_iterate 2 (by decide) root n.val).trans hn)⟩
  · obtain ⟨n,pos,hn⟩ := base_five_data.2
    have hit : f^[n.val] root = root := Subtype.ext ((raw_value_iterate 2 (by decide) root n.val).trans hn)
    have index : n.val = (n.val-1)+1 := by omega
    conv at hit => lhs; rw [index,iterate_succ_apply]
    exact ⟨n.val-1,hit⟩

theorem all_odd_sections_connected (h : ℕ) (hh : 2 ≤ h) :
    ∀ a b, ∃ n : ℕ, (oddSuccessor h hh)^[n] a = b := by
  have main (k : ℕ) : ∀ a b, ∃ n : ℕ, (oddSuccessor (k+2) (by omega))^[n] a = b := by
    induction k with
    | zero => exact base_five_connected
    | succ k ih => exact odd_connected_succ (k+2) (by omega) ih
  have eq : h = h-2+2 := by omega
  cases h with
  | zero => omega
  | succ h =>
      cases h with
      | zero => omega
      | succ k => exact main k

#print axioms all_odd_sections_connected
end CycleReturn
