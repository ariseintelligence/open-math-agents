import ComplementaryPathRows

namespace NonorthogonalSums

variable {p r : ℕ}

private theorem pathSwap_projection {v : CrossedSide p r} {E : Set (CrossedGrid p r)}
    {pos : CrossedGrid p r → Prop} (hE : ∀ x ∈ E,pathR x.1 = 0)
    {x : CrossedGrid p r} (hx : x ∈ pathSwap v pos '' E) :
    pathR x.1 = pathR v ∨ pathR x.1 = -pathR v := by
  rcases pathSwap_mem.mp hx with ⟨h,_⟩ | ⟨h,_⟩
  · have he := hE _ h
    change pathR (x.1-v) = 0 at he
    rw [map_sub] at he
    exact Or.inl (sub_eq_zero.mp he)
  · have he := hE _ h
    change pathR (x.1+v) = 0 at he
    rw [map_add] at he
    exact Or.inr (eq_neg_of_add_eq_zero_left he)

private def previousPathRow (positive : Bool) (t v : CrossedSide p r) :=
  if positive then t-v else t+v

private theorem previousPathRow_zero {t v : CrossedSide p r} {positive : Bool}
    (h : pathR t = if positive then pathR v else -pathR v) :
    pathR (previousPathRow positive t v) = 0 := by
  cases positive <;> simp [previousPathRow,map_add,map_sub] at h ⊢ <;> rw [h] <;> simp

private theorem pathSwap_row_view {v t : CrossedSide p r} {positive : Bool}
    {E : Set (CrossedGrid p r)} {pos : CrossedGrid p r → Prop}
    (hE : ∀ x ∈ E,pathR x.1 = 0) (hne : -pathR v ≠ pathR v)
    (ht : pathR t = if positive then pathR v else -pathR v) (s : CrossedSide p r) :
    (t,s) ∈ pathSwap v pos '' E ↔
      (previousPathRow positive t v,s) ∈ E ∧
        (if positive then pos (previousPathRow positive t v,s) else ¬ pos (previousPathRow positive t v,s)) := by
  rw [pathSwap_mem]
  cases positive
  · have ht' : pathR t = -pathR v := ht
    have hBad : (t,s)-(v,0) ∉ E := by
      intro h
      have he := hE _ h
      change pathR (t-v) = 0 at he
      rw [map_sub] at he
      exact hne (ht'.symm.trans (sub_eq_zero.mp he))
    have hs : (t,s)+(v,0) = (t+v,s) := Prod.ext rfl (add_zero _)
    simp only [hBad,false_and,false_or,hs,previousPathRow,Bool.false_eq_true,if_false]
  · have ht' : pathR t = pathR v := ht
    have hBad : (t,s)+(v,0) ∉ E := by
      intro h
      have he := hE _ h
      change pathR (t+v) = 0 at he
      rw [map_add] at he
      exact hne ((eq_neg_of_add_eq_zero_left he).symm.trans ht')
    have hs : (t,s)-(v,0) = (t-v,s) := Prod.ext rfl (sub_zero _)
    simp only [hBad,false_and,or_false,hs,previousPathRow,if_true]

private theorem axis_slot_tag [Fact (2 < r)] (positive : Bool) (value : ZMod r)
    (hValue : value = 1 ∨ value = -1) :
    (if positive then value = 1 else value ≠ 1) ↔
      (if positive then (1 : ZMod r) else -1) = value := by
  have hSign : (-1 : ZMod r) ≠ 1 := ZMod.neg_one_ne_one
  cases positive <;> rcases hValue with he | he <;> simp [he,hSign,hSign.symm]

private theorem pathFirst_row_slots [Fact (2 < r)] (c : Grid p → Grid p) (hc : c 0 = 0)
    (t : CrossedSide p r) (positive : Bool)
    (ht : pathR t = if positive then (1,0) else (-1,0)) :
    let base := previousPathRow positive t crossAxis₁
    let tag : ZMod r := if positive then 1 else -1
    let a := c (pathP base)
    ∀ k x : CrossedPair p r,
      (t,(k,x)) ∈ pathSwap crossAxis₁ pathPositiveFirst '' pathOriginFirst c ↔
        (if pathP base = 0 then k.1 = 0 else k.1 = a.1 ∧ a.1 ≠ 0) ∧
          ((pathP base = 0 ∧ x.1 = 0 ∧ x.2 ≠ 0 ∧ tag = slotSide p x.2) ∨
            (pathP base ≠ 0 ∧ x.1 = a.2 ∧ tag = 1)) := by
  classical
  dsimp only
  let base := previousPathRow positive t crossAxis₁
  have hAxis : pathR (crossAxis₁ : CrossedSide p r) = (1,0) := rfl
  have ht' : pathR t = if positive then pathR (crossAxis₁ : CrossedSide p r) else -pathR (crossAxis₁ : CrossedSide p r) := by
    cases positive <;> simpa only [hAxis,Prod.neg_mk,neg_zero] using ht
  have hSign : (-1 : ZMod r) ≠ 1 := ZMod.neg_one_ne_one
  have he : -pathR (crossAxis₁ : CrossedSide p r) ≠ pathR (crossAxis₁ : CrossedSide p r) :=
    fun h => hSign (congrArg Prod.fst h)
  have h0 : pathR base = 0 := previousPathRow_zero ht'
  intro k x
  rw [pathSwap_row_view (fun _ h => h.1.1) he ht']
  change ((base,(k,x)) ∈ pathOriginFirst c ∧
      (if positive then pathPositiveFirst (base,(k,x)) else ¬ pathPositiveFirst (base,(k,x)))) ↔
    (if pathP base = 0 then k.1 = 0 else k.1 = (c (pathP base)).1 ∧ (c (pathP base)).1 ≠ 0) ∧
      ((pathP base = 0 ∧ x.1 = 0 ∧ x.2 ≠ 0 ∧
        (if positive then (1 : ZMod r) else -1) = slotSide p x.2) ∨
        (pathP base ≠ 0 ∧ x.1 = (c (pathP base)).2 ∧ (if positive then (1 : ZMod r) else -1) = 1))
  have hpX : pathP ((k,x) : CrossedSide p r) = (k.1,x.1) := rfl
  have hrX : pathR ((k,x) : CrossedSide p r) = (k.2,x.2) := rfl
  by_cases hb : pathP base = 0
  · have hv := axis_slot_tag (r := r) positive (slotSide p x.2) (slotSide_sign _)
    have hV : (if positive then pathPositiveFirst (base,(k,x)) else ¬ pathPositiveFirst (base,(k,x))) ↔
        (if positive then (1 : ZMod r) else -1) = slotSide p x.2 := by
      simpa only [pathPositiveFirst,hb,ne_self_iff_false,false_or,hrX] using hv
    rw [hV]
    simp only [pathOriginFirst,Set.mem_ofPred_eq,pathOrigin,pathChooseFirst,h0,hb,hc,if_true,
      true_and,ne_self_iff_false,false_or,false_and,or_false,hpX,hrX]
    simp only [Prod.ext_iff,Prod.fst_zero,Prod.snd_zero,ne_eq,not_and_or]
    tauto
  · simp only [pathOriginFirst,Set.mem_ofPred_eq,pathOrigin,pathChooseFirst,pathPositiveFirst,
      h0,ne_eq,hb,if_false,true_and,true_or,false_and,false_or,not_false_eq_true,hpX]
    cases positive
    · simp [hSign]
    · by_cases hEq : k.1 = (c (pathP base)).1
      · simp [Prod.ext_iff,hEq,and_comm,and_assoc]
      · simp [Prod.ext_iff,hEq]

private theorem pathSecond_row_slots [Fact (2 < r)] (c : Grid p → Grid p) (hc : c 0 = 0)
    (t : CrossedSide p r) (positive : Bool)
    (ht : pathR t = if positive then (0,1) else (0,-1)) :
    let base := previousPathRow positive t crossAxis₂
    let tag : ZMod r := if positive then 1 else -1
    let a := c (pathP base)
    ∀ k x : CrossedPair p r,
      (t,(x,k)) ∈ pathSwap crossAxis₂ pathPositiveSecond '' pathOriginSecond c ↔
        (if pathP base = 0 then k.1 = 0 ∧ k.2 = 0 else k.1 = a.2 ∧ a.1 = 0) ∧
          ((pathP base = 0 ∧ x.1 = 0 ∧ x.2 ≠ 0 ∧ tag = slotSide p x.2) ∨
            (pathP base ≠ 0 ∧ x.1 = a.1 ∧ tag = 1)) := by
  classical
  dsimp only
  let base := previousPathRow positive t crossAxis₂
  have hAxis : pathR (crossAxis₂ : CrossedSide p r) = (0,1) := rfl
  have ht' : pathR t = if positive then pathR (crossAxis₂ : CrossedSide p r) else -pathR (crossAxis₂ : CrossedSide p r) := by
    cases positive <;> simpa only [hAxis,Prod.neg_mk,neg_zero] using ht
  have hSign : (-1 : ZMod r) ≠ 1 := ZMod.neg_one_ne_one
  have he : -pathR (crossAxis₂ : CrossedSide p r) ≠ pathR (crossAxis₂ : CrossedSide p r) :=
    fun h => hSign (congrArg Prod.snd h)
  have h0 : pathR base = 0 := previousPathRow_zero ht'
  intro k x
  rw [pathSwap_row_view (fun _ h => h.1.1) he ht']
  change ((base,(x,k)) ∈ pathOriginSecond c ∧
      (if positive then pathPositiveSecond (base,(x,k)) else ¬ pathPositiveSecond (base,(x,k)))) ↔
    (if pathP base = 0 then k.1 = 0 ∧ k.2 = 0 else k.1 = (c (pathP base)).2 ∧ (c (pathP base)).1 = 0) ∧
      ((pathP base = 0 ∧ x.1 = 0 ∧ x.2 ≠ 0 ∧
        (if positive then (1 : ZMod r) else -1) = slotSide p x.2) ∨
        (pathP base ≠ 0 ∧ x.1 = (c (pathP base)).1 ∧ (if positive then (1 : ZMod r) else -1) = 1))
  have hpX : pathP ((x,k) : CrossedSide p r) = (x.1,k.1) := rfl
  have hrX : pathR ((x,k) : CrossedSide p r) = (x.2,k.2) := rfl
  by_cases hb : pathP base = 0
  · have hv := axis_slot_tag (r := r) positive (slotSide p x.2) (slotSide_sign _)
    have hV : (if positive then pathPositiveSecond (base,(x,k)) else ¬ pathPositiveSecond (base,(x,k))) ↔
        (if positive then (1 : ZMod r) else -1) = slotSide p x.2 := by
      simpa only [pathPositiveSecond,hb,ne_self_iff_false,false_or,hrX] using hv
    rw [hV]
    simp only [pathOriginSecond,Set.mem_ofPred_eq,pathOrigin,pathChooseFirst,h0,hb,hc,if_true,
      true_and,ne_self_iff_false,false_or,false_and,or_false,not_not,hpX,hrX]
    simp only [Prod.ext_iff,Prod.fst_zero,Prod.snd_zero,ne_eq,not_and_or]
    tauto
  · simp only [pathOriginSecond,Set.mem_ofPred_eq,pathOrigin,pathChooseFirst,pathPositiveSecond,
      h0,ne_eq,hb,if_false,true_and,true_or,false_and,false_or,hpX,not_not,not_false_eq_true]
    cases positive
    · simp [hSign]
    · by_cases hEq : x.1 = (c (pathP base)).1
      · simp [Prod.ext_iff,hEq,and_comm,and_assoc]
      · simp [Prod.ext_iff,hEq]

private def firstPathSlots (c : Grid p → Grid p) : Set (CrossedGrid p r) :=
  pathSwap crossAxis₁ pathPositiveFirst '' pathOriginFirst c

private def secondPathSlots (c : Grid p → Grid p) : Set (CrossedGrid p r) :=
  pathSwap crossAxis₂ pathPositiveSecond '' pathOriginSecond c

private theorem firstPathSlots_reach (c : Grid p → Grid p) {x : CrossedGrid p r} (hx : x ∈ firstPathSlots c) :
    ∃ b : Bool,pathR x.1 = if b then (1,0) else (-1,0) := by
  rcases pathSwap_projection (fun _ h => h.1.1) hx with h | h
  · exact ⟨true,h⟩
  · exact ⟨false,by
      change pathR x.1 = (-1,0)
      simpa only [show pathR (crossAxis₁ : CrossedSide p r) = (1,0) from rfl,Prod.neg_mk,neg_zero] using h⟩

private theorem secondPathSlots_reach (c : Grid p → Grid p) {x : CrossedGrid p r} (hx : x ∈ secondPathSlots c) :
    ∃ b : Bool,pathR x.1 = if b then (0,1) else (0,-1) := by
  rcases pathSwap_projection (fun _ h => h.1.1) hx with h | h
  · exact ⟨true,h⟩
  · exact ⟨false,by
      change pathR x.1 = (0,-1)
      simpa only [show pathR (crossAxis₂ : CrossedSide p r) = (0,1) from rfl,Prod.neg_mk,neg_zero] using h⟩

private theorem path_first_row_reaches [Nontrivial (ZMod r)] {t : CrossedSide p r}
    {b : Bool} (h : pathR t = if b then (1,0) else (-1,0)) : (pathR t).1 ≠ 0 := by
  cases b <;> rw [h] <;> simp

private theorem path_second_row_reaches [Nontrivial (ZMod r)] {t : CrossedSide p r}
    {b : Bool} (h : pathR t = if b then (0,1) else (0,-1)) : (pathR t).2 ≠ 0 := by
  cases b <;> rw [h] <;> simp

private theorem path_first_row_zero {t : CrossedSide p r}
    {b : Bool} (h : pathR t = if b then (1,0) else (-1,0)) : (pathR t).2 = 0 := by
  cases b <;> rw [h] <;> rfl

private theorem path_second_row_zero {t : CrossedSide p r}
    {b : Bool} (h : pathR t = if b then (0,1) else (0,-1)) : (pathR t).1 = 0 := by
  cases b <;> rw [h] <;> rfl

private theorem path_outer_row_cover [NeZero p] [NeZero r] [NeZero (r*p)] [Nontrivial (ZMod r)]
    [Fact (2 < r)] (cop : r.Coprime p) (hr : 2 < r) (hp : 0 < p)
    (hro : r % 2 = 1) (hpo : p % 2 = 1) (hCast : (p : ZMod r) ≠ 0)
    (c : Grid p → Grid p) (hc : c 0 = 0) (t : CrossedSide p r) (ht : pathR t ≠ 0) :
    HasCover (pathStep c) {x | x.1 = t ∧ (t,x.2) ∉ firstPathSlots c ∧ (t,x.2) ∉ secondPathSlots c} := by
  classical
  let keep (s : CrossedSide p r) := (t,s) ∉ firstPathSlots c ∧ (t,s) ∉ secondPathSlots c
  change HasCover (pathStep c) {x | x.1 = t ∧ keep x.2}
  by_cases h₁ : ∃ b : Bool,pathR t = if b then (1,0) else (-1,0)
  · obtain ⟨b,hb⟩ := h₁
    have hn := path_first_row_reaches hb
    have hOther (s : CrossedSide p r) : (t,s) ∉ secondPathSlots c := by
      intro hs
      obtain ⟨k,hk⟩ := secondPathSlots_reach c hs
      exact hn (path_second_row_zero hk)
    apply cover_path_right_row t crossAxis₂ keep (outer_path_move_second hn)
    apply cover_path_shift_second (fun k x => keep (k,x))
    intro k
    let base := previousPathRow b t crossAxis₁
    let tag : ZMod r := if b then 1 else -1
    let a := c (pathP base)
    let eligible := if pathP base = 0 then k.1 = 0 else k.1 = a.1 ∧ a.1 ≠ 0
    have hSet : {x : CrossedPair p r | keep (k,x)} =
        {x | ¬ (eligible ∧ ((pathP base = 0 ∧ x.1 = 0 ∧ x.2 ≠ 0 ∧ tag = slotSide p x.2) ∨
          (pathP base ≠ 0 ∧ x.1 = a.2 ∧ tag = 1)))} := by
      ext x
      change ((t,(k,x)) ∉ firstPathSlots c ∧ (t,(k,x)) ∉ secondPathSlots c) ↔ _
      rw [and_iff_left (hOther _)]
      exact not_congr (pathFirst_row_slots c hc t b hb k x)
    rw [hSet]
    exact cover_path_slot_slice cop hr hp hro hpo hCast _ eligible tag a.2
  · by_cases h₂ : ∃ b : Bool,pathR t = if b then (0,1) else (0,-1)
    · obtain ⟨b,hb⟩ := h₂
      have hn := path_second_row_reaches hb
      have hOther (s : CrossedSide p r) : (t,s) ∉ firstPathSlots c := by
        intro hs
        exact h₁ (firstPathSlots_reach c hs)
      apply cover_path_right_row t crossAxis₁ keep (outer_path_move_first hn)
      apply cover_path_shift_first (fun x k => keep (x,k))
      intro k
      let base := previousPathRow b t crossAxis₂
      let tag : ZMod r := if b then 1 else -1
      let a := c (pathP base)
      let eligible := if pathP base = 0 then k.1 = 0 ∧ k.2 = 0 else k.1 = a.2 ∧ a.1 = 0
      have hSet : {x : CrossedPair p r | keep (x,k)} =
          {x | ¬ (eligible ∧ ((pathP base = 0 ∧ x.1 = 0 ∧ x.2 ≠ 0 ∧ tag = slotSide p x.2) ∨
            (pathP base ≠ 0 ∧ x.1 = a.1 ∧ tag = 1)))} := by
        ext x
        change ((t,(x,k)) ∉ firstPathSlots c ∧ (t,(x,k)) ∉ secondPathSlots c) ↔ _
        rw [and_iff_right (hOther _)]
        exact not_congr (pathSecond_row_slots c hc t b hb k x)
      rw [hSet]
      exact cover_path_slot_slice cop hr hp hro hpo hCast _ eligible tag a.1
    · have hKeep (x : CrossedSide p r) : keep x :=
        ⟨fun hx => h₁ (firstPathSlots_reach c hx),fun hx => h₂ (secondPathSlots_reach c hx)⟩
      have hAll : {x : CrossedSide p r | keep x} = Set.univ := by
        ext x
        exact iff_of_true (hKeep x) (Set.mem_univ _)
      by_cases he : (pathR t).1 = 0
      · have hd : (pathR t).2 ≠ 0 := fun hz => ht (Prod.ext he hz)
        apply cover_path_right_row t crossAxis₁ keep (outer_path_move_first hd)
        rw [hAll]
        exact cover_full_signed_shift _
      · apply cover_path_right_row t crossAxis₂ keep (outer_path_move_second he)
        rw [hAll]
        exact cover_full_signed_shift _

private theorem cover_path_rows (c : Grid p → Grid p) (ok : CrossedSide p r → Prop)
    (keep : CrossedSide p r → CrossedSide p r → Prop)
    (h : ∀ t,ok t → HasCover (pathStep c) {x | x.1 = t ∧ keep t x.2}) :
    HasCover (pathStep c) {x | ok x.1 ∧ keep x.1 x.2} := by
  let A (t : {t : CrossedSide p r // ok t}) : Set (CrossedGrid p r) := {x | x.1 = t.1 ∧ keep t.1 x.2}
  have hSet : (⋃ t,A t) = {x : CrossedGrid p r | ok x.1 ∧ keep x.1 x.2} := by
    ext x
    constructor
    · intro hx
      obtain ⟨t,ht,hk⟩ := Set.mem_iUnion.mp hx
      exact ⟨ht.symm ▸ t.2,ht.symm ▸ hk⟩
    · rintro ⟨ht,hk⟩
      exact Set.mem_iUnion.mpr ⟨⟨x.1,ht⟩,rfl,hk⟩
  rw [← hSet]
  refine HasCover.iUnion_of_disjoint (S := A) (fun t => h t.1 t.2) ?_
  intro i j hn
  apply Set.disjoint_left.mpr
  rintro x ⟨hi,_⟩ ⟨hj,_⟩
  exact hn (Subtype.ext (hi.symm.trans hj))

private theorem pathSide_eq_zero {x : CrossedSide p r} (hp : pathP x = 0) (hr : pathR x = 0) :
    x = 0 :=
  Prod.ext (Prod.ext (congrArg (fun x : Grid p => x.1) hp) (congrArg (fun x : Grid r => x.1) hr))
    (Prod.ext (congrArg (fun x : Grid p => x.2) hp) (congrArg (fun x : Grid r => x.2) hr))

theorem cover_complementary_paths [NeZero p] [NeZero r] [Nontrivial (ZMod r)] [NeZero (r*p)]
    (cop : r.Coprime p) (hp : 2 < p) (hr : 2 < r) (hpo : p % 2 = 1) (hro : r % 2 = 1)
    (hCast : (p : ZMod r) ≠ 0) (c : Grid p → Grid p) (hc : ∀ t,c t = 0 ↔ t = 0) :
    HasCover (pathStep (r := r) c) {x | x ≠ 0} := by
  classical
  letI : Fact (2 < r) := ⟨hr⟩
  let A : Set (CrossedGrid p r) := {x | pathR x.1 = 0 ∧ pathP x.2 ≠ c (pathP x.1)}
  let B := pathOriginFirst c ∪ firstPathSlots c (r := r)
  let C := pathOriginSecond c ∪ secondPathSlots c (r := r)
  let D : Set (CrossedGrid p r) := {x | pathR x.1 ≠ 0 ∧ x ∉ firstPathSlots c ∧ x ∉ secondPathSlots c}
  have hC0 := (hc 0).mpr rfl
  have hA : HasCover (pathStep c) A :=
    cover_path_rows c (fun t => pathR t = 0) (fun t s => pathP s ≠ c (pathP t))
      (fun t _ => cover_path_translated_right_grid hp hpo c t)
  have hB : HasCover (pathStep c) B := cover_path_first_swaps c
  have hC : HasCover (pathStep c) C := cover_path_second_swaps c hc
  have hD : HasCover (pathStep c) D := by
    apply cover_path_rows c (fun t => pathR t ≠ 0)
      (fun t s => (t,s) ∉ firstPathSlots c ∧ (t,s) ∉ secondPathSlots c)
    exact path_outer_row_cover cop hr (by omega) hro hpo hCast c hC0
  have hF (x : CrossedGrid p r) (hx : x ∈ firstPathSlots c) : (pathR x.1).1 ≠ 0 ∧ (pathR x.1).2 = 0 := by
    obtain ⟨b,hb⟩ := firstPathSlots_reach c hx
    exact ⟨path_first_row_reaches hb,path_first_row_zero hb⟩
  have hS (x : CrossedGrid p r) (hx : x ∈ secondPathSlots c) : (pathR x.1).2 ≠ 0 ∧ (pathR x.1).1 = 0 := by
    obtain ⟨b,hb⟩ := secondPathSlots_reach c hx
    exact ⟨path_second_row_reaches hb,path_second_row_zero hb⟩
  have hAB : Disjoint A B := by
    apply Set.disjoint_left.mpr
    rintro x h (he | he)
    · exact h.2 he.1.2.1
    · exact (hF x he).1 (congrArg Prod.fst h.1)
  have hABC : Disjoint (A ∪ B) C := by
    apply Set.disjoint_left.mpr
    rintro x (ha | hb) (hc | hc)
    · exact ha.2 hc.1.2.1
    · exact (hS x hc).1 (congrArg Prod.snd ha.1)
    · rcases hb with he | he
      · exact hc.2 he.2
      · exact (hF x he).1 (congrArg Prod.fst hc.1.1)
    · rcases hb with he | he
      · exact (hS x hc).1 (congrArg Prod.snd he.1.1)
      · exact (hF x he).1 (hS x hc).2
  have hABCD : Disjoint ((A ∪ B) ∪ C) D := by
    apply Set.disjoint_left.mpr
    rintro x ((ha | (hb | hb)) | (hc | hc)) hd
    · exact hd.1 ha.1
    · exact hd.1 hb.1.1
    · exact hd.2.1 hb
    · exact hd.1 hc.1.1
    · exact hd.2.2 hc
  have hSet : ((A ∪ B) ∪ C) ∪ D = {x : CrossedGrid p r | x ≠ 0} := by
    ext x
    constructor
    · rintro hx rfl
      rcases hx with ((ha | (hb | hb)) | (hc | hc)) | hd
      · apply ha.2
        change (0 : Grid p) = c 0
        exact hC0.symm
      · exact hb.1.2.2.elim (fun h => h (map_zero _)) (fun h => h (map_zero _))
      · exact (hF _ hb).1 rfl
      · exact hc.1.2.2.elim (fun h => h (map_zero _)) (fun h => h (map_zero _))
      · exact (hS _ hc).1 rfl
      · exact hd.1 (map_zero _)
    · intro hx
      by_cases ht : pathR x.1 = 0
      · by_cases hs : pathP x.2 = c (pathP x.1)
        · have hz : pathP x.1 ≠ 0 ∨ pathR x.2 ≠ 0 := by
            by_contra! h
            apply hx
            exact Prod.ext (pathSide_eq_zero h.1 ht)
              (pathSide_eq_zero (by rwa [h.1,hC0] at hs) h.2)
          by_cases hpick : pathChooseFirst x
          · exact Or.inl (Or.inl (Or.inr (Or.inl ⟨⟨ht,hs,hz⟩,hpick⟩)))
          · exact Or.inl (Or.inr (Or.inl ⟨⟨ht,hs,hz⟩,hpick⟩))
        · exact Or.inl (Or.inl (Or.inl ⟨ht,hs⟩))
      · by_cases hf : x ∈ firstPathSlots c
        · exact Or.inl (Or.inl (Or.inr (Or.inr hf)))
        · by_cases hs : x ∈ secondPathSlots c
          · exact Or.inl (Or.inr (Or.inr hs))
          · exact Or.inr ⟨ht,hf,hs⟩
  rw [← hSet]
  exact ((hA.union hB hAB).union hC hABC).union hD hABCD

end NonorthogonalSums

#print axioms NonorthogonalSums.cover_complementary_paths
