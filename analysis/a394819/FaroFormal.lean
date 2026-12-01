import OMAStatements.S_oeis_a394819
import Mathlib.Data.Nat.Digits.Lemmas

namespace FaroCounterexample

open OMA.S_oeis_a394819

private def combine (left right : List ℕ) : List (List ℕ) :=
  if left.length ∣ right.length ∨ right.length ∣ left.length then
    [left ++ right, faro left right]
  else
    [left ++ right]

private def rows (w : ℕ) : ℕ → List (List (List ℕ))
  | 0 => [[]]
  | k + 1 =>
    let old := rows w k
    let current :=
      if k = 0 then [List.range w]
      else (List.range' 1 k).flatMap fun l =>
        let r := k + 1 - l
        (old[k - l]?.getD []).flatMap fun x =>
          (old[k - r]?.getD []).flatMap fun y =>
            combine x (y.map (fun a => a + l * w))
    current :: old

private def ordered (w n : ℕ) : List (List ℕ) :=
  (rows w n).head!

private def label (w : ℕ) (p : List ℕ) : List ℕ :=
  (p.filter (fun x => x % w == 0)).map (· / w)

private def renameCard (w : ℕ) (f : ℕ → ℕ) (x : ℕ) : ℕ :=
  f (x / w) * w + x % w

private def canonical (w : ℕ) (p : List ℕ) : List ℕ :=
  let l := label w p
  p.map (renameCard w l.idxOf)

private def pack (base : ℕ) (p : List ℕ) : ℕ :=
  Nat.ofDigits base (p ++ [1])

private def distinctAfter (a : ℕ) : List ℕ → ℕ
  | [] => 0
  | b :: tail => (if a = b then 0 else 1) + distinctAfter b tail

private def distinct : List ℕ → ℕ
  | [] => 0
  | a :: tail => distinctAfter a tail + 1

private def computeCount (w n : ℕ) : ℕ :=
  let codes := (ordered w n).map (fun p => pack (n * w + 1) (canonical w p))
  distinct (codes.mergeSort (fun a b => a ≤ b))

private theorem faro_map (f : ℕ → ℕ) (x y : List ℕ) :
    (faro x y).map f = faro (x.map f) (y.map f) := by
  unfold faro
  simp only [List.length_map]
  split <;> simp [List.map_flatMap, List.zipIdx_map, List.flatMap_map]

private def chunks (front : Bool) (k i : ℕ) (x y : List ℕ) : List ℕ :=
  (x.zipIdx i).flatMap fun (a, j) =>
    let c := (y.drop (j * k)).take k
    if front then a :: c else c ++ [a]

private theorem chunks_perm (front : Bool) (k : ℕ) (x y : List ℕ) (i : ℕ)
    (h : (y.drop (i * k)).length = x.length * k) :
    (chunks front k i x y).Perm (x ++ y.drop (i * k)) := by
  induction x generalizing i with
  | nil =>
    have hy : y.drop (i * k) = [] := List.length_eq_zero_iff.mp (by simpa using h)
    simp [chunks, hy]
  | cons a x ih =>
    have hd : y.drop ((i + 1) * k) = (y.drop (i * k)).drop k := by
      rw [List.drop_drop, Nat.add_mul]
      simp
    have hlen : (y.drop ((i + 1) * k)).length = x.length * k := by
      rw [hd, List.length_drop, h]
      simp [Nat.succ_mul]
    have hr := ih (i + 1) hlen
    have hp : ((y.drop (i * k)).take k ++ y.drop ((i + 1) * k)) = y.drop (i * k) := by
      rw [hd, List.take_append_drop]
    cases front
    · change (((y.drop (i*k)).take k ++ [a]) ++ chunks false k (i+1) x y).Perm
        ((a::x) ++ y.drop (i*k))
      have comm := List.perm_append_comm (l₁ := (y.drop (i*k)).take k) (l₂ := [a])
      refine ((comm.append_right _).trans ?_)
      change (a :: ((y.drop (i*k)).take k ++ chunks false k (i+1) x y)).Perm _
      apply List.Perm.cons
      refine (hr.append_left _).trans ?_
      change (((y.drop (i*k)).take k ++ (x ++ y.drop ((i+1)*k)))).Perm (x ++ y.drop (i*k))
      have move := List.perm_append_comm (l₁ := (y.drop (i * k)).take k) (l₂ := x)
      simpa only [List.append_assoc, hp] using (move.append_right (y.drop ((i + 1) * k)))
    · change (a :: ((y.drop (i*k)).take k ++ chunks true k (i+1) x y)).Perm
        (a :: (x ++ y.drop (i*k)))
      apply List.Perm.cons
      refine (hr.append_left _).trans ?_
      have move := List.perm_append_comm (l₁ := (y.drop (i * k)).take k) (l₂ := x)
      simpa only [List.append_assoc, hp] using (move.append_right (y.drop ((i + 1) * k)))

private theorem faro_perm {x y : List ℕ} (hx : x ≠ []) (hy : y ≠ [])
    (h : x.length ∣ y.length ∨ y.length ∣ x.length) : (faro x y).Perm (x ++ y) := by
  have hxpos : 0 < x.length := by cases x <;> simp_all
  have hypos : 0 < y.length := by cases y <;> simp_all
  unfold faro
  split
  next hxy =>
    have hd : x.length ∣ y.length := by
      rcases h with h | h
      · exact h
      · have := Nat.le_of_dvd hxpos h
        have he := Nat.le_antisymm hxy this
        exact he ▸ dvd_refl _
    change (chunks true (y.length / x.length) 0 x y).Perm (x ++ y)
    have e := chunks_perm true (y.length / x.length) x y 0
      (by simpa [Nat.mul_div_cancel' hd])
    simpa using e
  next hxy =>
    have hd : y.length ∣ x.length := by
      rcases h with h | h
      · exact False.elim (hxy (Nat.le_of_dvd hypos h))
      · exact h
    change (chunks false (x.length / y.length) 0 y x).Perm (x ++ y)
    have e := chunks_perm false (x.length / y.length) y x 0
      (by simpa [Nat.mul_div_cancel' hd])
    exact (by simpa using e : (chunks false (x.length / y.length) 0 y x).Perm (y ++ x)).trans
      List.perm_append_comm

private theorem div_rename (hw : 0 < w) (f : ℕ → ℕ) (x : ℕ) :
    renameCard w f x / w = f (x / w) := by
  unfold renameCard
  rw [Nat.mul_comm, Nat.mul_add_div hw, Nat.div_eq_of_lt (Nat.mod_lt _ hw), Nat.add_zero]

private theorem mod_rename (_hw : 0 < w) (f : ℕ → ℕ) (x : ℕ) :
    renameCard w f x % w = x % w := by
  simp [renameCard, Nat.add_mod]

private theorem rename_congr {f g : ℕ → ℕ} {p : List ℕ}
    (h : ∀ i ∈ p, f (i / w) = g (i / w)) :
    p.map (renameCard w f) = p.map (renameCard w g) :=
  List.map_congr_left fun i hi => by simp [renameCard, h i hi]

private theorem rename_add (hw : 0 < w) (f : ℕ → ℕ) (l x : ℕ) :
    renameCard w f (x + l * w) = renameCard w (fun i => f (l + i)) x := by
  unfold renameCard
  rw [Nat.mul_comm l w, Nat.add_mul_div_left _ _ hw]
  simp [Nat.add_mod, Nat.add_comm]

private theorem rename_comp (hw : 0 < w) (f g : ℕ → ℕ) (x : ℕ) :
    renameCard w f (renameCard w g x) = renameCard w (f ∘ g) x := by
  nth_rw 1 [renameCard]
  rw [div_rename hw, mod_rename hw]
  rfl

private theorem rename_range (hw : 0 < w) (f : ℕ → ℕ) (a : ℕ) :
    (List.range' (a * w) w).map (renameCard w f) = List.range' (f a * w) w := by
  rw [List.range'_eq_map_range, List.range'_eq_map_range, List.map_map]
  apply List.map_congr_left
  intro i hi
  have hlt := List.mem_range.mp hi
  unfold Function.comp renameCard
  simp [Nat.mul_comm a w, Nat.mul_add_div hw, Nat.div_eq_of_lt hlt,
    Nat.add_mod, Nat.mod_eq_of_lt hlt]

private theorem combine_iff {x y z : List ℕ} :
    z ∈ combine x y ↔ z = x ++ y ∨
      (z = faro x y ∧ (x.length ∣ y.length ∨ y.length ∣ x.length)) := by
  unfold combine
  split <;> simp_all

private theorem rows_get (w k l : ℕ) (h : l ≤ k) :
    (rows w k)[k-l]?.getD [] = ordered w l := by
  induction k generalizing l with
  | zero =>
    have : l = 0 := by omega
    subst l
    rfl
  | succ k ih =>
    by_cases eql : l = k + 1
    · subst l
      simp [ordered, rows]
    · have hle : l ≤ k := by omega
      have e : k + 1 - l = (k - l) + 1 := by omega
      simp [rows, e, ih l hle]

private theorem ordered_zero (w : ℕ) : ordered w 0 = [] := rfl

private theorem ordered_one (w : ℕ) : ordered w 1 = [List.range w] := rfl

private theorem ordered_succ (w k : ℕ) (hk : 0 < k) (z : List ℕ) :
    z ∈ ordered w (k + 1) ↔
    ∃ l r : ℕ, 0 < l ∧ 0 < r ∧ l + r = k + 1 ∧
      ∃ x ∈ ordered w l, ∃ y ∈ ordered w r,
        z ∈ combine x (y.map (fun a => a + l * w)) := by
  simp only [ordered, rows, if_neg hk.ne', List.head!_cons, List.mem_flatMap]
  constructor
  · rintro ⟨l, hl, x, hx, y, hy, hz⟩
    have hl' := List.mem_range'.mp hl
    have lpos : 0 < l := by
      rcases hl' with ⟨j, hj, rfl⟩
      omega
    have lle : l ≤ k := by
      rcases hl' with ⟨j, hj, rfl⟩
      omega
    let r := k + 1 - l
    have hr : r ≤ k := by dsimp [r]; omega
    rw [rows_get w k l lle] at hx
    change y ∈ (rows w k)[k-r]?.getD [] at hy
    rw [rows_get w k r hr] at hy
    exact ⟨l, r, lpos, by dsimp [r]; omega, by dsimp [r]; omega, x, hx, y, hy, hz⟩
  · rintro ⟨l, r, lpos, rpos, hsum, x, hx, y, hy, hz⟩
    have hl : l ≤ k := by omega
    have hr : r ≤ k := by omega
    have he : k + 1 - l = r := by omega
    have hmem : l ∈ List.range' 1 k := List.mem_range'.mpr ⟨l - 1, by omega, by omega⟩
    refine ⟨l, hmem, x, ?_, y, ?_, hz⟩
    · rwa [rows_get w k l hl]
    · rwa [he, rows_get w k r hr]

private theorem range_append_shift (a b : ℕ) :
    List.range a ++ (List.range b).map (fun x => x + a) = List.range (a + b) := by
  rw [show List.range (a + b) = List.range' 0 (a+b) from List.range_eq_range', ← List.range'_append_1]
  rw [← List.range_eq_range' (n:=a), List.range'_eq_map_range]
  simp [Nat.add_comm]

private theorem ordered_properties (hw : 0 < w) {k : ℕ} {p : List ℕ}
    (hp : p ∈ ordered w k) :
    p.Perm (List.range (k * w)) ∧
      ∀ (n : ℕ) (f : ℕ → ℕ), (∀ i < k, f i < n) →
        Generated n w (p.map (renameCard w f)) := by
  induction k using Nat.strong_induction_on generalizing p with
  | h k ih =>
    cases k with
    | zero => simp [ordered_zero] at hp
    | succ k =>
      by_cases hk : k = 0
      · subst k
        rw [ordered_one, List.mem_singleton] at hp
        subst p
        constructor
        · simp
        · intro n f hf
          rw [List.range_eq_range', show 0 = 0 * w by simp, rename_range hw]
          exact Generated.block ⟨f 0, hf 0 (by omega)⟩
      · obtain ⟨l,r,hl,hr,hs,x,hx,y,hy,hp⟩ := (ordered_succ w k (by omega) p).mp hp
        obtain ⟨hxl,gx⟩ := ih l (by omega) hx
        obtain ⟨hyl,gy⟩ := ih r (by omega) hy
        let y' := y.map (fun a => a + l*w)
        have hcat : (x ++ y').Perm (List.range ((k+1)*w)) := by
          have z := hxl.append (hyl.map (fun a => a + l*w))
          rw [range_append_shift, ← Nat.add_mul, hs] at z
          exact z
        have hxne : x ≠ [] := by
          have L := hxl.length_eq
          rw [List.length_range] at L
          exact fun e => by simp [e, hl.ne', hw.ne'] at L
        have hyne : y' ≠ [] := by
          have L := hyl.length_eq
          rw [List.length_range] at L
          have Ly : y'.length = r*w := by simpa [y'] using L
          exact fun e => by simp [e, hr.ne', hw.ne'] at Ly
        have gy' (n : ℕ) (f : ℕ → ℕ) (hf : ∀ i < k + 1, f i < n) :
            Generated n w (y'.map (renameCard w f)) := by
          have e : y'.map (renameCard w f) = y.map (renameCard w (fun i => f (l+i))) := by
            simp only [y', List.map_map]
            apply List.map_congr_left
            intro a _
            exact rename_add hw f l a
          rw [e]
          exact gy n (fun i => f (l+i)) (fun i hi => hf (l+i) (by omega))
        rcases combine_iff.mp hp with rfl | ⟨rfl, hd⟩
        · refine ⟨hcat, fun n f hf => ?_⟩
          rw [List.map_append]
          exact .concat (gx n f (fun i hi => hf i (by omega))) (gy' n f hf)
        · refine ⟨(faro_perm hxne hyne hd).trans hcat, fun n f hf => ?_⟩
          rw [faro_map]
          exact .shuffle (gx n f (fun i hi => hf i (by omega))) (gy' n f hf) (by simpa using hd)

private theorem label_rename (hw : 0 < w) (f : ℕ → ℕ) (p : List ℕ) :
    label w (p.map (renameCard w f)) = (label w p).map f := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    by_cases h : x % w = 0
    · simp [label, mod_rename hw, div_rename hw, h] at ih ⊢
      exact ih
    · simp [label, mod_rename hw, h] at ih ⊢
      exact ih

private theorem rename_shift (_hw : 0 < w) (a x : ℕ) :
    renameCard w (a + ·) x = x + a * w := by
  unfold renameCard
  have h := Nat.div_add_mod x w
  rw [Nat.mul_comm w (x / w)] at h
  rw [Nat.add_mul, Nat.add_assoc, h]
  exact Nat.add_comm _ _

private theorem label_range_one (hw : 0 < w) : label w (List.range w) = [0] := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  rw [List.range_succ_eq_map]
  have e : ((List.range j).map (· + 1)).filter (fun x => x % (j + 1) == 0) = [] := by
    apply List.filter_eq_nil_iff.mpr
    rintro _ h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    have hi' := List.mem_range.mp hi
    rw [Nat.mod_eq_of_lt (a := i+1) (b := j+1) (by omega)]
    simp
  simp [label, e]

private theorem label_range (hw : 0 < w) (n : ℕ) :
    label w (List.range (n * w)) = List.range n := by
  induction n with
  | zero => simp [label]
  | succ n ih =>
    rw [Nat.succ_mul, ← range_append_shift]
    have ee : (List.range w).map (fun x => x + n * w) =
        (List.range w).map (renameCard w (n + ·)) := by
      apply List.map_congr_left
      intro a _
      exact (rename_shift hw n a).symm
    have label_app (x y : List ℕ) : label w (x ++ y) = label w x ++ label w y := by
      simp [label]
    rw [ee, label_app, ih, label_rename hw, label_range_one hw, List.range_succ]
    simp

private theorem label_perm (hw : 0 < w) {p : List ℕ} (h : p.Perm (List.range (n*w))) :
    (label w p).Perm (List.range n) := by
  simpa only [label_range hw] using
    (show (label w p).Perm (label w (List.range (n*w))) from
      (h.filter _).map _)

private theorem rename_valid_perm (hw : 0 < w) {p l : List ℕ}
    (hp : p.Perm (List.range (n*w))) (hl : l.Perm (List.range n)) :
    (p.map (renameCard w (fun i => l.getD i 0))).Perm (List.range (n*w)) := by
  have range_blocks (l : List ℕ) : (List.range (l.length * w)).map
      (renameCard w (fun i => l.getD i 0)) = l.flatMap (fun x => List.range' (x*w) w) := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.length_cons]
      rw [Nat.add_comm l.length 1, Nat.add_mul, one_mul, ← range_append_shift, List.map_append]
      have be : (List.range w).map (renameCard w (fun i => (a :: l).getD i 0)) =
          List.range' (a*w) w := by
        rw [show List.range w = List.range' (0*w) w by simpa using @List.range_eq_range' w,
          rename_range hw]
        rfl
      rw [be, List.map_map]
      have ee : (List.range (l.length * w)).map ((renameCard w (fun i => (a :: l).getD i 0)) ∘ (· + w)) =
          (List.range (l.length * w)).map (renameCard w (fun i => l.getD i 0)) := by
        apply List.map_congr_left
        intro i _
        simpa only [Function.comp_apply, one_mul, Nat.one_add, List.getD_cons_succ] using rename_add hw (fun j => (a :: l).getD j 0) 1 i
      rw [ee, ih]
      rfl
  have hl' : l.length = n := by simpa using hl.length_eq
  have hmap := hp.map (renameCard w (fun i => l.getD i 0))
  rw [← hl', range_blocks l] at hmap
  refine hmap.trans ((hl.flatMap_right (fun x => List.range' (x*w) w)).trans ?_)
  have e' : (List.range n).flatMap (fun x => List.range' (x*w) w) = List.range (n*w) := by
    have h := range_blocks (List.range n)
    rw [List.length_range] at h
    rw [← h]
    conv_rhs => rw [← List.map_id (List.range (n*w))]
    rw [List.map_inj_left]
    intro x hx
    have hx' : x / w < n := (Nat.div_lt_iff_lt_mul hw).mpr (List.mem_range.mp hx)
    simp only [renameCard, id_eq]
    rw [List.getD_eq_getElem (List.range n) 0 (by simpa), List.getElem_range, Nat.mul_comm, Nat.div_add_mod]
  rw [e']

private def covered (n w : ℕ) (p : List ℕ) : Prop :=
  ∃ l : List ℕ, (∀ a ∈ l, a < n) ∧
    ∃ q ∈ ordered w l.length, p = q.map (renameCard w (fun i => l.getD i 0))

private theorem covered_join {n w : ℕ} (hw : 0 < w) {p q : List ℕ} (shuffle : Bool)
    (hp : covered n w p) (hq : covered n w q)
    (hd : shuffle = true → p.length ∣ q.length ∨ q.length ∣ p.length) :
    covered n w (if shuffle then faro p q else p ++ q) := by
  obtain ⟨l, hl, x, hx, rfl⟩ := hp
  obtain ⟨r, hr, y, hy, rfl⟩ := hq
  have hposl : 0 < l.length := by
    by_contra! z
    have e : l.length = 0 := by omega
    simp [e, ordered_zero] at hx
  have hposr : 0 < r.length := by
    by_contra! z
    have e : r.length = 0 := by omega
    simp [e, ordered_zero] at hy
  have hsum : (l ++ r).length - 1 + 1 = (l ++ r).length := by
    simp only [List.length_append]; omega
  have hsum2 : 0 < (l ++ r).length - 1 := by simp only [List.length_append]; omega
  let y' := y.map (fun a => a + l.length * w)
  let f := fun i => (l ++ r).getD i 0
  have left : x.map (renameCard w f) = x.map (renameCard w (fun i => l.getD i 0)) := by
    apply rename_congr
    intro a ha
    have hh := (ordered_properties hw hx).1.mem_iff.mp ha
    have halt := (Nat.div_lt_iff_lt_mul hw).mpr (List.mem_range.mp hh)
    exact List.getD_append _ _ _ _ halt
  have right : y'.map (renameCard w f) = y.map (renameCard w (fun i => r.getD i 0)) := by
    simp only [y', List.map_map]
    apply List.map_congr_left
    intro a _
    change renameCard w f (a + l.length*w) = renameCard w (fun i => r.getD i 0) a
    rw [rename_add hw]
    have e (i : ℕ) : f (l.length + i) = r.getD i 0 := by
      dsimp only [f]
      rw [List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    simp [renameCard, e]
  refine ⟨l ++ r, ?_, if shuffle then faro x y' else x ++ y', ?_, ?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact hl a h
    · exact hr a h
  · rw [← hsum, ordered_succ w _ hsum2]
    refine ⟨l.length, r.length, hposl, hposr, by simpa only [List.length_append] using hsum.symm,
      x, hx, y, hy, ?_⟩
    apply combine_iff.mpr
    cases shuffle
    · exact Or.inl rfl
    · exact Or.inr ⟨rfl, by simpa [y'] using hd rfl⟩
  · cases shuffle
    · change _ = (x ++ y').map (renameCard w f)
      rw [List.map_append, left, right]
      rfl
    · change _ = (faro x y').map (renameCard w f)
      rw [faro_map, left, right]
      rfl

private theorem generated_covered {w : ℕ} (hw : 0 < w) {p : List ℕ}
    (h : Generated n w p) : covered n w p := by
  induction h with
  | block i =>
    let l := [i.val]
    refine ⟨l, by simpa [l] using i.isLt, List.range w, by simp [l, ordered_one], ?_⟩
    rw [show List.range w = List.range' (0*w) w by simpa using @List.range_eq_range' w,
      rename_range hw]
    rfl
  | concat h₁ h₂ ih₁ ih₂ =>
    simpa using covered_join hw false ih₁ ih₂ (by simp)
  | shuffle h₁ h₂ hd ih₁ ih₂ =>
    simpa using covered_join hw true ih₁ ih₂ (fun _ => hd)

private theorem range_mem_index {n w : ℕ} (hw : 0 < w) {p : List ℕ}
    (h : p.Perm (List.range (n*w))) {x : ℕ} (hx : x ∈ p) : x / w < n :=
  (Nat.div_lt_iff_lt_mul hw).mpr (List.mem_range.mp (h.mem_iff.mp hx))

private theorem labels_length {l : List ℕ} (h : l.Perm (List.range n)) : l.length = n := by
  simpa using h.length_eq

private theorem label_read_lt {l : List ℕ} (h : l.Perm (List.range n)) {i : ℕ}
    (hi : i < n) : l.getD i 0 < n := by
  have hi' : i < l.length := by rwa [labels_length h]
  have hm : l.getD i 0 ∈ l := by rw [List.getD_eq_getElem l 0 hi']; exact List.getElem_mem hi'
  exact List.mem_range.mp (h.mem_iff.mp hm)

private theorem index_lt {l : List ℕ} (h : l.Perm (List.range n)) {i : ℕ}
    (hi : i < n) : l.idxOf i < n := by
  have hmem := h.mem_iff.mpr (List.mem_range.mpr hi)
  simpa only [labels_length h] using List.idxOf_lt_length_iff.mpr hmem

private theorem label_read_index {l : List ℕ} (h : l.Perm (List.range n)) {i : ℕ}
    (hi : i < n) : l.getD (l.idxOf i) 0 = i := by
  have hm := h.mem_iff.mpr (List.mem_range.mpr hi)
  rw [List.getD_eq_getElem l 0 (List.idxOf_lt_length_iff.mpr hm), List.getElem_idxOf]

private theorem label_index_read {l : List ℕ} (h : l.Perm (List.range n)) {i : ℕ}
    (hi : i < n) : l.idxOf (l.getD i 0) = i := by
  have hi' : i < l.length := by rwa [labels_length h]
  rw [List.getD_eq_getElem l 0 hi']
  exact (h.nodup_iff.mpr List.nodup_range).idxOf_getElem i hi'

private theorem index_list_perm {l : List ℕ} (h : l.Perm (List.range n)) :
    ((List.range n).map l.idxOf).Perm (List.range n) := by
  have u : ((List.range n).map l.idxOf).Nodup := List.nodup_range.map_on
    (fun a ha b hb e => (label_read_index h (List.mem_range.mp ha)).symm.trans
      ((congrArg (fun i => l.getD i 0) e).trans (label_read_index h (List.mem_range.mp hb))))
  apply (List.perm_ext_iff_of_nodup u List.nodup_range).mpr
  intro i
  simp only [List.mem_map, List.mem_range]
  exact ⟨fun ⟨a, ha, e⟩ => e ▸ index_lt h ha,
    fun hi => ⟨l.getD i 0, label_read_lt h hi, label_index_read h hi⟩⟩

private theorem canonical_perm {n w : ℕ} (hw : 0 < w) {p : List ℕ}
    (hp : p.Perm (List.range (n*w))) : (canonical w p).Perm (List.range (n*w)) := by
  let l := label w p
  have hl := label_perm hw hp
  let inds := (List.range n).map l.idxOf
  have he : canonical w p = p.map (renameCard w (fun i => inds.getD i 0)) := by
    apply rename_congr
    intro x hx
    have hx' := range_mem_index hw hp hx
    have hb : x/w < inds.length := by simpa [inds] using hx'
    rw [List.getD_eq_getElem inds 0 hb]
    simp [inds, l]
  rw [he]
  exact rename_valid_perm hw hp (index_list_perm hl)

private theorem canonical_labels {n w : ℕ} (hw : 0 < w) {p : List ℕ}
    (hp : p.Perm (List.range (n*w))) : label w (canonical w p) = List.range n := by
  let l := label w p
  have hl := label_perm hw hp
  have hh : l.Nodup := hl.nodup_iff.mpr List.nodup_range
  change label w (p.map (renameCard w l.idxOf)) = _
  rw [label_rename hw]
  change l.map l.idxOf = _
  apply List.ext_getElem
  · simpa using labels_length hl
  · intro i hi hj
    rw [List.getElem_map, List.getElem_range]
    exact hh.idxOf_getElem i (by simpa using hi)

private theorem read_canonical {n w : ℕ} (hw : 0 < w) {p : List ℕ}
    (hp : p.Perm (List.range (n*w))) :
    (canonical w p).map (renameCard w (fun i => (label w p).getD i 0)) = p := by
  have hl := label_perm hw hp
  unfold canonical
  rw [List.map_map]
  conv_rhs => rw [← List.map_id p]
  rw [List.map_inj_left]
  intro a ha
  rw [Function.comp_apply, rename_comp hw]
  have e := label_read_index hl (range_mem_index hw hp ha)
  unfold renameCard
  change (label w p).getD ((label w p).idxOf (a/w)) 0 * w + a%w = a
  rw [e, Nat.mul_comm, Nat.div_add_mod]

private theorem canonical_rename {n w : ℕ} (hw : 0 < w) {p l : List ℕ}
    (hp : p.Perm (List.range (n*w))) (hl : l.Perm (List.range n)) :
    canonical w (p.map (renameCard w (fun i => l.getD i 0))) = canonical w p := by
  let old := label w p
  let f := fun i => l.getD i 0
  have ho : old.Perm (List.range n) := label_perm hw hp
  have hm : (old.map f).Perm (List.range n) := by
    have s := ho.map f
    have he : (List.range n).map f = l := by
      apply List.ext_getElem
      · simp [labels_length hl]
      · intro i hi hj
        rw [List.getElem_map, List.getElem_range]
        exact List.getD_eq_getElem l 0 hj
    rw [he] at s
    exact s.trans hl
  unfold canonical
  rw [label_rename hw, List.map_map, List.map_inj_left]
  intro a ha
  rw [Function.comp_apply, rename_comp hw]
  have hi := range_mem_index hw hp ha
  have hj : old.idxOf (a/w) < old.length := by rw [labels_length ho]; exact index_lt ho hi
  have hr : (old.map f).idxOf (f (a/w)) = old.idxOf (a/w) := by
    have nd := hm.nodup_iff.mpr List.nodup_range
    have hpos : old.idxOf (a/w) < (old.map f).length := by simpa using hj
    have e := nd.idxOf_getElem _ hpos
    rw [List.getElem_map, List.getElem_idxOf] at e
    exact e
  change (old.map f).idxOf (f (a/w)) * w + a%w = old.idxOf (a/w) * w + a%w
  rw [hr]

private theorem range_getD (l : List ℕ) : (List.range l.length).map (fun i => l.getD i 0) = l := by
  apply List.ext_getElem
  · simp
  · intro i _ hi
    rw [List.getElem_map, List.getElem_range]
    exact List.getD_eq_getElem l 0 hi

private def reps (n w : ℕ) : Set (List ℕ) :=
  canonical w '' {p : List ℕ | p ∈ ordered w n}

private def labelings (n : ℕ) : Set (List ℕ) := { l | l.Perm (List.range n) }

private def decode (w : ℕ) (pl : List ℕ × List ℕ) : List ℕ :=
  pl.1.map (renameCard w (fun i => pl.2.getD i 0))

private theorem valid_is_image {n w : ℕ} (hw : 0 < w) :
    {p : List ℕ | Generated n w p ∧ p.Perm (List.range (n*w))} =
      decode w '' (reps n w ×ˢ labelings n) := by
  ext p
  constructor
  · rintro ⟨hgen, hperm⟩
    obtain ⟨l, hl, q, hq, hp⟩ := generated_covered hw hgen
    have hqperm := (ordered_properties hw hq).1
    have hsize : l.length = n := by
      have e₁ := hperm.length_eq
      rw [List.length_range, hp, List.length_map] at e₁
      have e₂ := hqperm.length_eq
      rw [List.length_range, e₁] at e₂
      exact (Nat.eq_of_mul_eq_mul_right hw e₂).symm
    rw [hsize] at hq
    have hqperm' := (ordered_properties hw hq).1
    have hlabel : (label w p).Perm l := by
      rw [hp, label_rename hw]
      have hh := (label_perm hw hqperm').map (fun i => l.getD i 0)
      rwa [← hsize, range_getD] at hh
    have hlp := label_perm hw hperm
    refine ⟨(canonical w p, label w p), ⟨?_, hlp⟩, read_canonical hw hperm⟩
    exact ⟨q, hq, (show canonical w p = canonical w q by rw [hp, canonical_rename hw hqperm' (hlabel.symm.trans hlp)]).symm⟩
  · rintro ⟨⟨q,l⟩, ⟨⟨p₀, hq, rfl⟩, hl⟩, rfl⟩
    have hi := ordered_properties hw hq
    have h₁ := canonical_perm hw hi.1
    have hp' : (label w p₀).Perm (List.range n) := label_perm hw hi.1
    change l.Perm (List.range n) at hl
    refine ⟨?_, rename_valid_perm hw h₁ hl⟩
    have e : decode w (canonical w p₀, l) =
        p₀.map (renameCard w ((fun i => l.getD i 0) ∘ (label w p₀).idxOf)) := by
      unfold decode canonical
      rw [List.map_map]
      apply List.map_congr_left
      intro a _
      exact rename_comp hw _ _ _
    rw [e]
    exact hi.2 _ _ (fun i h => label_read_lt hl (index_lt hp' h))

private theorem canonical_idempotent {n w : ℕ} (hw : 0 < w) {p : List ℕ}
    (hp : p.Perm (List.range (n*w))) : canonical w (canonical w p) = canonical w p := by
  change (canonical w p).map (renameCard w (label w (canonical w p)).idxOf) = canonical w p
  rw [canonical_labels hw hp]
  conv_rhs => rw [← List.map_id (canonical w p)]
  rw [List.map_inj_left]
  intro i hi
  have li := range_mem_index hw (canonical_perm hw hp) hi
  have hindex := List.nodup_range.idxOf_getElem (i/w) (by simpa using li : i/w < (List.range n).length)
  rw [List.getElem_range] at hindex
  simp only [renameCard, hindex, id_eq]
  rw [Nat.mul_comm, Nat.div_add_mod]

private theorem decode_inj {n w : ℕ} (hw : 0 < w) :
    Set.InjOn (decode w) (reps n w ×ˢ labelings n) := by
  rintro ⟨x, l⟩ ⟨⟨p, hp, rfl⟩, hl⟩ ⟨y, m⟩ ⟨⟨q, hq, rfl⟩, hm⟩ he
  have hpp := (ordered_properties hw hp).1
  have hqp := (ordered_properties hw hq).1
  change l.Perm (List.range n) at hl
  change m.Perm (List.range n) at hm
  have hx : label w (decode w (canonical w p, l)) = l := by
    rw [decode, label_rename hw, canonical_labels hw hpp, ← labels_length hl, range_getD]
  have hy : label w (decode w (canonical w q, m)) = m := by
    rw [decode, label_rename hw, canonical_labels hw hqp, ← labels_length hm, range_getD]
  have e₁ : l = m := hx.symm.trans ((congrArg (label w) he).trans hy)
  have bx : canonical w (decode w (canonical w p, l)) = canonical w p := by
    rw [decode, canonical_rename hw (canonical_perm hw hpp) hl, canonical_idempotent hw hpp]
  have byq : canonical w (decode w (canonical w q, m)) = canonical w q := by
    rw [decode, canonical_rename hw (canonical_perm hw hqp) hm, canonical_idempotent hw hqp]
  exact Prod.ext (bx.symm.trans ((congrArg (canonical w) he).trans byq)) e₁

private theorem permutation_eq_orbit_count {n w : ℕ} (hw : 0 < w) :
    permutationCount n w = (reps n w).encard * (labelings n).encard := by
  rw [permutationCount, valid_is_image hw, (decode_inj hw).encard_image, Set.encard_prod]

private theorem distinctAfter_eq (a : ℕ) (l : List ℕ)
    (h : (a :: l).Pairwise (· ≤ ·)) : distinctAfter a l + 1 = (a :: l).toFinset.card := by
  induction l generalizing a with
  | nil => simp [distinctAfter]
  | cons b l ih =>
    have hs := List.pairwise_cons.mp h
    have hb := ih b hs.2
    by_cases e : a = b
    · subst a
      simpa [distinctAfter, List.toFinset_cons] using hb
    · have hlt : a < b := lt_of_le_of_ne (hs.1 b (by simp)) e
      have hnot : a ∉ (b::l).toFinset := by
        simp only [List.mem_toFinset, List.mem_cons]
        rintro (h | hm)
        · exact e h
        · exact (not_le_of_gt hlt) ((List.pairwise_cons.mp hs.2).1 a hm)
      have he : (a::b::l).toFinset.card = (b::l).toFinset.card + 1 := by
        rw [List.toFinset_cons, Finset.card_insert_of_notMem hnot]
      rw [distinctAfter, if_neg e, he, ← hb]
      omega

private theorem distinct_eq_card (l : List ℕ) (h : l.Pairwise (· ≤ ·)) :
    distinct l = l.toFinset.card := by
  cases l with
  | nil => simp [distinct]
  | cons a l => exact distinctAfter_eq a l h

private theorem repKey_inj {n w : ℕ} (hw : 0 < w) (hm : 0 < n) :
    Set.InjOn (pack (n*w+1)) (reps n w) := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ e
  have hb : 1 < n*w+1 := by have := Nat.mul_pos hm hw; omega
  have allDigits {r : List ℕ} (hr : r ∈ ordered w n) :
      ∀ a ∈ canonical w r ++ [1], a < n*w+1 := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · have ep := canonical_perm hw (ordered_properties hw hr).1
      have u := List.mem_range.mp (ep.mem_iff.mp ha)
      omega
    · have ha' : a = 1 := by simpa using ha
      rwa [ha']
  have e1 := Nat.digits_ofDigits (n*w+1) hb (canonical w p ++ [1]) (allDigits hp) (by simp)
  have e2 := Nat.digits_ofDigits (n*w+1) hb (canonical w q ++ [1]) (allDigits hq) (by simp)
  unfold pack at e
  rw [e] at e1
  exact List.append_cancel_right (e1.symm.trans e2)

private theorem reps_encard_eq {n w : ℕ} (hw : 0 < w) (hm : 0 < n) :
    (reps n w).encard = (computeCount w n : ℕ∞) := by
  let codes := (ordered w n).map (fun p => pack (n * w + 1) (canonical w p))
  have e : (pack (n*w+1)) '' reps n w = (codes.toFinset : Set ℕ) := by
    ext c
    simp only [reps, Set.image_image, Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe,
      List.mem_toFinset, codes, List.mem_map]
  have hp := (repKey_inj hw hm).encard_image
  rw [e, Set.encard_coe_eq_coe_finsetCard] at hp
  rw [← hp]
  congr 1
  unfold computeCount
  change codes.toFinset.card = distinct (codes.mergeSort (fun a b => a ≤ b))
  rw [distinct_eq_card _ (List.pairwise_mergeSort' (· ≤ ·) codes)]
  have ee : (codes.mergeSort (fun a b => a ≤ b)).toFinset = codes.toFinset :=
    Finset.ext fun x => by
      simp only [List.mem_toFinset]
      exact (List.mergeSort_perm _ _).mem_iff
  rw [ee]

/-- Equality of the finite representative counts at the two widths refutes the catalogue claim. -/
theorem refutes_of_count_equality (h : computeCount 6 9 = computeCount 7 9) :
    ¬ type_of% @OMA.S_oeis_a394819.main := by
  intro hMain
  have hh := hMain.1 9 6 (by decide) (by decide)
  rw [permutation_eq_orbit_count (by decide : 0 < 6),
    permutation_eq_orbit_count (by decide : 0 < 7),
    reps_encard_eq (by decide) (by decide), reps_encard_eq (by decide) (by decide), h] at hh
  exact (lt_irrefl _) hh

end FaroCounterexample
#print axioms FaroCounterexample.refutes_of_count_equality

