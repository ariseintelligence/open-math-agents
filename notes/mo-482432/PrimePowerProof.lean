import Mathlib
import OMAStatements.S_mo_482432

namespace NonorthogonalSums

/-- A one-to-one choice of an allowed neighbor inside the indicated block. -/
def HasCover {V : Type*} (R : V → V → Prop) (A : Set V) : Prop :=
  ∃ f : V → V, Set.MapsTo f A A ∧ Set.InjOn f A ∧ ∀ x ∈ A, R x (f x)

namespace HasCover

variable {V W : Type*} {R : V → V → Prop} {U : W → W → Prop} {A B : Set V}

theorem empty : HasCover R ∅ := ⟨id, by simp, by simp, by simp⟩

theorem of_involution (f : V → V) (hm : Set.MapsTo f A A)
    (hi : ∀ x ∈ A, f (f x) = x) (hR : ∀ x ∈ A, R x (f x)) : HasCover R A := by
  refine ⟨f, hm, ?_, hR⟩
  intro x hx y hy he
  exact (hi x hx).symm.trans ((congrArg f he).trans (hi y hy))

theorem mono_rel {U' : V → V → Prop} (h : HasCover R A) (hu : ∀ x y, R x y → U' x y) : HasCover U' A := by
  obtain ⟨f, hMap, hInj, hR⟩ := h
  exact ⟨f, hMap, hInj, fun x hx => hu x _ (hR x hx)⟩

theorem union (hA : HasCover R A) (hB : HasCover R B) (hDis : Disjoint A B) :
    HasCover R (A ∪ B) := by
  classical
  obtain ⟨f, hFm, hFi, hFr⟩ := hA
  obtain ⟨g, hGm, hGi, hGr⟩ := hB
  have hxB (x : V) (hx : x ∈ B) : x ∉ A :=
    fun hxA => (Set.disjoint_left.mp hDis) hxA hx
  let H (x : V) := if x ∈ A then f x else g x
  refine ⟨H, ?_, ?_, ?_⟩
  · rintro x (hx | hx)
    · exact Or.inl (by simpa [H, hx] using hFm hx)
    · exact Or.inr (by simpa [H, hxB x hx] using hGm hx)
  · rintro x (hx | hx) y (hy | hy) he
    · exact hFi hx hy (by simpa [H, hx, hy] using he)
    · have hEq : f x = g y := by simpa [H, hx, hxB y hy] using he
      exact False.elim ((hxB (g y) (hGm hy)) (hEq ▸ hFm hx))
    · have hEq : g x = f y := by simpa [H, hxB x hx, hy] using he
      exact False.elim ((hxB (g x) (hGm hx)) (hEq.symm ▸ hFm hy))
    · exact hGi hx hy (by simpa [H, hxB x hx, hxB y hy] using he)
  · rintro x (hx | hx)
    · simpa [H, hx] using hFr x hx
    · simpa [H, hxB x hx] using hGr x hx

theorem transport (f : V ≃ W) (h : HasCover R A)
    (hR : ∀ x y, R x y → U (f x) (f y)) : HasCover U (f '' A) := by
  obtain ⟨g, hMap, hInj, hStep⟩ := h
  let g' (x : W) := f (g (f.symm x))
  have he (x : V) : g' (f x) = f (g x) := by simp [g']
  refine ⟨g', ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨g x, hMap hx, (he x).symm⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hEq
    rw [he, he] at hEq
    exact congrArg f (hInj hx hy (f.injective hEq))
  · rintro _ ⟨x, hx, rfl⟩
    rw [he]
    exact hR _ _ (hStep x hx)

theorem image (e : V → W) (he : Function.Injective e) (h : HasCover R A)
    (hR : ∀ x y, R x y → U (e x) (e y)) : HasCover U (e '' A) := by
  classical
  obtain ⟨g, hMap, hInj, hStep⟩ := h
  let f (x : W) := if h : ∃ v, e v = x then e (g (Classical.choose h)) else x
  have f_apply (x : V) : f (e x) = e (g x) := by
    have h : ∃ v, e v = e x := ⟨x, rfl⟩
    simp only [f, dif_pos h]
    rw [he (Classical.choose_spec h)]
  refine ⟨f, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨g x, hMap hx, (f_apply x).symm⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hyx
    rw [f_apply, f_apply] at hyx
    exact congrArg e (hInj hx hy (he hyx))
  · rintro _ ⟨x, hx, rfl⟩
    rw [f_apply]
    exact hR _ _ (hStep x hx)

theorem swap {x y : V} (hxy : R x y) (hyx : R y x) : HasCover R ({x, y} : Set V) := by
  classical
  by_cases he : x = y
  · subst y
    exact ⟨id, fun _ hp => hp, fun _ _ _ _ he => he, by simpa using hxy⟩
  let f := Equiv.swap x y
  refine ⟨f, ?_, f.injective.injOn, ?_⟩
  · intro p hp
    rcases hp with hp | hp
    · change p = x at hp
      subst p
      simp [f]
    · change p = y at hp
      subst p
      simp [f]
  · intro p hp
    rcases hp with hp | hp
    · change p = x at hp
      subst p
      simpa [f] using hxy
    · change p = y at hp
      subst p
      simpa [f] using hyx

end HasCover

end NonorthogonalSums

/-!
# Adjacent transpositions on the local grid paths

An even interval is paired by successive transpositions. In an even cycle,
removing vertices at opposite parity leaves two such intervals.
-/

namespace NonorthogonalSums

/-- Pair consecutive points of an interval starting at `first`. -/
def intervalMate (first i : ℕ) : ℕ :=
  if (i - first) % 2 = 0 then i + 1 else i - 1

theorem intervalMate_spec {first len i : ℕ}
    (hEven : len % 2 = 0) (hlo : first ≤ i) (hhi : i < first + len) :
    first ≤ intervalMate first i ∧ intervalMate first i < first + len ∧
    (intervalMate first i = i + 1 ∨ i = intervalMate first i + 1) ∧
    intervalMate first (intervalMate first i) = i := by
  unfold intervalMate
  by_cases hOdd : (i - first) % 2 = 0
  · rw [if_pos hOdd]
    have hNext : (i + 1 - first) % 2 ≠ 0 := by omega
    rw [if_neg hNext]
    omega
  · rw [if_neg hOdd]
    have hPrev : (i - 1 - first) % 2 = 0 := by omega
    rw [if_pos hPrev]
    omega

/-- The matching after rotating the first hole to zero. The second hole
has odd index because the two holes came from opposite parity classes. -/
def twoHoleMate (hole i : ℕ) : ℕ :=
  if i < hole then intervalMate 1 i else intervalMate (hole + 1) i

theorem twoHoleMate_spec {len hole i : ℕ}
    (hEven : len % 2 = 0) (hOdd : hole % 2 = 1) (hHole : hole < len)
    (hi : i < len) (hi0 : i ≠ 0) (hiHole : i ≠ hole) :
    twoHoleMate hole i < len ∧ twoHoleMate hole i ≠ 0 ∧
    twoHoleMate hole i ≠ hole ∧
    (twoHoleMate hole i = i + 1 ∨ i = twoHoleMate hole i + 1) ∧
    twoHoleMate hole (twoHoleMate hole i) = i := by
  by_cases h : i < hole
  · have ⟨hLo, hHi, hStep, hInv⟩ := intervalMate_spec
        (first := 1) (len := hole - 1) (i := i) (by omega) (by omega) (by omega)
    have hLeft : intervalMate 1 i < hole := by omega
    simp only [twoHoleMate, if_pos h, if_pos hLeft]
    exact ⟨hLeft.trans hHole, by omega, hLeft.ne, hStep, hInv⟩
  · have ⟨hLo, hHi, hStep, hInv⟩ := intervalMate_spec
        (first := hole + 1) (len := len - (hole + 1)) (i := i)
        (by omega) (by omega) (by omega)
    have hRight : ¬ intervalMate (hole + 1) i < hole := by omega
    simp only [twoHoleMate, if_neg h, if_neg hRight]
    exact ⟨by omega, by omega, by omega, hStep, hInv⟩

/-- Removing one vertex from an odd cyclic row or column leaves an even
path. This pairs its vertices by adjacent moves modulo the length. -/
theorem cyclic_path_matching {d : ℕ} [NeZero d] (hOdd : d % 2 = 1)
    (hole : ZMod d) :
    ∃ f : ZMod d → ZMod d, ∀ z ≠ hole,
      f z ≠ hole ∧ (f z = z + 1 ∨ f z = z - 1) ∧ f (f z) = z := by
  let f (z : ZMod d) : ZMod d := (intervalMate 1 (z - hole).val : ZMod d) + hole
  refine ⟨f, ?_⟩
  intro z hz
  let t := (z - hole).val
  have ht : t < d := ZMod.val_lt _
  have ht0 : t ≠ 0 := by
    intro h
    exact hz (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h))
  have hVal : (t : ZMod d) = z - hole := ZMod.natCast_zmod_val _
  have ⟨hPos, hLt, hNext, hInv⟩ := intervalMate_spec (first := 1)
    (len := d - 1) (i := t) (by omega) (by omega) (by omega)
  have hvMove : (f z - hole).val = intervalMate 1 t := by
    change ((intervalMate 1 t : ZMod d) + hole - hole).val = intervalMate 1 t
    rw [add_sub_cancel_right, ZMod.val_natCast_of_lt (by omega : intervalMate 1 t < d)]
  refine ⟨?_, ?_, ?_⟩
  · intro hEq
    rw [hEq, sub_self, ZMod.val_zero] at hvMove
    omega
  · rcases hNext with hNext | hPrev
    · left
      change (intervalMate 1 t : ZMod d) + hole = z + 1
      rw [hNext, Nat.cast_add, Nat.cast_one, hVal]
      abel
    · right
      have hCast := congrArg (fun k : ℕ => (k : ZMod d)) hPrev
      push_cast at hCast
      rw [hVal] at hCast
      have hMate : (intervalMate 1 t : ZMod d) = z - hole - 1 := by
        rw [hCast]
        abel
      change (intervalMate 1 t : ZMod d) + hole = z - 1
      rw [hMate]
      abel
  · change (intervalMate 1 (f z - hole).val : ZMod d) + hole = z
    rw [hvMove, hInv, hVal, sub_add_cancel]

/-- Pair an even length interval of representatives in a cyclic column. -/
theorem cyclic_interval_matching {d : ℕ} [NeZero d] {first len : ℕ}
    (hEven : len % 2 = 0) (hBound : first + len ≤ d) :
    ∃ f : ZMod d → ZMod d, ∀ z : ZMod d, first ≤ z.val → z.val < first + len →
      first ≤ (f z).val ∧ (f z).val < first + len ∧
      (f z = z + 1 ∨ f z = z - 1) ∧ f (f z) = z := by
  let f (z : ZMod d) : ZMod d := (intervalMate first z.val : ZMod d)
  refine ⟨f, ?_⟩
  intro z hlo hhi
  obtain ⟨hPos, hLt, hNext, hInv⟩ := intervalMate_spec hEven hlo hhi
  have hv : (f z).val = intervalMate first z.val :=
    ZMod.val_natCast_of_lt (hLt.trans_le hBound)
  refine ⟨by rw [hv]; exact hPos, by rw [hv]; exact hLt, ?_, ?_⟩
  · rcases hNext with h | h
    · left
      dsimp only [f]
      rw [h, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
    · right
      have he := congrArg (fun n : ℕ => (n : ZMod d)) h
      push_cast at he
      rw [ZMod.natCast_zmod_val] at he
      exact eq_sub_of_add_eq he.symm
  · change (intervalMate first (f z).val : ZMod d) = z
    rw [hv, hInv, ZMod.natCast_zmod_val]

end NonorthogonalSums

namespace NonorthogonalSums

abbrev Grid (d : ℕ) := ZMod d × ZMod d

/-- The two selected directions permit horizontal moves off the horizontal
axis and vertical moves off the vertical axis. -/
def gridStep {d : ℕ} (x y : Grid d) : Prop :=
  (x.2 ≠ 0 ∧ y.2 = x.2 ∧ (y.1 = x.1 + 1 ∨ y.1 = x.1 - 1)) ∨
  (x.1 ≠ 0 ∧ y.1 = x.1 ∧ (y.2 = x.2 + 1 ∨ y.2 = x.2 - 1))

def nearAxis {d : ℕ} (a : ZMod d) : Prop :=
  a = 0 ∨ a = 1 ∨ a = -1

def punctured {d : ℕ} : Set (Grid d) :=
  {x | x.1 ≠ 0 ∨ x.2 ≠ 0}

def centralBand {d : ℕ} : Set (Grid d) :=
  {x | nearAxis x.1 ∧ x ∈ punctured}

def column {d : ℕ} (a : ZMod d) (T : Set (ZMod d)) : Set (Grid d) :=
  {x | x.1 = a ∧ x.2 ∈ T}

def columnPair {d : ℕ} (a b : ZMod d) (T : Set (ZMod d)) : Set (Grid d) :=
  {x | (x.1 = a ∨ x.1 = b) ∧ x.2 ∈ T}

def outsideColumns {d : ℕ} (C : Set (ZMod d)) : Set (Grid d) :=
  {x | x.1 ∉ C}

theorem columns_cover {d : ℕ} {C : Set (ZMod d)} (h0 : 0 ∈ C) :
    HasCover gridStep (outsideColumns C) := by
  refine ⟨fun x => (x.1, x.2 + 1), ?_, ?_, ?_⟩
  · exact fun _ hx => hx
  · intro x _ y _ h
    have h₁ := congrArg (fun p : Grid d => p.1) h
    have h₂ := congrArg (fun p : Grid d => p.2) h
    exact Prod.ext h₁ (add_right_cancel h₂)
  · intro x hx
    exact Or.inr ⟨fun hx0 => hx (hx0 ▸ h0), rfl, Or.inl rfl⟩

theorem single_column_cover {d : ℕ} (a : ZMod d) (ha : a ≠ 0)
    (T : Set (ZMod d)) (f : ZMod d → ZMod d)
    (hMap : Set.MapsTo f T T) (hInj : Set.InjOn f T)
    (hStep : ∀ t ∈ T, f t = t + 1 ∨ f t = t - 1) :
    HasCover gridStep (column a T) := by
  refine ⟨fun x => (x.1, f x.2), ?_, ?_, ?_⟩
  · rintro x ⟨hx, ht⟩
    exact ⟨hx, hMap ht⟩
  · rintro x ⟨hx, hxt⟩ y ⟨hy, hyt⟩ he
    exact Prod.ext (hx.trans hy.symm) (hInj hxt hyt (congrArg Prod.snd he))
  · rintro x ⟨hx, ht⟩
    exact Or.inr ⟨hx ▸ ha, rfl, hStep _ ht⟩

private theorem vertical_except {d : ℕ} [NeZero d] (hOdd : d % 2 = 1)
    (a hole : ZMod d) (ha : a ≠ 0) :
    HasCover gridStep (column a {t | t ≠ hole}) := by
  obtain ⟨f, hf⟩ := cyclic_path_matching hOdd hole
  apply single_column_cover a ha _ f
  · exact fun _ h => (hf _ h).1
  · intro x hx y hy he
    exact ((hf _ hx).2.2).symm.trans ((congrArg f he).trans ((hf _ hy).2.2))
  · exact fun _ h => (hf _ h).2.1

private theorem vertical_pair {d : ℕ} (a : ZMod d) (ha : a ≠ 0)
    (h1 : (1 : ZMod d) ≠ 0) :
    HasCover gridStep (column a {t | t = 0 ∨ t = 1}) := by
  classical
  let f (t : ZMod d) : ZMod d := if t = 0 then 1 else 0
  have fzero : f 0 = 1 := if_pos rfl
  have fone : f 1 = 0 := if_neg h1
  apply single_column_cover a ha _ f
  · rintro t (rfl | rfl)
    · exact Or.inr fzero
    · exact Or.inl fone
  · rintro t (rfl | rfl) u (rfl | rfl) he
    · rfl
    · exact False.elim (h1 (fzero.symm.trans (he.trans fone)))
    · exact False.elim (h1 (fzero.symm.trans (he.symm.trans fone)))
    · rfl
  · rintro t (rfl | rfl)
    · exact Or.inl (by simpa using fzero)
    · exact Or.inr (by simpa using fone)

theorem horizontal_pairs {d : ℕ} (a b : ZMod d) (T : Set (ZMod d))
    (hab : a ≠ b) (hStep : b = a + 1 ∨ b = a - 1) (hT : ∀ t ∈ T, t ≠ 0) :
    HasCover gridStep (columnPair a b T) := by
  classical
  let f (p : Grid d) : Grid d := (if p.1 = a then b else a, p.2)
  have hba : b ≠ a := Ne.symm hab
  have hReverse : a = b + 1 ∨ a = b - 1 := by
    rcases hStep with h | h
    · right
      rw [h, add_sub_cancel_right]
    · left
      rw [h, sub_add_cancel]
  apply HasCover.of_involution f
  · rintro ⟨x, t⟩ ⟨hx, ht⟩
    rcases hx with rfl | rfl
    · exact ⟨Or.inr (if_pos rfl), ht⟩
    · exact ⟨Or.inl (if_neg hba), ht⟩
  · rintro ⟨x, t⟩ ⟨hx, _⟩
    rcases hx with rfl | rfl
    · simp [f, hba]
    · simp [f, hba]
  · rintro ⟨x, t⟩ ⟨hx, ht⟩
    refine Or.inl ⟨hT _ ht, rfl, ?_⟩
    rcases hx with rfl | rfl
    · simpa [f] using hStep
    · simpa [f, hba] using hReverse

theorem grid_central_band_cover {d : ℕ} [NeZero d] (hd : 2 < d)
    (hOdd : d % 2 = 1) : HasCover gridStep (centralBand (d := d)) := by
  classical
  have : Nontrivial (ZMod d) := ZMod.nontrivial_iff.mpr (by omega)
  have : Fact (2 < d) := ⟨hd⟩
  have h1 : (1 : ZMod d) ≠ 0 := one_ne_zero
  have hm : (-1 : ZMod d) ≠ 0 := neg_ne_zero.mpr h1
  have hdif : (-1 : ZMod d) ≠ 1 := ZMod.neg_one_ne_one
  let A := columnPair (d := d) 0 1 {t | t = 1}
  let B := columnPair (d := d) 0 (-1) {t | t ≠ 0 ∧ t ≠ 1}
  let C := column (d := d) 1 {t | t ≠ 1}
  let D := column (d := d) (-1) {t | t = 0 ∨ t = 1}
  have cA : HasCover gridStep A := horizontal_pairs 0 1 _ h1.symm
    (Or.inl (zero_add _).symm) (fun t ht => by simpa using (show t = 1 from ht) ▸ h1)
  have cB : HasCover gridStep B := horizontal_pairs 0 (-1) _ hm.symm
    (Or.inr (zero_sub _).symm) (fun _ ht => ht.1)
  have cC : HasCover gridStep C := vertical_except hOdd 1 1 h1
  have cD : HasCover gridStep D := vertical_pair (-1) hm h1
  have dAB : Disjoint A B := by
    rw [Set.disjoint_left]
    intro x ha hb
    exact hb.2.2 ha.2
  have dCD : Disjoint C D := by
    rw [Set.disjoint_left]
    intro x hc he
    exact hdif (he.1.symm.trans hc.1)
  have dAll : Disjoint (A ∪ B) (C ∪ D) := by
    rw [Set.disjoint_left]
    intro x ha hb
    simp only [A, B, C, D, column, columnPair, Set.mem_union, Set.mem_ofPred_eq] at ha hb
    grind
  have hUnion : A ∪ B ∪ (C ∪ D) = centralBand (d := d) := by
    ext x
    simp only [A, B, C, D, column, columnPair, centralBand, nearAxis, punctured,
      Set.mem_union, Set.mem_ofPred_eq]
    grind
  rw [← hUnion]
  exact (cA.union cB dAB).union (cC.union cD dCD) dAll

theorem grid_punctured_cover {d : ℕ} [NeZero d] (hd : 2 < d)
    (hOdd : d % 2 = 1) : HasCover gridStep (punctured (d := d)) := by
  let C : Set (ZMod d) := {x | nearAxis x}
  have h0 : 0 ∈ C := Or.inl rfl
  have hDis : Disjoint (centralBand (d := d)) (outsideColumns C) := by
    rw [Set.disjoint_left]
    intro _ hx hy
    exact hy hx.1
  have hUnion : centralBand (d := d) ∪ outsideColumns C = punctured := by
    ext x
    simp only [centralBand, outsideColumns, C, punctured, nearAxis, Set.mem_union,
      Set.mem_ofPred_eq]
    grind
  rw [← hUnion]
  exact (grid_central_band_cover hd hOdd).union (columns_cover h0) hDis

def isCorner {d : ℕ} (p : Grid d) : Prop :=
  (p.1 = 1 ∨ p.1 = -1) ∧ (p.2 = 1 ∨ p.2 = -1)

private theorem grid_far_column_cover {d : ℕ} [NeZero d] (hd : 2 < d)
    (hOdd : d % 2 = 1) (z : Grid d) (hz : ¬ nearAxis z.1) :
    HasCover gridStep (punctured \ {z}) := by
  let A : Set (Grid d) := column z.1 {t | t ≠ z.2}
  let C : Set (ZMod d) := {t | nearAxis t ∨ t = z.1}
  let B := outsideColumns C
  have hz0 : z.1 ≠ 0 := fun e => hz (Or.inl e)
  have h0 : 0 ∈ C := Or.inl (Or.inl rfl)
  have cA : HasCover gridStep A := vertical_except hOdd z.1 z.2 hz0
  have cB : HasCover gridStep B := columns_cover h0
  have dAB : Disjoint A B := by
    rw [Set.disjoint_left]
    intro x hx hy
    exact hy (Or.inr hx.1)
  have dRest : Disjoint centralBand (A ∪ B) := by
    rw [Set.disjoint_left]
    intro x hx hy
    rcases hy with ha | hb
    · exact hz (ha.1 ▸ hx.1)
    · exact hb (Or.inl hx.1)
  have hSplit : centralBand ∪ (A ∪ B) = punctured \ {z} := by
    ext x
    simp only [A, B, C, centralBand, column, outsideColumns, punctured,
      Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_ofPred_eq, Prod.ext_iff]
    have nearZero : nearAxis (0 : ZMod d) := Or.inl rfl
    grind
  rw [← hSplit]
  exact (grid_central_band_cover hd hOdd).union (cA.union cB dAB) dRest

private theorem grid_axis_one_cover {d : ℕ} (hd : 2 < d) :
    HasCover gridStep (punctured \ ({(1, 0)} : Set (Grid d))) := by
  have : Nontrivial (ZMod d) := ZMod.nontrivial_iff.mpr (by omega)
  have hn : (1 : ZMod d) ≠ 0 := one_ne_zero
  let A := columnPair (d := d) 0 1 {t | t ≠ 0}
  let B := outsideColumns (d := d) {t | t = 0 ∨ t = 1}
  have cA : HasCover gridStep A := horizontal_pairs 0 1 _ hn.symm
    (Or.inl (zero_add _).symm) (fun _ ht => ht)
  have cB : HasCover gridStep B := columns_cover (Or.inl rfl)
  have hD : Disjoint A B := by
    rw [Set.disjoint_left]
    intro x hx hy
    exact hy hx.1
  have hSplit : A ∪ B = punctured \ ({(1, 0)} : Set (Grid d)) := by
    ext x
    simp only [A, B, columnPair, outsideColumns, punctured, Set.mem_union,
      Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_ofPred_eq, Prod.ext_iff]
    grind
  rw [← hSplit]
  exact cA.union cB hD

private theorem grid_cover_transport {d : ℕ} (e : Grid d ≃ Grid d)
    (h0 : e 0 = 0) (hStep : ∀ p q, gridStep p q → gridStep (e p) (e q))
    {z : Grid d} (h : HasCover gridStep (punctured \ {z})) :
    HasCover gridStep (punctured \ {e z}) := by
  have hPoint (x : Grid d) : x ∈ punctured ↔ x ≠ 0 := by
    simp only [punctured, Set.mem_ofPred_eq, ne_eq, Prod.ext_iff, Prod.fst_zero,
      Prod.snd_zero, not_and_or]
  have hf : e '' (punctured \ {z}) = punctured \ {e z} := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    have hp : e x ≠ 0 ↔ x ≠ 0 := by
      calc e x ≠ 0 ↔ e x ≠ e 0 := by rw [h0]
           _ ↔ x ≠ 0 := not_congr e.injective.eq_iff
    have hz' : e x ∈ punctured \ {e z} ↔ x ∈ punctured \ {z} := by
      simp only [Set.mem_sdiff, Set.mem_singleton_iff, hPoint, hp, e.injective.eq_iff]
    rw [hz']
    constructor
    · rintro ⟨v, hv, hvx⟩
      exact (e.injective hvx) ▸ hv
    · intro hx
      exact ⟨x, hx, rfl⟩
  rw [← hf]
  exact h.transport e hStep

private def flipFirst (d : ℕ) : Grid d ≃ Grid d where
  toFun := fun p => (-p.1, p.2)
  invFun := fun p => (-p.1, p.2)
  left_inv := by intro p; simp
  right_inv := by intro p; simp

private theorem flipFirst_gridStep {d : ℕ} (p q : Grid d) (h : gridStep p q) :
    gridStep (flipFirst d p) (flipFirst d q) := by
  rcases h with ⟨h0, hy, hDir⟩ | ⟨h0, hx, hDir⟩
  · left
    refine ⟨h0, hy, ?_⟩
    rcases hDir with h | h
    · right
      change -q.1 = -p.1 - 1
      rw [h]
      abel
    · left
      change -q.1 = -p.1 + 1
      rw [h]
      abel
  · right
    exact ⟨neg_ne_zero.mpr h0, congrArg Neg.neg hx, hDir⟩

private theorem transpose_gridStep {d : ℕ} (p q : Grid d) (h : gridStep p q) :
    gridStep (Equiv.prodComm _ _ p) (Equiv.prodComm _ _ q) := by
  exact h.elim Or.inr Or.inl

private theorem grid_axis_cover {d : ℕ} (hd : 2 < d) (a : ZMod d)
    (ha : a = 1 ∨ a = -1) : HasCover gridStep (punctured \ {(a, 0)}) := by
  rcases ha with rfl | rfl
  · exact grid_axis_one_cover hd
  · exact grid_cover_transport (flipFirst d) (by simp [flipFirst])
      flipFirst_gridStep (grid_axis_one_cover hd)

/-- With the origin and one additional noncorner removed, the remaining grid
still has a one-to-one choice of internal neighbors. -/
theorem grid_noncorner_cover {d : ℕ} [NeZero d] (hd : 2 < d)
    (hOdd : d % 2 = 1) {z : Grid d} (hz : z ∈ punctured) (hc : ¬ isCorner z) :
    HasCover gridStep (punctured \ {z}) := by
  classical
  by_cases h₁ : nearAxis z.1
  · by_cases h₂ : nearAxis z.2
    · obtain ⟨a, b⟩ := z
      change a ≠ 0 ∨ b ≠ 0 at hz
      have hAxis : (a = 0 ∧ (b = 1 ∨ b = -1)) ∨
          (b = 0 ∧ (a = 1 ∨ a = -1)) := by
        unfold isCorner at hc
        unfold nearAxis at h₁ h₂
        dsimp only at h₁ h₂ hc
        grind
      rcases hAxis with ⟨rfl, hb⟩ | ⟨rfl, ha⟩
      · exact grid_cover_transport (Equiv.prodComm _ _) rfl transpose_gridStep
          (grid_axis_cover hd b hb)
      · exact grid_axis_cover hd a ha
    · exact grid_cover_transport (Equiv.prodComm _ _) rfl transpose_gridStep
        (grid_far_column_cover hd hOdd (Equiv.prodComm _ _ z) h₂)
  · exact grid_far_column_cover hd hOdd z h₁

end NonorthogonalSums

namespace NonorthogonalSums

def cycle8Step (x y : ZMod 8) : Prop :=
  y = x + 1 ∨ y = x - 1

private theorem odd_displacement {a b : ZMod 8} (ha : a.val % 2 = 0)
    (hb : b.val % 2 = 1) : (b - a).val % 2 = 1 := by
  have haLt := ZMod.val_lt a
  have hbLt := ZMod.val_lt b
  by_cases hab : a.val ≤ b.val
  · rw [ZMod.val_sub hab]
    omega
  · have hNe : a - b ≠ 0 := by
      intro h
      have hEq := congrArg ZMod.val (sub_eq_zero.mp h)
      omega
    rw [← neg_sub a b, ZMod.neg_val, if_neg hNe, ZMod.val_sub (by omega)]
    omega

/-- A deleted even vertex and a deleted odd vertex leave even paths. -/
theorem cycle8_cover_without_pair (a b : ZMod 8) (ha : a.val % 2 = 0)
    (hb : b.val % 2 = 1) :
    HasCover cycle8Step {x | x ≠ a ∧ x ≠ b} := by
  let h := (b - a).val
  let f (x : ZMod 8) := (twoHoleMate h (x - a).val : ZMod 8) + a
  have hOdd : h % 2 = 1 := odd_displacement ha hb
  have hLt : h < 8 := ZMod.val_lt _
  have f_spec (x : ZMod 8) (hx : x ≠ a ∧ x ≠ b) :
      (f x ≠ a ∧ f x ≠ b) ∧ cycle8Step x (f x) ∧ f (f x) = x := by
    let i := (x - a).val
    have hi : i < 8 := ZMod.val_lt _
    have hi0 : i ≠ 0 := by
      intro hi0
      exact hx.1 (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp hi0))
    have hiH : i ≠ h := by
      intro he
      have he' : x - a = b - a := ZMod.val_injective 8 he
      exact hx.2 (by simpa only [sub_add_cancel] using congrArg (· + a) he')
    have ⟨hMove, h0, hHole, hDir, hInv⟩ :=
      twoHoleMate_spec (by decide : 8 % 2 = 0) hOdd hLt hi hi0 hiH
    have hv : (f x - a).val = twoHoleMate h i := by
      change ((twoHoleMate h i : ZMod 8) + a - a).val = _
      rw [add_sub_cancel_right, ZMod.val_natCast_of_lt hMove]
    have hCast : (i : ZMod 8) = x - a := ZMod.natCast_zmod_val _
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro hEq
      rw [hEq, sub_self, ZMod.val_zero] at hv
      exact h0 hv.symm
    · intro hEq
      rw [hEq] at hv
      exact hHole hv.symm
    · rcases hDir with hNext | hPrev
      · left
        change (twoHoleMate h i : ZMod 8) + a = x + 1
        rw [hNext, Nat.cast_add, Nat.cast_one, hCast]
        abel
      · right
        have he := congrArg (fun z : ℕ => (z : ZMod 8)) hPrev
        push_cast at he
        rw [hCast] at he
        change (twoHoleMate h i : ZMod 8) + a = x - 1
        rw [eq_sub_of_add_eq he.symm]
        abel
    · change (twoHoleMate h (f x - a).val : ZMod 8) + a = x
      rw [hv, hInv, hCast, sub_add_cancel]
  exact HasCover.of_involution f (fun x hx => (f_spec x hx).1)
    (fun x hx => (f_spec x hx).2.2) (fun x hx => (f_spec x hx).2.1)

end NonorthogonalSums

namespace NonorthogonalSums

def isCoreAxis {d : ℕ} (p : Grid d) : Prop :=
  (p.1 = 0 ∧ (p.2 = 1 ∨ p.2 = -1)) ∨
  (p.2 = 0 ∧ (p.1 = 1 ∨ p.1 = -1))

def gridCore {d : ℕ} : Set (Grid d) :=
  {p | nearAxis p.1 ∧ nearAxis p.2 ∧ p ∈ punctured}

def coreExterior {d : ℕ} : Set (Grid d) :=
  {p | ¬ nearAxis p.1 ∨ ¬ nearAxis p.2}

private def coreVertex {d : ℕ} (i : ZMod 8) : Grid d :=
  (![ (0, 1), (1, 1), (1, 0), (1, -1),
      (0, -1), (-1, -1), (-1, 0), (-1, 1) ] : Fin 8 → Grid d) i

private theorem coreVertex_injective {d : ℕ} (hd : 2 < d) :
    Function.Injective (coreVertex (d := d)) := by
  have : Nontrivial (ZMod d) := ZMod.nontrivial_iff.mpr (by omega)
  have : Fact (2 < d) := ⟨hd⟩
  have h1 : (1 : ZMod d) ≠ 0 := one_ne_zero
  have h21 : (-1 : ZMod d) ≠ 1 := ZMod.neg_one_ne_one
  have h2 : (-1 : ZMod d) ≠ 0 := neg_ne_zero.mpr h1
  intro i j he
  fin_cases i <;> fin_cases j <;>
    first | rfl | simp [coreVertex, Prod.ext_iff, h1, h1.symm, h2, h2.symm, h21, h21.symm] at he

theorem gridStep_symm {d : ℕ} : ∀ ⦃x y : Grid d⦄, gridStep x y → gridStep y x := by
  have adj (x y : ZMod d) (h : y = x + 1 ∨ y = x - 1) :
      x = y + 1 ∨ x = y - 1 := by
    rcases h with rfl | rfl
    · exact Or.inr (add_sub_cancel_right x 1).symm
    · exact Or.inl (sub_add_cancel x 1).symm
  intro x y h
  rcases h with ⟨h0, he, hs⟩ | ⟨h0, he, hs⟩
  · exact Or.inl ⟨he.symm ▸ h0, he.symm, adj _ _ hs⟩
  · exact Or.inr ⟨he.symm ▸ h0, he.symm, adj _ _ hs⟩

private theorem coreVertex_next {d : ℕ} (hd : 2 < d) (i : ZMod 8) :
    gridStep (coreVertex (d := d) i) (coreVertex (i + 1)) := by
  have : Nontrivial (ZMod d) := ZMod.nontrivial_iff.mpr (by omega)
  have h1 : (1 : ZMod d) ≠ 0 := one_ne_zero
  have h2 : (-1 : ZMod d) ≠ 0 := neg_ne_zero.mpr h1
  fin_cases i
  · exact Or.inl ⟨h1, rfl, Or.inl (zero_add _).symm⟩
  · exact Or.inr ⟨h1, rfl, Or.inr (sub_self _).symm⟩
  · exact Or.inr ⟨h1, rfl, Or.inr (zero_sub _).symm⟩
  · exact Or.inl ⟨h2, rfl, Or.inr (sub_self _).symm⟩
  · exact Or.inl ⟨h2, rfl, Or.inr (zero_sub _).symm⟩
  · exact Or.inr ⟨h2, rfl, Or.inl (neg_add_cancel _).symm⟩
  · exact Or.inr ⟨h2, rfl, Or.inl (zero_add _).symm⟩
  · exact Or.inl ⟨h1, rfl, Or.inl (neg_add_cancel _).symm⟩

private theorem coreVertex_step {d : ℕ} (hd : 2 < d) (i j : ZMod 8)
    (h : cycle8Step i j) : gridStep (coreVertex (d := d) i) (coreVertex j) := by
  rcases h with rfl | rfl
  · exact coreVertex_next hd i
  · apply gridStep_symm
    simpa only [sub_add_cancel] using coreVertex_next hd (i - 1)

private theorem coreVertex_mem {d : ℕ} (hd : 2 < d) (i : ZMod 8) :
    coreVertex (d := d) i ∈ gridCore := by
  have : Nontrivial (ZMod d) := ZMod.nontrivial_iff.mpr (by omega)
  have h1 : (1 : ZMod d) ≠ 0 := one_ne_zero
  fin_cases i <;> simp [coreVertex, gridCore, nearAxis, punctured, h1]

private theorem coreVertex_surj {d : ℕ} {p : Grid d} (hp : p ∈ gridCore) :
    ∃ i : ZMod 8, coreVertex i = p := by
  obtain ⟨x, y⟩ := p
  change nearAxis x ∧ nearAxis y ∧ (x ≠ 0 ∨ y ≠ 0) at hp
  obtain ⟨hx, hy, hp⟩ := hp
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact False.elim (hp.elim (fun h => h rfl) (fun h => h rfl))
  · exact ⟨0, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨6, rfl⟩
  · exact ⟨7, rfl⟩
  · exact ⟨5, rfl⟩

private theorem coreAxis_even {d : ℕ} {p : Grid d} (hp : isCoreAxis p) :
    ∃ i : ZMod 8, i.val % 2 = 0 ∧ coreVertex i = p := by
  obtain ⟨x, y⟩ := p
  change (x = 0 ∧ (y = 1 ∨ y = -1)) ∨ (y = 0 ∧ (x = 1 ∨ x = -1)) at hp
  rcases hp with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
  · exact ⟨0, by decide, rfl⟩
  · exact ⟨4, by decide, rfl⟩
  · exact ⟨2, by decide, rfl⟩
  · exact ⟨6, by decide, rfl⟩

private theorem coreCorner_odd {d : ℕ} {p : Grid d} (hp : isCorner p) :
    ∃ i : ZMod 8, i.val % 2 = 1 ∧ coreVertex i = p := by
  obtain ⟨x, y⟩ := p
  change (x = 1 ∨ x = -1) ∧ (y = 1 ∨ y = -1) at hp
  rcases hp with ⟨rfl | rfl, rfl | rfl⟩
  · exact ⟨1, by decide, rfl⟩
  · exact ⟨3, by decide, rfl⟩
  · exact ⟨7, by decide, rfl⟩
  · exact ⟨5, by decide, rfl⟩

theorem grid_core_cover_without_pair {d : ℕ} (hd : 2 < d) {axis corner : Grid d}
    (ha : isCoreAxis axis) (hc : isCorner corner) :
    HasCover gridStep (gridCore \ {axis, corner}) := by
  obtain ⟨a, he, rfl⟩ := coreAxis_even ha
  obtain ⟨b, ho, rfl⟩ := coreCorner_odd hc
  have hInj : Function.Injective (coreVertex (d := d)) := coreVertex_injective hd
  have hImage : coreVertex (d := d) '' {i | i ≠ a ∧ i ≠ b} =
      gridCore \ {coreVertex a, coreVertex b} := by
    ext p
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨coreVertex_mem hd i, fun h => h.elim (fun h => hi.1 (hInj h))
        (fun h => hi.2 (hInj h))⟩
    · rintro ⟨hp, hh⟩
      obtain ⟨i, rfl⟩ := coreVertex_surj hp
      exact ⟨i, ⟨fun h => hh (Or.inl (congrArg coreVertex h)),
        fun h => hh (Or.inr (congrArg coreVertex h))⟩, rfl⟩
  rw [← hImage]
  exact (cycle8_cover_without_pair a b he ho).image coreVertex hInj (coreVertex_step hd)

end NonorthogonalSums

namespace NonorthogonalSums

private theorem outside_coordinates {d : ℕ} [NeZero d] (hd : 2 < d)
    (t : ZMod d) : ¬ nearAxis t ↔ 2 ≤ t.val ∧ t.val < d - 1 := by
  have : Nontrivial (ZMod d) := ZMod.nontrivial_iff.mpr (by omega)
  have hOne : (1 : ZMod d) ≠ 0 := one_ne_zero
  have hValOne : (1 : ZMod d).val = 1 := ZMod.val_one'' (by omega)
  have hValNeg : (-1 : ZMod d).val = d - 1 := by
    rw [ZMod.neg_val, if_neg hOne, hValOne]
  have h0 : t = 0 ↔ t.val = 0 := (ZMod.val_eq_zero t).symm
  have h1 : t = 1 ↔ t.val = 1 := by
    rw [← hValOne]
    exact (ZMod.val_injective d).eq_iff.symm
  have h2 : t = -1 ↔ t.val = d - 1 := by
    rw [← hValNeg]
    exact (ZMod.val_injective d).eq_iff.symm
  have ht := ZMod.val_lt t
  simp only [nearAxis, h0, h1, h2, not_or]
  omega

theorem grid_exterior_cover {d : ℕ} [NeZero d] (hd : 2 < d)
    (hOdd : d % 2 = 1) : HasCover gridStep (coreExterior (d := d)) := by
  have : Nontrivial (ZMod d) := ZMod.nontrivial_iff.mpr (by omega)
  have : Fact (2 < d) := ⟨hd⟩
  have hOne : (1 : ZMod d) ≠ 0 := one_ne_zero
  have hNeg : (-1 : ZMod d) ≠ 0 := neg_ne_zero.mpr hOne
  have hDiff : (-1 : ZMod d) ≠ 1 := ZMod.neg_one_ne_one
  let A := outsideColumns (d := d) {t | nearAxis t}
  let T : Set (ZMod d) := {t | ¬ nearAxis t}
  let B := columnPair 0 1 T
  let C := column (-1) T
  have cA : HasCover gridStep A := columns_cover (Or.inl rfl)
  have cB : HasCover gridStep B := horizontal_pairs 0 1 T hOne.symm
    (Or.inl (zero_add _).symm) (fun t hT ht => hT (Or.inl ht))
  obtain ⟨f, hf⟩ := cyclic_interval_matching (d := d) (first := 2)
    (len := d - 3) (by omega) (by omega)
  have hT (t : ZMod d) : t ∈ T ↔ 2 ≤ t.val ∧ t.val < 2 + (d - 3) := by
    change ¬ nearAxis t ↔ _
    rw [outside_coordinates hd t]
    omega
  have fSpec (t : ZMod d) (ht : t ∈ T) := hf t ((hT t).1 ht).1 ((hT t).1 ht).2
  have cC : HasCover gridStep C := single_column_cover (-1) hNeg T f
    (fun t ht => (hT (f t)).2 ⟨(fSpec t ht).1, (fSpec t ht).2.1⟩)
    (fun x hx y hy hEq => ((fSpec x hx).2.2.2).symm.trans
      ((congrArg f hEq).trans (fSpec y hy).2.2.2))
    (fun t ht => (fSpec t ht).2.2.1)
  have dBC : Disjoint B C := by
    rw [Set.disjoint_left]
    intro x hx he
    rcases hx.1 with hx | hx
    · exact hNeg (he.1.symm.trans hx)
    · exact hDiff (he.1.symm.trans hx)
  have dAll : Disjoint A (B ∪ C) := by
    rw [Set.disjoint_left]
    intro x hx he
    apply hx
    rcases he with hb | hc
    · exact hb.1.elim Or.inl (fun h => Or.inr (Or.inl h))
    · exact Or.inr (Or.inr hc.1)
  have hUnion : A ∪ (B ∪ C) = coreExterior := by
    ext x
    simp only [A, T, B, C, outsideColumns, columnPair, column, coreExterior,
      Set.mem_union, Set.mem_ofPred_eq, nearAxis]
    grind
  rw [← hUnion]
  exact cA.union (cB.union cC dBC) dAll

theorem grid_cover_without_corner_and_axis {d : ℕ} [NeZero d]
    (hd : 2 < d) (hOdd : d % 2 = 1) {axis corner : Grid d}
    (ha : isCoreAxis axis) (hc : isCorner corner) :
    HasCover gridStep (punctured \ {axis, corner}) := by
  have dCore : Disjoint (gridCore \ {axis, corner}) coreExterior := by
    rw [Set.disjoint_left]
    rintro p ⟨hp, _⟩ (h | h)
    · exact h hp.1
    · exact h hp.2.1
  have hUnion : (gridCore \ {axis, corner}) ∪ coreExterior = punctured \ {axis, corner} := by
    ext z
    simp only [gridCore, coreExterior, isCoreAxis, isCorner, punctured, nearAxis, Set.mem_union,
      Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at *
    grind
  rw [← hUnion]
  exact (grid_core_cover_without_pair hd ha hc).union (grid_exterior_cover hd hOdd) dCore

end NonorthogonalSums

namespace NonorthogonalSums

abbrev TwoGrids (d : ℕ) := Bool × Grid d

/-- Moves within a slice use its grid edges. A move to the other slice is
an eligible translation by the plane displacement, or its reverse. -/
def joinedStep {d : ℕ} (u : Grid d) (eligible : Grid d → Prop)
    (p q : TwoGrids d) : Prop :=
  (p.1 = q.1 ∧ gridStep p.2 q.2) ∨
  (p.1 = false ∧ q.1 = true ∧ q.2 = p.2 + u ∧ eligible p.2) ∨
  (p.1 = true ∧ q.1 = false ∧ p.2 = q.2 + u ∧ eligible q.2)

def layer {d : ℕ} (b : Bool) (S : Set (Grid d)) : Set (TwoGrids d) :=
  {p | p.1 = b ∧ p.2 ∈ S}

private theorem cover_layer {d : ℕ} (u : Grid d) (eligible : Grid d → Prop)
    (b : Bool) {S : Set (Grid d)} (hS : HasCover gridStep S) :
    HasCover (joinedStep u eligible) (layer b S) := by
  let f (p : Grid d) : TwoGrids d := (b, p)
  have hf : Function.Injective f := fun _ _ h => congrArg Prod.snd h
  have hImg : f '' S = layer b S := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨rfl, hx⟩
    · rintro ⟨hb, hx⟩
      exact ⟨p.2, hx, Prod.ext hb.symm rfl⟩
  rw [← hImg]
  exact hS.image f hf (fun _ _ hs => Or.inl ⟨rfl, hs⟩)

private theorem cross_swap {d : ℕ} (u x : Grid d) {eligible : Grid d → Prop}
    (hx : eligible x) :
    HasCover (joinedStep u eligible) ({(false, x), (true, x + u)} : Set (TwoGrids d)) :=
  HasCover.swap (Or.inr (Or.inl ⟨rfl, rfl, rfl, hx⟩))
    (Or.inr (Or.inr ⟨rfl, rfl, rfl, hx⟩))

private theorem cross_start {d : ℕ} (u x : Grid d) {eligible : Grid d → Prop}
    (hx : eligible x) :
    HasCover (joinedStep u eligible) (layer false {x} ∪ layer true {x + u}) := by
  have hSet : layer false {x} ∪ layer true {x + u} =
      ({(false, x), (true, x + u)} : Set (TwoGrids d)) := by
    ext p
    simp [layer, Prod.ext_iff]
  rw [hSet]
  exact cross_swap u x hx

private theorem cross_extend {d : ℕ} (u x : Grid d) {eligible : Grid d → Prop}
    {A B : Set (Grid d)} (h : HasCover (joinedStep u eligible) (layer false A ∪ layer true B))
    (hA : x ∉ A) (hB : x + u ∉ B) (hElig : eligible x) :
    HasCover (joinedStep u eligible)
      (layer false (insert x A) ∪ layer true (insert (x + u) B)) := by
  let C : Set (TwoGrids d) := {(false, x), (true, x + u)}
  have hD : Disjoint (layer false A ∪ layer true B) C := by
    rw [Set.disjoint_left]
    intro p hp hc
    simp only [C, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
    rcases hc with rfl | rfl
    · exact hA (by simpa [layer] using hp)
    · exact hB (by simpa [layer] using hp)
  have hSet : (layer false A ∪ layer true B) ∪ C =
      layer false (insert x A) ∪ layer true (insert (x + u) B) := by
    ext p
    simp only [C, layer, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_ofPred_eq, Prod.ext_iff]
    tauto
  rw [← hSet]
  exact h.union (cross_swap u x hElig) hD

private theorem join_glue {d : ℕ} (u : Grid d) {eligible : Grid d → Prop}
    (A B : Set (Grid d)) (hA : HasCover gridStep Aᶜ) (hB : HasCover gridStep Bᶜ)
    (hCross : HasCover (joinedStep u eligible) (layer false A ∪ layer true B)) :
    HasCover (joinedStep u eligible) Set.univ := by
  have dInterior : Disjoint (layer false Aᶜ) (layer true Bᶜ) := by
    rw [Set.disjoint_left]
    rintro p ⟨hf, _⟩ ⟨ht, _⟩
    exact Bool.false_ne_true (hf.symm.trans ht)
  have dAll : Disjoint (layer false Aᶜ ∪ layer true Bᶜ) (layer false A ∪ layer true B) := by
    rw [Set.disjoint_left]
    intro p h₁ h₂
    simp only [layer, Set.mem_union, Set.mem_ofPred_eq, Set.mem_compl_iff] at h₁ h₂
    grind
  have hUnion : (layer false Aᶜ ∪ layer true Bᶜ) ∪ (layer false A ∪ layer true B) =
      Set.univ := by
    ext p
    obtain ⟨b, x⟩ := p
    cases b <;> simp [layer, or_comm] <;> exact em _
  rw [← hUnion]
  exact ((cover_layer u eligible false hA).union (cover_layer u eligible true hB)
    dInterior).union hCross dAll

theorem mem_punctured_iff {d : ℕ} (p : Grid d) : p ∈ punctured ↔ p ≠ 0 := by
  simp only [punctured, Set.mem_ofPred_eq, ne_eq, Prod.ext_iff, Prod.fst_zero,
    Prod.snd_zero, not_and_or]

private theorem neg_choice {d : ℕ} {t : ZMod d} (h : t = 1 ∨ t = -1) :
    -t = 1 ∨ -t = -1 := by
  rcases h with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl (neg_neg _)

theorem isCorner_neg {d : ℕ} (p : Grid d) : isCorner (-p) ↔ isCorner p := by
  have forward (q : Grid d) (h : isCorner q) : isCorner (-q) :=
    ⟨neg_choice h.1, neg_choice h.2⟩
  exact ⟨fun h => neg_neg p ▸ forward (-p) h, forward p⟩

private theorem two_origin_swaps {d : ℕ} (u : Grid d) {eligible : Grid d → Prop}
    (hu : u ≠ 0) (h0 : eligible 0) (hNeg : eligible (-u)) :
    HasCover (joinedStep u eligible)
      (layer false {-u, 0} ∪ layer true {0, u}) := by
  have h := cross_start u 0 h0
  have h₁ : (-u : Grid d) ∉ ({0} : Set (Grid d)) := by simpa using hu
  have h₂ : -u + u ∉ ({(0 : Grid d) + u} : Set (Grid d)) := by simpa [eq_comm] using hu
  simpa only [neg_add_cancel, zero_add] using cross_extend u (-u) h h₁ h₂ hNeg

theorem joined_grid_zero_cover {d : ℕ} [NeZero d] (hd : 2 < d) (hOdd : d % 2 = 1)
    {eligible : Grid d → Prop} (h0 : eligible 0) :
    HasCover (joinedStep 0 eligible) Set.univ := by
  have hC : HasCover gridStep ({(0 : Grid d)} : Set (Grid d))ᶜ := by
    have he : ({(0 : Grid d)} : Set (Grid d))ᶜ = punctured := by
      ext x
      simp [mem_punctured_iff]
    rw [he]
    exact grid_punctured_cover hd hOdd
  apply join_glue 0 {0} {0} hC hC
  simpa only [zero_add] using cross_start (0 : Grid d) 0 h0

theorem joined_grid_noncorner_cover {d : ℕ} [NeZero d] (hd : 2 < d) (hOdd : d % 2 = 1)
    (u : Grid d) {eligible : Grid d → Prop}
    (hu : u ≠ 0) (hc : ¬ isCorner u) (h0 : eligible 0) (hNeg : eligible (-u)) :
    HasCover (joinedStep u eligible) Set.univ := by
  have eA : ({-u, 0} : Set (Grid d))ᶜ = punctured \ {-u} := by
    ext x
    simp [mem_punctured_iff, and_comm]
  have eB : ({0, u} : Set (Grid d))ᶜ = punctured \ {u} := by
    ext x
    simp [mem_punctured_iff]
  refine join_glue u {-u, 0} {0, u} ?_ ?_ (two_origin_swaps u hu h0 hNeg)
  · rw [eA]
    exact grid_noncorner_cover hd hOdd ((mem_punctured_iff _).mpr (neg_ne_zero.mpr hu))
      (fun h => hc ((isCorner_neg u).mp h))
  · rw [eB]
    exact grid_noncorner_cover hd hOdd ((mem_punctured_iff _).mpr hu) hc

private theorem coreAxis_ne_zero {d : ℕ} (hd : 2 < d) {p : Grid d}
    (hp : isCoreAxis p) : p ≠ 0 := by
  have : Nontrivial (ZMod d) := ZMod.nontrivial_iff.mpr (by omega)
  rintro rfl
  simp [isCoreAxis] at hp

private theorem corner_ne_zero {d : ℕ} (hd : 2 < d) {p : Grid d}
    (hp : isCorner p) : p ≠ 0 := by
  have : Nontrivial (ZMod d) := ZMod.nontrivial_iff.mpr (by omega)
  rintro rfl
  simp [isCorner] at hp

private theorem axis_not_corner {d : ℕ} (hd : 2 < d) {p : Grid d}
    (ha : isCoreAxis p) : ¬ isCorner p := by
  have : Nontrivial (ZMod d) := ZMod.nontrivial_iff.mpr (by omega)
  intro hc
  rcases ha with ⟨ha, _⟩ | ⟨ha, _⟩
  · have hm := hc.1
    rw [ha] at hm
    simp at hm
  · have hm := hc.2
    rw [ha] at hm
    simp at hm

theorem joined_grid_corner_cover {d : ℕ} [NeZero d] (hd : 2 < d) (hOdd : d % 2 = 1)
    (u : Grid d) {eligible : Grid d → Prop}
    (hc : isCorner u) (h0 : eligible 0) (hNeg : eligible (-u))
    (hAxis : eligible (0, -u.2) ∨ eligible (-u.1, 0)) :
    HasCover (joinedStep u eligible) Set.univ := by
  have hasExtra : ∃ w : Grid d, isCoreAxis w ∧ isCoreAxis (w + u) ∧ eligible w := by
    rcases hAxis with h | h
    · refine ⟨(0, -u.2), Or.inl ⟨rfl, neg_choice hc.2⟩, Or.inr ⟨?_, ?_⟩, h⟩
      · change -u.2 + u.2 = 0
        exact neg_add_cancel _
      · change 0 + u.1 = 1 ∨ 0 + u.1 = -1
        simpa only [zero_add] using hc.1
    · refine ⟨(-u.1, 0), Or.inr ⟨rfl, neg_choice hc.1⟩, Or.inl ⟨?_, ?_⟩, h⟩
      · change -u.1 + u.1 = 0
        exact neg_add_cancel _
      · change 0 + u.2 = 1 ∨ 0 + u.2 = -1
        simpa only [zero_add] using hc.2
  obtain ⟨w, hW, hWu, hE⟩ := hasExtra
  have hNc : isCorner (-u) := (isCorner_neg u).mpr hc
  have hA : w ∉ ({-u, 0} : Set (Grid d)) := by
    intro hp
    rcases hp with h | h
    · exact axis_not_corner hd hW (h.symm ▸ hNc)
    · exact coreAxis_ne_zero hd hW h
  have hB : w + u ∉ ({0, u} : Set (Grid d)) := by
    intro hp
    rcases hp with h | h
    · exact coreAxis_ne_zero hd hWu h
    · exact axis_not_corner hd hWu (h.symm ▸ hc)
  have cross := cross_extend u w
    (two_origin_swaps u (corner_ne_zero hd hc) h0 hNeg) hA hB hE
  have eqA : (insert w ({-u, 0} : Set (Grid d)))ᶜ = punctured \ {w, -u} := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_sdiff, mem_punctured_iff]
    tauto
  have eqB : (insert (w + u) ({0, u} : Set (Grid d)))ᶜ =
      punctured \ {w + u, u} := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_sdiff, mem_punctured_iff]
    tauto
  refine join_glue u _ _ ?_ ?_ cross
  · rw [eqA]
    exact grid_cover_without_corner_and_axis hd hOdd hW hNc
  · rw [eqB]
    exact grid_cover_without_corner_and_axis hd hOdd hWu hc

/-- Two slices can be fully covered when cross-slice eligibility is an
affine alternating pairing with a nonzero value at the origins. -/
theorem joined_grid_affine_cover {d : ℕ} [NeZero d] {C : Type*} [AddCommGroup C]
    (hd : 2 < d) (hOdd : d % 2 = 1)
    (φ : ZMod d →+ C) (hφ : Function.Injective φ) (s : C) (hs : s ≠ 0)
    (u : Grid d) :
    HasCover (joinedStep u (fun x => s + φ (x.1 * u.2 - x.2 * u.1) ≠ 0)) Set.univ := by
  have : Fact (2 < d) := ⟨hd⟩
  let eligible (x : Grid d) := s + φ (x.1 * u.2 - x.2 * u.1) ≠ 0
  have h0 : eligible 0 := by
    simpa [eligible] using hs
  have hNeg : eligible (-u) := by
    have h : (-u).1 * u.2 - (-u).2 * u.1 = 0 := by
      change (-u.1) * u.2 - (-u.2) * u.1 = 0
      ring
    change s + φ ((-u).1 * u.2 - (-u).2 * u.1) ≠ 0
    rw [h, map_zero, add_zero]
    exact hs
  change HasCover (joinedStep u eligible) Set.univ
  by_cases hu : u = 0
  · rw [hu]
    exact joined_grid_zero_cover hd hOdd h0
  · by_cases hc : isCorner u
    · refine joined_grid_corner_cover hd hOdd u hc h0 hNeg ?_
      let p := u.1 * u.2
      have hsign : p = 1 ∨ p = -1 := by
        rcases hc.1 with h₁ | h₁ <;> rcases hc.2 with h₂ | h₂ <;> simp [p, h₁, h₂]
      have hOpp : p ≠ -p := by
        rcases hsign with h | h
        · rw [h]
          exact ZMod.neg_one_ne_one.symm
        · rw [h, neg_neg]
          exact ZMod.neg_one_ne_one
      have hD₁ : (0 : ZMod d) * u.2 - (-u.2) * u.1 = p := by dsimp [p]; ring
      have hD₂ : (-u.1) * u.2 - (0 : ZMod d) * u.1 = -p := by dsimp [p]; ring
      change (s + φ ((0 : ZMod d) * u.2 - (-u.2) * u.1) ≠ 0) ∨
        (s + φ ((-u.1) * u.2 - (0 : ZMod d) * u.1) ≠ 0)
      rw [hD₁, hD₂]
      by_cases h : s + φ p = 0
      · right
        intro he
        exact hOpp (hφ (add_left_cancel (h.trans he.symm)))
      · exact Or.inl h
    · exact joined_grid_noncorner_cover hd hOdd u hu hc h0 hNeg

end NonorthogonalSums

/-!
# Lifting an injective move through a quotient

All points in a fiber use the same chosen translation. Disjoint projected
images separate different fibers, and translation is injective inside each
fiber. The eligibility hypothesis for the nonorthogonal sums application
is inherited when the quotient kernel lies in the pairing radical.
-/

namespace NonorthogonalSums

theorem lift_signed_move {G H : Type*} [AddGroup G] [AddGroup H]
    (project : G →+ H) (S : Set G) (step : H → G)
    (hinj : Set.InjOn (fun y => y + project (step y)) (project '' S)) :
    Set.InjOn (fun x => x + step (project x)) S := by
  intro x hx y hy h
  have himage : project x + project (step (project x)) =
      project y + project (step (project y)) := by
    simpa only [map_add] using congrArg project h
  have hxy : project x = project y :=
    hinj ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ himage
  change x + step (project x) = y + step (project y) at h
  rw [hxy] at h
  exact add_right_cancel h

end NonorthogonalSums

namespace NonorthogonalSums

abbrev Pairing (G C : Type*) [AddCommGroup G] [AddCommGroup C] :=
  G →+ G →+ C

variable {G C : Type*} [AddCommGroup G] [AddCommGroup C]

def active (B : Pairing G C) (Q : Set G) : Set G :=
  {x | ∃ q ∈ Q, B x q ≠ 0}

def directionStep (B : Pairing G C) (Q : Set G) (x y : G) : Prop :=
  ∃ q ∈ Q, B x q ≠ 0 ∧ y = x + q

theorem directionStep_active {B : Pairing G C} {Q : Set G}
    (hAlt : ∀ x, B x x = 0) {x y : G} (h : directionStep B Q x y) :
    y ∈ active B Q := by
  obtain ⟨q, hq, hB, rfl⟩ := h
  exact ⟨q, hq, by simpa only [map_add, AddMonoidHom.add_apply, hAlt, add_zero] using hB⟩

theorem directionStep_ne {B : Pairing G C} {Q : Set G} {x y : G}
    (h : directionStep B Q x y) : y ≠ x := by
  obtain ⟨q, _, hB, rfl⟩ := h
  intro he
  have : q = 0 := add_left_cancel (he.trans (add_zero x).symm)
  exact hB (this ▸ map_zero (B x))

theorem directionStep_symm {B : Pairing G C} {Q : Set G}
    (hAlt : ∀ x, B x x = 0) (hNeg : ∀ x ∈ Q, -x ∈ Q) {x y : G}
    (h : directionStep B Q x y) : directionStep B Q y x := by
  obtain ⟨q, hq, hB, rfl⟩ := h
  refine ⟨-q, hNeg q hq, ?_, ?_⟩
  · simpa only [map_neg, map_add, AddMonoidHom.add_apply, hAlt, add_zero, neg_ne_zero] using hB
  · abel

theorem pairing_skew (B : Pairing G C) (hAlt : ∀ x, B x x = 0) (x y : G) :
    B x y = -B y x := by
  have h := hAlt (x + y)
  simp only [map_add, AddMonoidHom.add_apply, hAlt, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- When the directions are pairwise orthogonal, translating by an
eligible direction preserves the entire set of eligible directions. -/
theorem isotropic_cover (B : Pairing G C) (Q : Set G)
    (hOrth : ∀ q ∈ Q, ∀ r ∈ Q, B q r = 0) :
    HasCover (directionStep B Q) (active B Q) := by
  classical
  let E (x : G) : Set G := {q | q ∈ Q ∧ B x q ≠ 0}
  let chosen (S : Set G) : G := if h : S.Nonempty then Classical.choose h else 0
  let dir (x : G) := chosen (E x)
  have chosen_mem (x : G) (hx : x ∈ active B Q) : dir x ∈ E x := by
    obtain ⟨q, hq, hB⟩ := hx
    have hn : (E x).Nonempty := ⟨q, hq, hB⟩
    simp only [dir, chosen, dif_pos hn]
    exact Classical.choose_spec hn
  let f (x : G) := x + dir x
  have stable (x : G) (hx : x ∈ active B Q) : E (f x) = E x := by
    ext q
    change (q ∈ Q ∧ B (x + dir x) q ≠ 0) ↔ q ∈ Q ∧ B x q ≠ 0
    apply and_congr_right
    intro hq
    simp only [map_add, AddMonoidHom.add_apply,
      hOrth _ (chosen_mem x hx).1 q hq, add_zero]
  refine ⟨f, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨dir x, (chosen_mem x hx).1, (stable x hx).symm ▸ chosen_mem x hx |>.2⟩
  · intro x hx y hy he
    have hE : E x = E y := (stable x hx).symm.trans ((congrArg E he).trans (stable y hy))
    have hq : dir x = dir y := congrArg chosen hE
    change x + dir x = y + dir y at he
    rw [hq] at he
    exact add_right_cancel he
  · intro x hx
    exact ⟨dir x, (chosen_mem x hx).1, (chosen_mem x hx).2, rfl⟩

theorem cover_via_addEquiv {V : Type*} [AddCommGroup V]
    (e : V ≃+ G) (B : Pairing G C) (B' : Pairing V C) (Q : Set G)
    (hPair : ∀ x y, B' x y = B (e x) (e y))
    (h : HasCover (directionStep B' (e ⁻¹' Q)) (active B' (e ⁻¹' Q))) :
    HasCover (directionStep B Q) (active B Q) := by
  have hImage : e '' active B' (e ⁻¹' Q) = active B Q := by
    ext p
    constructor
    · rintro ⟨x, ⟨q, hq, hB⟩, rfl⟩
      exact ⟨e q, hq, by simpa only [hPair] using hB⟩
    · obtain ⟨x, rfl⟩ := e.surjective p
      rintro ⟨z, hz, hB⟩
      obtain ⟨q, rfl⟩ := e.surjective z
      exact ⟨x, ⟨q, hz, by simpa only [hPair] using hB⟩, rfl⟩
  rw [← hImage]
  apply h.image e e.injective
  rintro x y ⟨q, hq, hB, rfl⟩
  exact ⟨e q, hq, by simpa only [hPair] using hB, map_add e x q⟩

/-- If the pairing factors through an additive map, choose every lift of
the same projected point to move by the same chosen direction. -/
theorem cover_lift_pairing {H : Type*} [AddCommGroup H]
    (p : G →+ H) (B : Pairing G C) (B' : Pairing H C) (Q : Set G)
    (hPair : ∀ x y, B x y = B' (p x) (p y))
    (h : HasCover (directionStep B' (p '' Q)) (active B' (p '' Q))) :
    HasCover (directionStep B Q) (active B Q) := by
  classical
  obtain ⟨f, hMap, hInj, hStep⟩ := h
  have pActive (x : G) (hx : x ∈ active B Q) : p x ∈ active B' (p '' Q) := by
    obtain ⟨q, hq, hB⟩ := hx
    exact ⟨p q, ⟨q, hq, rfl⟩, by simpa only [hPair] using hB⟩
  have pActive_iff (x : G) : p x ∈ active B' (p '' Q) ↔ x ∈ active B Q := by
    refine ⟨?_, pActive x⟩
    rintro ⟨_, ⟨q, hq, rfl⟩, hB⟩
    exact ⟨q, hq, by simpa only [hPair] using hB⟩
  let dir (y : H) := if h : ∃ q ∈ Q, B' y (p q) ≠ 0 ∧ f y = y + p q then
    Classical.choose h else 0
  have dir_spec (y : H) (hy : y ∈ active B' (p '' Q)) :
      dir y ∈ Q ∧ B' y (p (dir y)) ≠ 0 ∧ f y = y + p (dir y) := by
    obtain ⟨_, ⟨q, hq, rfl⟩, hB, hF⟩ := hStep y hy
    have he : ∃ q ∈ Q, B' y (p q) ≠ 0 ∧ f y = y + p q := ⟨q, hq, hB, hF⟩
    simp only [dir, dif_pos he]
    exact Classical.choose_spec he
  let lifted (x : G) := x + dir (p x)
  refine ⟨lifted, ?_, ?_, ?_⟩
  · intro x hx
    apply (pActive_iff _).mp
    simpa only [lifted, map_add, ← (dir_spec (p x) (pActive x hx)).2.2]
      using hMap (pActive x hx)
  · apply lift_signed_move p _ dir
    rintro a ⟨x, hx, rfl⟩ b ⟨y, hy, rfl⟩ he
    have ha := pActive x hx
    have hb := pActive y hy
    apply hInj ha hb
    rwa [(dir_spec (p x) ha).2.2, (dir_spec (p y) hb).2.2]
  · intro x hx
    obtain ⟨hq, hB, _⟩ := dir_spec (p x) (pActive x hx)
    exact ⟨dir (p x), hq, by simpa only [hPair] using hB, rfl⟩

end NonorthogonalSums

/-!
# Combining two-slice local matchings

Each index occurs in one outgoing and one incoming edge of a permutation.
The neighborhood comparisons on the unions of the corresponding slices
therefore give a global neighborhood comparison by double counting. A fixed
index uses its own one-slice comparison twice.
-/

namespace NonorthogonalSums

/-- A neighborhood bound on the union of each pair of slices indexed by
a permutation implies the global bound. -/
theorem card_le_of_two_slice_bounds {V Y : Type*} [DecidableEq V]
    [Fintype Y] [DecidableEq Y] (slice : V → Y) (f : Equiv.Perm Y)
    (P N : Finset V)
    (localBound : ∀ y,
      (P.filter (fun v => slice v = y ∨ slice v = f y)).card ≤
        (N.filter (fun v => slice v = y ∨ slice v = f y)).card) :
    P.card ≤ N.card := by
  let count (A : Finset V) (i : Y) := (A.filter (fun v => slice v = i)).card
  have separate (A : Finset V) {i j : Y} (hne : i ≠ j) :
      (A.filter (fun v => slice v = i ∨ slice v = j)).card = count A i + count A j := by
    have hD : Disjoint (A.filter (fun v => slice v = i))
        (A.filter (fun v => slice v = j)) := by
      refine Finset.disjoint_left.mpr ?_
      intro v hi hj
      exact hne ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)
    rw [← Finset.card_union_of_disjoint hD]
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_union, and_or_left]
  have steps (i : Y) : count P i + count P (f i) ≤ count N i + count N (f i) := by
    have hi := localBound i
    by_cases h : i = f i
    · rw [← h] at hi ⊢
      simp only [or_self] at hi
      change count P i ≤ count N i at hi
      omega
    · rwa [separate P h, separate N h] at hi
  have partition (A : Finset V) : (∑ i, count A i) = A.card := by
    exact (Finset.card_eq_sum_card_fiberwise (f := slice)
      (t := Finset.univ) fun v _ => Finset.mem_univ (slice v)).symm
  have double (A : Finset V) : (∑ i, (count A i + count A (f i))) = A.card + A.card := by
    rw [Finset.sum_add_distrib, Equiv.sum_comp f (count A), partition]
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset Y)) fun i _ => steps i
  rw [double P, double N] at h
  omega

/-- An injective permitted map on each local block is sufficient. This
form lets a two-plane permutation be restricted to the proposed input set. -/
theorem card_le_of_two_slice_maps {V Y : Type*} [DecidableEq V]
    [Fintype Y] [DecidableEq Y] (slice : V → Y) (f : Equiv.Perm Y)
    (P N : Finset V) (g : Y → V → V)
    (inj : ∀ y, Set.InjOn (g y) {v | slice v = y ∨ slice v = f y})
    (maps : ∀ y v, v ∈ P → slice v = y ∨ slice v = f y →
      g y v ∈ N ∧ (slice (g y v) = y ∨ slice (g y v) = f y)) :
    P.card ≤ N.card := by
  refine card_le_of_two_slice_bounds slice f P N fun y =>
    Finset.card_le_card_of_injOn (g y) ?_ ?_
  · intro v hv
    obtain ⟨hvP, hvSlice⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr (maps y v hvP hvSlice)
  · intro v hv w hw he
    exact inj y (Finset.mem_filter.mp hv).2 (Finset.mem_filter.mp hw).2 he

end NonorthogonalSums

namespace NonorthogonalSums.HasCover

noncomputable def neighbors {V : Type*} [Fintype V] (R : V → V → Prop)
    (P : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter (fun y => ∃ x ∈ P, R x y)

/-- The allowed relation is closed on the active set. Hall's inequalities
on its finite subsets give one cover of the whole active set. -/
theorem of_hall {V : Type*} [Fintype V] {R : V → V → Prop} {A : Set V}
    (hClosed : ∀ x ∈ A, ∀ y, R x y → y ∈ A)
    (hCard : ∀ P : Finset V, (P : Set V) ⊆ A →
      P.card ≤ (neighbors R P).card) :
    HasCover R A := by
  classical
  let subR (x : A) (y : V) := R x.1 y
  have localHall (S : Finset A) :
      S.card ≤ (Finset.univ.filter (fun y => ∃ x ∈ S, subR x y)).card := by
    let e : A ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    have sub (z : V) (hz : z ∈ S.map e) : z ∈ A := by
      obtain ⟨z', _, rfl⟩ := Finset.mem_map.mp hz
      exact z'.2
    have hn : (Finset.univ.filter (fun y => ∃ x ∈ S, subR x y)) =
        neighbors R (S.map e) := by
      ext y
      simp only [neighbors, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, hx, hr⟩
        exact ⟨x.1, Finset.mem_map.mpr ⟨x, hx, rfl⟩, hr⟩
      · rintro ⟨x, hx, hr⟩
        obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hx
        exact ⟨x', hx', hr⟩
    simpa only [← hn, Finset.card_map] using hCard (S.map e) sub
  obtain ⟨f, hInj, hStep⟩ :=
    (Fintype.all_card_le_filter_rel_iff_exists_injective subR).mp localHall
  let g (x : V) := if h : x ∈ A then f ⟨x, h⟩ else x
  refine ⟨g, ?_, ?_, ?_⟩
  · intro x hx
    simpa only [g, dif_pos hx] using hClosed x hx _ (hStep ⟨x, hx⟩)
  · intro x hx y hy he
    simp only [g, dif_pos hx, dif_pos hy] at he
    exact congrArg Subtype.val (hInj he)
  · intro x hx
    simpa only [g, dif_pos hx] using hStep ⟨x, hx⟩

/-- Extend an injective cover of a finite active set to a permutation that
fixes every inactive point. -/
theorem exists_perm {V : Type*} [Finite V] {R : V → V → Prop} {A : Set V}
    (h : HasCover R A) :
    ∃ f : Equiv.Perm V, (∀ x ∈ A, R x (f x)) ∧ (∀ x ∉ A, f x = x) := by
  classical
  obtain ⟨f, hMap, hInj, hR⟩ := h
  let g (x : A) : A := ⟨f x.1, hMap x.2⟩
  have hG : Function.Injective g := by
    intro x y he
    exact Subtype.ext (hInj x.2 y.2 (congrArg Subtype.val he))
  let e : Equiv.Perm A := Equiv.ofBijective g ⟨hG, Finite.injective_iff_surjective.mp hG⟩
  refine ⟨e.extendDomain (Equiv.refl A), ?_, ?_⟩
  · intro x hx
    rw [Equiv.Perm.extendDomain_apply_subtype e _ hx]
    exact hR x hx
  · intro x hx
    exact Equiv.Perm.extendDomain_apply_not_subtype e _ hx

/-- Local covers on the overlapping slice pairs give a cover of the active
set. Inactive points may be fixed by the local covers. -/
theorem of_slice_covers {V Y : Type*} [Fintype V] [Fintype Y]
    {R : V → V → Prop} {A : Set V} (slice : V → Y) (f : Equiv.Perm Y)
    (hClosed : ∀ x ∈ A, ∀ y, R x y → y ∈ A)
    (hLocal : ∀ y : Y, HasCover (fun x z => x ∈ A → R x z)
      {x | slice x = y ∨ slice x = f y}) :
    HasCover R A := by
  classical
  apply of_hall hClosed
  intro P hP
  let N : Finset V := neighbors R P
  choose g hMap hInj hStep using hLocal
  apply card_le_of_two_slice_maps slice f P N g hInj
  intro y x hx hxSlice
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hMap y hxSlice⟩
  exact ⟨x, hx, hStep y x hxSlice (hP hx)⟩

end NonorthogonalSums.HasCover

namespace NonorthogonalSums

section SplitPairing

variable {H C : Type*} [AddCommGroup H] [AddCommGroup C] {d : ℕ}

def splitPairing (φ : ZMod d →+ C) (B : Pairing H C) : Pairing (Grid d × H) C where
  toFun p :=
    { toFun := fun q => φ (p.1.1 * q.1.2 - p.1.2 * q.1.1) + B p.2 q.2
      map_zero' := by simp
      map_add' := by
        intro q r
        simp only [Prod.fst_add, Prod.snd_add, mul_add, add_sub_add_comm, map_add]
        abel }
  map_zero' := by ext q; simp
  map_add' p r := by
    ext q
    change φ ((p + r).1.1 * q.1.2 - (p + r).1.2 * q.1.1) + B (p + r).2 q.2 =
      (φ (p.1.1 * q.1.2 - p.1.2 * q.1.1) + B p.2 q.2) +
        (φ (r.1.1 * q.1.2 - r.1.2 * q.1.1) + B r.2 q.2)
    simp only [Prod.fst_add, Prod.snd_add, add_mul, add_sub_add_comm, map_add,
      AddMonoidHom.add_apply]
    abel

@[simp]
theorem splitPairing_apply (φ : ZMod d →+ C) (B : Pairing H C)
    (x y : Grid d × H) :
    splitPairing φ B x y =
      φ (x.1.1 * y.1.2 - x.1.2 * y.1.1) + B x.2 y.2 := rfl

theorem splitPairing_alt (φ : ZMod d →+ C) (B : Pairing H C)
    (hAlt : ∀ x, B x x = 0) (z : Grid d × H) :
    splitPairing φ B z z = 0 := by
  rw [splitPairing_apply, hAlt, mul_comm z.1.1 z.1.2, sub_self, map_zero, add_zero]

private theorem grid_moves (φ : ZMod d →+ C) (hφ : Function.Injective φ)
    (B : Pairing H C) (hAlt : ∀ x, B x x = 0) (Q : Set (Grid d × H))
    (hNeg : ∀ q ∈ Q, -q ∈ Q) (h₁ : ((1, 0), 0) ∈ Q) (h₂ : ((0, 1), 0) ∈ Q)
    (t : H) {p q : Grid d} (h : gridStep p q) :
    directionStep (splitPairing φ B) Q (p, t) (q, t) := by
  have coeff (a : ZMod d) (h : a ≠ 0) : φ a ≠ 0 :=
    fun he => h (hφ (he.trans φ.map_zero.symm))
  have hMove (z : Grid d) (hz : z.2 ≠ 0) :
      directionStep (splitPairing φ B) Q (z, t) ((z.1 + 1, z.2), t) := by
    refine ⟨((1, 0), 0), h₁, ?_, ?_⟩
    · simpa using coeff (-z.2) (neg_ne_zero.mpr hz)
    · apply Prod.ext
      · exact Prod.ext rfl (add_zero z.2).symm
      · exact (add_zero t).symm
  have vMove (z : Grid d) (hz : z.1 ≠ 0) :
      directionStep (splitPairing φ B) Q (z, t) ((z.1, z.2 + 1), t) := by
    refine ⟨((0, 1), 0), h₂, ?_, ?_⟩
    · simpa using coeff z.1 hz
    · apply Prod.ext
      · exact Prod.ext (add_zero z.1).symm rfl
      · exact (add_zero t).symm
  rcases h with ⟨hz, h₂', h₁' | h₁'⟩ | ⟨hz, h₁', h₂' | h₂'⟩
  · have hq : q = (p.1 + 1, p.2) := Prod.ext h₁' h₂'
    rw [hq]
    exact hMove p hz
  · apply directionStep_symm (splitPairing_alt φ B hAlt) hNeg
    have hp : p = (q.1 + 1, q.2) :=
      Prod.ext (by rw [h₁', sub_add_cancel]) h₂'.symm
    rw [hp]
    exact hMove q (by rwa [h₂'])
  · have hq : q = (p.1, p.2 + 1) := Prod.ext h₁' h₂'
    rw [hq]
    exact vMove p hz
  · apply directionStep_symm (splitPairing_alt φ B hAlt) hNeg
    have hp : p = (q.1, q.2 + 1) :=
      Prod.ext h₁'.symm (by rw [h₂', sub_add_cancel])
    rw [hp]
    exact vMove q (by rwa [h₁'])

/-- A cover in the orthogonal complement lifts across an odd cyclic
plane when the actual directions include both plane axes. -/
theorem split_pairing_cover [Fintype H] [NeZero d] (hd : 2 < d) (hOdd : d % 2 = 1)
    (φ : ZMod d →+ C) (hφ : Function.Injective φ)
    (B : Pairing H C) (hAlt : ∀ x, B x x = 0)
    (Q : Set (Grid d × H)) (hNeg : ∀ q ∈ Q, -q ∈ Q)
    (h₁ : ((1, 0), 0) ∈ Q) (h₂ : ((0, 1), 0) ∈ Q)
    (hH : HasCover (directionStep B (Prod.snd '' Q)) (active B (Prod.snd '' Q))) :
    HasCover (directionStep (splitPairing φ B) Q) (active (splitPairing φ B) Q) := by
  classical
  let A := active (splitPairing φ B) Q
  let R := directionStep (splitPairing φ B) Q
  let R' (x z : Grid d × H) := x ∈ A → R x z
  obtain ⟨f, hStep, hFixed⟩ := hH.exists_perm
  apply HasCover.of_slice_covers (A := A) (R := R) Prod.snd f
  · intro x _ z h
    exact directionStep_active (splitPairing_alt φ B hAlt) h
  · intro y
    change HasCover R' {x : Grid d × H | x.2 = y ∨ x.2 = f y}
    by_cases hy : y ∈ active B (Prod.snd '' Q)
    · have hDiff : f y ≠ y := directionStep_ne (hStep y hy)
      obtain ⟨v, ⟨δ, hδ, rfl⟩, hS, hDest⟩ := hStep y hy
      let s := B y δ.2
      let eligible (p : Grid d) := s + φ (p.1 * δ.1.2 - p.2 * δ.1.1) ≠ 0
      let emb (x : TwoGrids d) : Grid d × H := (x.2, if x.1 then f y else y)
      have hInj : Function.Injective emb := by
        rintro ⟨b, p⟩ ⟨c, q⟩ he
        have hp : p = q := congrArg Prod.fst he
        have hr := congrArg Prod.snd he
        subst q
        cases b <;> cases c
        · rfl
        · exact False.elim (hDiff hr.symm)
        · exact False.elim (hDiff hr)
        · rfl
      have hImage : emb '' Set.univ = {x : Grid d × H | x.2 = y ∨ x.2 = f y} := by
        ext x
        constructor
        · rintro ⟨⟨b, p⟩, _, rfl⟩
          cases b
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (he | he)
          · exact ⟨(false, x.1), Set.mem_univ _, Prod.ext rfl he.symm⟩
          · exact ⟨(true, x.1), Set.mem_univ _, Prod.ext rfl he.symm⟩
      have bridge (p q : Grid d) (he : q = p + δ.1) (hp : eligible p) :
          R (p, y) (q, f y) := by
        refine ⟨δ, hδ, ?_, Prod.ext he hDest⟩
        simpa only [splitPairing_apply, add_comm] using hp
      rw [← hImage]
      apply (joined_grid_affine_cover hd hOdd φ hφ s hS δ.1).image emb hInj
      rintro ⟨b,p⟩ ⟨c,q⟩ h _
      rcases h with ⟨hbc, hs⟩ | ⟨hb, hc, hm, he⟩ | ⟨hb, hc, hm, he⟩
      · change b = c at hbc
        subst c
        exact grid_moves φ hφ B hAlt Q hNeg h₁ h₂ _ hs
      · change b = false at hb
        change c = true at hc
        subst b
        subst c
        exact bridge p q hm he
      · change b = true at hb
        change c = false at hc
        subst b
        subst c
        exact directionStep_symm (splitPairing_alt φ B hAlt) hNeg (bridge q p hm he)
    · rw [hFixed y hy]
      let emb (p : Grid d) : Grid d × H := (p, y)
      let S := emb '' punctured
      let O : Grid d × H := (0, y)
      have covers : HasCover R' S :=
        (grid_punctured_cover hd hOdd).image emb (fun _ _ h => congrArg Prod.fst h)
          (fun _ _ h _ => grid_moves φ hφ B hAlt Q hNeg h₁ h₂ y h)
      have hO : O ∉ A := by
        rintro ⟨q, hq, hB⟩
        apply hy
        exact ⟨q.2, ⟨q,hq,rfl⟩, by simpa [A, O] using hB⟩
      have idle : HasCover R' ({O} : Set (Grid d × H)) := by
        have hIdle : HasCover R' ({O, O} : Set (Grid d × H)) :=
          HasCover.swap (fun h => (hO h).elim) (fun h => (hO h).elim)
        simpa using hIdle
      have hD : Disjoint S ({O} : Set (Grid d × H)) := by
        rw [Set.disjoint_left]
        rintro _ ⟨p, hp, rfl⟩ he
        have hp0 : p = 0 := congrArg Prod.fst (Set.mem_singleton_iff.mp he)
        exact (mem_punctured_iff p).mp hp hp0
      have hUnion : S ∪ {O} = {x : Grid d × H | x.2 = y ∨ x.2 = y} := by
        ext z
        constructor
        · rintro (⟨p, _, rfl⟩ | hz)
          · exact Or.inl rfl
          · have he := Set.mem_singleton_iff.mp hz
            exact Or.inl (congrArg Prod.snd he)
        · rintro (he | he) <;>
            by_cases hz : z.1 = 0
          · exact Or.inr (Set.mem_singleton_iff.mpr (Prod.ext hz he))
          · exact Or.inl ⟨z.1, (mem_punctured_iff _).mpr hz, Prod.ext rfl he.symm⟩
          · exact Or.inr (Set.mem_singleton_iff.mpr (Prod.ext hz he))
          · exact Or.inl ⟨z.1, (mem_punctured_iff _).mpr hz, Prod.ext rfl he.symm⟩
      rw [← hUnion]
      exact covers.union idle hD

end SplitPairing

end NonorthogonalSums

namespace NonorthogonalSums

variable {G C V : Type*} [AddCommGroup G] [AddCommGroup C] [AddCommGroup V]
variable {d : ℕ}

def pullPairing (B : Pairing G C) (f : V →+ G) : Pairing V C where
  toFun x := (B (f x)).comp f
  map_zero' := by ext z; simp
  map_add' x y := by
    ext z
    simp only [AddMonoidHom.comp_apply, map_add, AddMonoidHom.add_apply]

@[simp]
theorem pullPairing_apply (B : Pairing G C) (f : V →+ G) (x y : V) :
    pullPairing B f x y = B (f x) (f y) := rfl

theorem zmod_hom_ext {f g : ZMod d →+ C} (h : f 1 = g 1) : f = g := by
  ext x
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x
  have he : (n : ZMod d) = n • (1 : ZMod d) := by simp [zsmul_eq_mul]
  rw [he, map_zsmul, map_zsmul, h]

def axisHom (u : G) (hu : d • u = 0) : ZMod d →+ G :=
  ZMod.lift d ⟨zmultiplesHom G u, by simpa using hu⟩

@[simp]
theorem axisHom_one (u : G) (hu : d • u = 0) : axisHom u hu 1 = u := by
  have he : (1 : ZMod d) = ((1 : ℤ) : ZMod d) := Int.cast_one.symm
  rw [he, axisHom, ZMod.lift_coe]
  exact one_zsmul u

private theorem cyclic_pairing (B : Pairing G C) (U V : ZMod d →+ G)
    (φ : ZMod d →+ C) (h : B (U 1) (V 1) = φ 1) (a b : ZMod d) :
    B (U a) (V b) = φ (a * b) := by
  have hu : (B.flip (V 1)).comp U = φ := zmod_hom_ext h
  have ha : B (U a) (V 1) = φ a := DFunLike.congr_fun hu a
  have hv : (B (U a)).comp V = φ.comp (AddMonoidHom.mulLeft a) := by
    apply zmod_hom_ext
    simpa [AddMonoidHom.mulLeft] using ha
  exact DFunLike.congr_fun hv b

private theorem pull_coord (φ : ZMod d →+ C) (hφ : Function.Injective φ)
    (f : G →+ C) (h : ∀ x, f x ∈ φ.range) :
    ∃ g : G →+ ZMod d, ∀ x, φ (g x) = f x := by
  let e : ZMod d ≃+ φ.range := AddEquiv.ofBijective φ.rangeRestrict
    ⟨fun _ _ he => hφ (congrArg Subtype.val he), φ.rangeRestrict_surjective⟩
  let g := e.symm.toAddMonoidHom.comp (f.codRestrict φ.range h)
  refine ⟨g, fun x => ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply ⟨f x, h x⟩)

/-- A pair whose mutual pairing generates the pairing coordinates splits
off a copy of the odd cyclic plane. -/
theorem plane_split (B : Pairing G C) (hAlt : ∀ x, B x x = 0)
    (φ : ZMod d →+ C) (hφ : Function.Injective φ) (u v : G)
    (hU : d • u = 0) (hV : d • v = 0) (hUV : B u v = φ 1)
    (hRU : ∀ x, B x u ∈ φ.range) (hRV : ∀ x, B x v ∈ φ.range) :
    ∃ H : AddSubgroup G, ∃ e : (Grid d × H) ≃+ G,
      e ((1, 0), 0) = u ∧ e ((0, 1), 0) = v ∧
      ∀ x y, splitPairing φ (pullPairing B H.subtype) x y = B (e x) (e y) := by
  let U := axisHom u hU
  let V := axisHom v hV
  have u1 : U 1 = u := axisHom_one u hU
  have v1 : V 1 = v := axisHom_one v hV
  obtain ⟨a, ha⟩ := pull_coord φ hφ (B.flip v) hRV
  obtain ⟨b₀, hb₀⟩ := pull_coord φ hφ (B.flip u) hRU
  let b : G →+ ZMod d := -b₀
  have hb (x : G) : φ (b x) = -(B x u) := by
    simp only [b, AddMonoidHom.neg_apply, map_neg, hb₀, AddMonoidHom.flip_apply]
  let coord := a.prod b
  let plane : Grid d →+ G :=
    { toFun := fun p => U p.1 + V p.2
      map_zero' := by simp
      map_add' := by intro x y; simp only [Prod.fst_add, Prod.snd_add, map_add]; abel }
  have hvu : B v u = -(φ 1) := by rw [pairing_skew B hAlt v u, hUV]
  have aU : a.comp U = AddMonoidHom.id (ZMod d) := by
    apply zmod_hom_ext
    apply hφ
    simpa only [AddMonoidHom.comp_apply, ha, u1, AddMonoidHom.flip_apply, AddMonoidHom.id_apply] using hUV
  have aV : a.comp V = 0 := by
    apply zmod_hom_ext
    apply hφ
    simp only [AddMonoidHom.comp_apply, ha, v1, AddMonoidHom.flip_apply, hAlt, AddMonoidHom.zero_apply, map_zero]
  have bU : b.comp U = 0 := by
    apply zmod_hom_ext
    apply hφ
    simp only [AddMonoidHom.comp_apply, hb, u1, hAlt, neg_zero,
      AddMonoidHom.zero_apply, map_zero]
  have bV : b.comp V = AddMonoidHom.id (ZMod d) := by
    apply zmod_hom_ext
    apply hφ
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, v1, hb, hvu, neg_neg]
  have retraction (p : Grid d) : coord (plane p) = p := by
    have h₁ := DFunLike.congr_fun aU p.1
    have h₂ := DFunLike.congr_fun aV p.2
    have h₃ := DFunLike.congr_fun bU p.1
    have h₄ := DFunLike.congr_fun bV p.2
    change a (U p.1) = p.1 at h₁
    change a (V p.2) = 0 at h₂
    change b (U p.1) = 0 at h₃
    change b (V p.2) = p.2 at h₄
    change (a (U p.1 + V p.2), b (U p.1 + V p.2)) = p
    simp only [map_add, h₁, h₂, h₃, h₄, add_zero, zero_add]
  let H := coord.ker
  let f : (Grid d × H) →+ G :=
    { toFun := fun p => plane p.1 + p.2.1
      map_zero' := by simp
      map_add' x y := by
        simp only [Prod.fst_add, Prod.snd_add, map_add, AddSubgroup.coe_add]
        abel }
  have coord_f (x : Grid d × H) : coord (f x) = x.1 := by
    change coord (plane x.1 + x.2.1) = x.1
    rw [map_add, retraction, AddMonoidHom.mem_ker.mp x.2.2, add_zero]
  have fInj : Function.Injective f := by
    rintro ⟨x,p⟩ ⟨y,q⟩ he
    have hxy : x = y := by simpa only [coord_f] using congrArg coord he
    subst y
    change plane x + p.1 = plane x + q.1 at he
    exact Prod.ext rfl (Subtype.ext (add_left_cancel he))
  have fSurj : Function.Surjective f := by
    intro x
    let r := x - plane (coord x)
    have hr : r ∈ H := by
      apply AddMonoidHom.mem_ker.mpr
      change coord (x - plane (coord x)) = 0
      rw [map_sub, retraction, sub_self]
    exact ⟨(coord x, ⟨r, hr⟩), by
      change plane (coord x) + (x - plane (coord x)) = x
      abel⟩
  let e := AddEquiv.ofBijective f ⟨fInj, fSurj⟩
  refine ⟨H, e, ?_, ?_, ?_⟩
  · change U 1 + V 0 + 0 = u
    rw [u1, map_zero, add_zero, add_zero]
  · change U 0 + V 1 + 0 = v
    rw [map_zero, v1, zero_add, add_zero]
  · have hPlane (p q : Grid d) : B (plane p) (plane q) =
        φ (p.1 * q.2 - p.2 * q.1) := by
      have hUU : B (U p.1) (U q.1) = 0 := by
        simpa only [AddMonoidHom.zero_apply] using
          cyclic_pairing B U U 0 (by rw [u1, hAlt, AddMonoidHom.zero_apply]) p.1 q.1
      have hVV : B (V p.2) (V q.2) = 0 := by
        simpa only [AddMonoidHom.zero_apply] using
          cyclic_pairing B V V 0 (by rw [v1, hAlt, AddMonoidHom.zero_apply]) p.2 q.2
      have h₁ : B (U p.1) (V q.2) = φ (p.1 * q.2) :=
        cyclic_pairing B U V φ (by rw [u1, v1, hUV]) p.1 q.2
      have h₂ : B (V p.2) (U q.1) = -φ (p.2 * q.1) := by
        rw [pairing_skew B hAlt (V p.2) (U q.1), mul_comm p.2 q.1]
        rw [cyclic_pairing B U V φ (by rw [u1, v1, hUV]) q.1 p.2]
      change B (U p.1 + V p.2) (U q.1 + V q.2) = _
      simp only [map_add, AddMonoidHom.add_apply, hUU, hVV, h₁, h₂, map_neg,
        zero_add, sub_eq_add_neg, add_comm]
    have hOrth (x : H) (p : Grid d) : B x.1 (plane p) = 0 := by
      have h0 : coord x.1 = 0 := AddMonoidHom.mem_ker.mp x.2
      have ha0 : a x.1 = 0 := congrArg Prod.fst h0
      have hb0 : b x.1 = 0 := congrArg Prod.snd h0
      have hv0 : B x.1 v = 0 := by
        have he := ha x.1
        rwa [ha0, map_zero, AddMonoidHom.flip_apply, eq_comm] at he
      have hu0 : B x.1 u = 0 := by
        have he := hb x.1
        rwa [hb0, map_zero, eq_comm, neg_eq_zero] at he
      have h1 : (B x.1).comp U = 0 := zmod_hom_ext (by
        rw [AddMonoidHom.comp_apply, u1, hu0, AddMonoidHom.zero_apply])
      have h2 : (B x.1).comp V = 0 := zmod_hom_ext (by
        rw [AddMonoidHom.comp_apply, v1, hv0, AddMonoidHom.zero_apply])
      change B x.1 (U p.1 + V p.2) = 0
      rw [map_add, show B x.1 (U p.1) = 0 from DFunLike.congr_fun h1 p.1,
        show B x.1 (V p.2) = 0 from DFunLike.congr_fun h2 p.2, zero_add]
    have hOrth' (x : H) (p : Grid d) : B (plane p) x.1 = 0 := by
      rw [pairing_skew B hAlt (plane p) x.1, hOrth, neg_zero]
    intro x y
    change φ (x.1.1 * y.1.2 - x.1.2 * y.1.1) + B x.2.1 y.2.1 =
      B (plane x.1 + x.2.1) (plane y.1 + y.2.1)
    simp only [map_add, AddMonoidHom.add_apply, hPlane, hOrth, hOrth', add_zero, zero_add]

end NonorthogonalSums

namespace NonorthogonalSums

variable {C : Type*} [AddCommGroup C]

/-- The cyclic subgroup generated by a point consists exactly of the
points killed by its order, when the ambient group is finite cyclic. -/
theorem cyclic_axis_range [Finite C] [IsAddCyclic C] (c : C)
    (hd : 0 < addOrderOf c) :
    ∃ φ : ZMod (addOrderOf c) →+ C,
      Function.Injective φ ∧ φ 1 = c ∧
      ∀ t : C, t ∈ φ.range ↔ addOrderOf c • t = 0 := by
  classical
  let d := addOrderOf c
  let : NeZero d := ⟨hd.ne'⟩
  have hdc : d • c = 0 := addOrderOf_nsmul_eq_zero c
  let φ := axisHom c hdc
  have hφ : Function.Injective φ := by
    unfold φ axisHom
    rw [ZMod.lift_injective]
    intro n hn
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd n d).mpr
      (addOrderOf_dvd_iff_zsmul_eq_zero.mpr (show n • c = 0 from hn))
  let D : AddSubgroup C := (nsmulAddMonoidHom d).ker
  have hD (t : C) : t ∈ D ↔ d • t = 0 := Iff.rfl
  have hMaps (a : ZMod d) : φ a ∈ D := by
    apply (hD _).mpr
    rw [← map_nsmul, ZModModule.char_nsmul_eq_zero d a, map_zero]
  let ψ := φ.codRestrict D hMaps
  have hψ : Function.Injective ψ := fun _ _ he => hφ (congrArg Subtype.val he)
  have : IsAddCyclic D := isAddCyclic_of_injective D.subtype Subtype.val_injective
  have hCard : Nat.card D ≤ d := by
    obtain ⟨g, hg⟩ := IsAddCyclic.exists_ofOrder_eq_natCard (α := D)
    rw [← hg]
    apply Nat.le_of_dvd hd
    apply addOrderOf_dvd_of_nsmul_eq_zero
    exact Subtype.ext ((hD g.1).mp g.2)
  let : Fintype D := Fintype.ofFinite D
  have surj : Function.Surjective ψ := by
    by_contra h
    have hLt := Fintype.card_lt_of_injective_not_surjective ψ hψ h
    rw [ZMod.card d, ← Nat.card_eq_fintype_card] at hLt
    exact (not_lt_of_ge hCard) hLt
  refine ⟨φ, hφ, axisHom_one c hdc, fun t => ?_⟩
  constructor
  · rintro ⟨a, rfl⟩
    exact (hD _).mp (hMaps a)
  · intro ht
    obtain ⟨a, he⟩ := surj ⟨t, (hD t).mpr ht⟩
    exact ⟨a, congrArg Subtype.val he⟩

theorem primary_addOrder_dvd {p k : ℕ} (hp : p.Prime)
    (a b : C) (ha₀ : p ^ k • a = 0) (hb₀ : p ^ k • b = 0)
    (h : addOrderOf a ≤ addOrderOf b) : addOrderOf a ∣ addOrderOf b := by
  have ha := addOrderOf_dvd_of_nsmul_eq_zero ha₀
  have hb := addOrderOf_dvd_of_nsmul_eq_zero hb₀
  obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow hp).mp ha
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp hb
  rw [hi, hj] at h ⊢
  exact Nat.pow_dvd_pow p ((Nat.pow_le_pow_iff_right hp.one_lt).mp h)

theorem primary_order_odd {p k : ℕ} (hp : p.Prime) (ho : p % 2 = 1)
    (c : C) (hAnn : p ^ k • c = 0) : addOrderOf c % 2 = 1 := by
  have hc := addOrderOf_dvd_of_nsmul_eq_zero hAnn
  obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow hp).mp hc
  rw [hi, Nat.pow_mod, ho, one_pow]
  decide

end NonorthogonalSums

namespace NonorthogonalSums

variable {G C : Type*} [AddCommGroup G] [AddCommGroup C]

private theorem zero_on_radical (B : Pairing G C) (hAlt : ∀ x, B x x = 0)
    (x : G) {z : G} (hz : z ∈ B.ker) : B x z = 0 := by
  rw [pairing_skew B hAlt x z, AddMonoidHom.mem_ker.mp hz,
    AddMonoidHom.zero_apply, neg_zero]

private def descRight (B : Pairing G C) (hAlt : ∀ x, B x x = 0)
    (x : G) : (G ⧸ B.ker) →+ C :=
  QuotientAddGroup.lift B.ker (B x) (fun _ hz =>
    AddMonoidHom.mem_ker.mpr (zero_on_radical B hAlt x hz))

private theorem descRight_eval (B : Pairing G C) (hAlt : ∀ x, B x x = 0)
    (x y : G) : descRight B hAlt x (QuotientAddGroup.mk' B.ker y) = B x y := rfl

private def descPart (B : Pairing G C) (hAlt : ∀ x, B x x = 0) :
    G →+ (G ⧸ B.ker) →+ C where
  toFun := descRight B hAlt
  map_zero' := by
    apply AddMonoidHom.ext; intro y
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective B.ker y
    exact DFunLike.congr_fun B.map_zero y
  map_add' x y := by
    apply AddMonoidHom.ext; intro z
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective B.ker z
    exact DFunLike.congr_fun (B.map_add x y) z

/-- An alternating pairing factors through the quotient by its radical. -/
def radicalPairing (B : Pairing G C) (hAlt : ∀ x, B x x = 0) :
    Pairing (G ⧸ B.ker) C :=
  QuotientAddGroup.lift B.ker (descPart B hAlt) (fun z hz => by
    apply AddMonoidHom.mem_ker.mpr
    apply AddMonoidHom.ext; intro x
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective B.ker x
    exact DFunLike.congr_fun (AddMonoidHom.mem_ker.mp hz) x)

@[simp]
theorem radicalPairing_eval (B : Pairing G C) (hAlt : ∀ x, B x x = 0)
    (x y : G) :
    radicalPairing B hAlt (QuotientAddGroup.mk' B.ker x)
      (QuotientAddGroup.mk' B.ker y) = B x y := rfl

theorem radicalPairing_alt (B : Pairing G C) (hAlt : ∀ x, B x x = 0)
    (z : G ⧸ B.ker) : radicalPairing B hAlt z z = 0 := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective B.ker z
  exact hAlt x

end NonorthogonalSums

namespace NonorthogonalSums

variable {G C : Type*} [AddCommGroup G] [AddCommGroup C]

def axisDomain (B : Pairing G C) (D : AddSubgroup C) (u v : G) : AddSubgroup G :=
  D.comap (B.flip u) ⊓ D.comap (B.flip v)

theorem axisDomain_mem (B : Pairing G C) (D : AddSubgroup C) (u v x : G) :
    x ∈ axisDomain B D u v ↔ B x u ∈ D ∧ B x v ∈ D := Iff.rfl

/-- Outside the subgroup on which both pairing coordinates land in the
selected cyclic subgroup, the first detecting axis works everywhere on
its region. Inside it, a cover of the restricted pairing suffices. -/
theorem axisDomain_extend (B : Pairing G C) (D : AddSubgroup C)
    (u v : G) (Q : Set G) (hu : u ∈ Q) (hv : v ∈ Q)
    (hQ : Q ⊆ axisDomain B D u v)
    (hInner : HasCover
      (directionStep (pullPairing B (axisDomain B D u v).subtype)
        (Subtype.val ⁻¹' Q))
      (active (pullPairing B (axisDomain B D u v).subtype) (Subtype.val ⁻¹' Q))) :
    HasCover (directionStep B Q) (active B Q) := by
  let H := axisDomain B D u v
  let A := active B Q ∩ (H : Set G)
  let L : Set G := {x | B x u ∉ D}
  let R : Set G := {x | B x u ∈ D ∧ B x v ∉ D}
  have addD (a b : C) (hb : b ∈ D) : a + b ∈ D ↔ a ∈ D :=
    ⟨fun h => by simpa only [add_sub_cancel_right] using D.sub_mem h hb,
      fun h => D.add_mem h hb⟩
  have keep (x q w : G) (hq : B q w ∈ D) : B (x + q) w ∈ D ↔ B x w ∈ D := by
    rw [map_add, AddMonoidHom.add_apply, addD _ _ hq]
  have hQu : B u u ∈ D := (hQ hu).1
  have hQv : B v u ∈ D := (hQ hv).1
  have hV : B v v ∈ D := (hQ hv).2
  have detL (x : G) (hx : x ∈ L) : B x u ≠ 0 :=
    fun he => hx (he.symm ▸ D.zero_mem)
  have detR (x : G) (hx : x ∈ R) : B x v ≠ 0 :=
    fun he => hx.2 (he.symm ▸ D.zero_mem)
  have cL : HasCover (directionStep B Q) L := by
    refine ⟨fun x => x + u, ?_, fun _ _ _ _ he => add_right_cancel he, ?_⟩
    · intro x hx
      exact fun he => hx ((keep x u u hQu).mp he)
    · intro x hx
      exact ⟨u, hu, detL x hx, rfl⟩
  have cR : HasCover (directionStep B Q) R := by
    refine ⟨fun x => x + v, ?_, fun _ _ _ _ he => add_right_cancel he, ?_⟩
    · intro x hx
      exact ⟨(keep x v u hQv).mpr hx.1, fun he => hx.2 ((keep x v v hV).mp he)⟩
    · intro x hx
      exact ⟨v, hv, detR x hx, rfl⟩
  let innerB := pullPairing B H.subtype
  let innerQ : Set H := Subtype.val ⁻¹' Q
  have innerImage : Subtype.val '' active innerB innerQ = A := by
    ext x
    constructor
    · rintro ⟨w, ⟨q, hq, hd⟩, rfl⟩
      exact ⟨⟨q.1, hq, hd⟩, w.2⟩
    · rintro ⟨⟨q, hq, hd⟩, hx⟩
      exact ⟨⟨x, hx⟩, ⟨⟨q, hQ hq⟩, hq, hd⟩, rfl⟩
  have cA : HasCover (directionStep B Q) A := by
    rw [← innerImage]
    apply hInner.image Subtype.val Subtype.val_injective
    rintro x y ⟨q, hq, hd, rfl⟩
    exact ⟨q.1, hq, hd, rfl⟩
  have hLR : Disjoint L R := by
    rw [Set.disjoint_left]
    intro x hL hR
    exact hL hR.1
  have hDis : Disjoint A (L ∪ R) := by
    rw [Set.disjoint_left]
    rintro x hx (h | h)
    · exact h hx.2.1
    · exact h.2 hx.2.2
  have all : A ∪ (L ∪ R) = active B Q := by
    ext x
    constructor
    · rintro (h | h | h)
      · exact h.1
      · exact ⟨u, hu, detL x h⟩
      · exact ⟨v, hv, detR x h⟩
    · intro hx
      by_cases hu' : B x u ∈ D
      · by_cases hv' : B x v ∈ D
        · exact Or.inl ⟨hx, hu', hv'⟩
        · exact Or.inr (Or.inr ⟨hu', hv'⟩)
      · exact Or.inr (Or.inl hu')
  rw [← all]
  exact cA.union (cL.union cR hLR) hDis

end NonorthogonalSums

namespace NonorthogonalSums

universe u v

/-- A finite group has a permitted cover when its alternating pairing
takes values in a finite cyclic group and all mutual direction pairings
are killed by one odd prime power. -/
theorem primary_direction_cover {C : Type v} [AddCommGroup C] [Finite C] [IsAddCyclic C]
    {p k : ℕ} (hp : p.Prime) (ho : p % 2 = 1)
    {G : Type u} [AddCommGroup G] [Finite G]
    (B : Pairing G C) (hAlt : ∀ x, B x x = 0) (Q : Set G)
    (hNeg : ∀ q ∈ Q, -q ∈ Q) (hAnn : ∀ q ∈ Q, ∀ r ∈ Q, p ^ k • B q r = 0) :
    HasCover (directionStep B Q) (active B Q) := by
  classical
  have claim : ∀ n : ℕ, ∀ (V : Type u) [AddCommGroup V] [Finite V], Nat.card V = n →
      ∀ (A : Pairing V C) (alt : ∀ x, A x x = 0) (S : Set V),
        (∀ q ∈ S, -q ∈ S) → (∀ q ∈ S, ∀ r ∈ S, p ^ k • A q r = 0) →
          HasCover (directionStep A S) (active A S) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro V _ _ hCard A alt S hSign hKill
      let : Fintype V := Fintype.ofFinite V
      by_cases hOrth : ∀ q ∈ S, ∀ r ∈ S, A q r = 0
      · exact isotropic_cover A S hOrth
      by_cases hRadical : ∃ x ∈ A.ker, x ≠ 0
      · let T := V ⧸ A.ker
        let proj := QuotientAddGroup.mk' A.ker
        let Tpair := radicalPairing A alt
        let : Fintype T := Fintype.ofFinite T
        obtain ⟨x, hx, hn⟩ := hRadical
        have hIn : x ∈ proj.ker := by
          rw [show proj.ker = A.ker from QuotientAddGroup.ker_mk' A.ker]
          exact hx
        have hNI : ¬ Function.Injective proj := by
          intro hi
          apply hn
          apply hi
          rw [map_zero]
          exact AddMonoidHom.mem_ker.mp hIn
        have hSize : Nat.card T < n := by
          have hLt := Fintype.card_lt_of_surjective_not_injective proj
            (QuotientAddGroup.mk'_surjective A.ker) hNI
          simpa only [← Nat.card_eq_fintype_card, hCard] using hLt
        have hIm : ∀ q ∈ proj '' S, -q ∈ proj '' S := by
          rintro _ ⟨q, hq, rfl⟩
          exact ⟨-q, hSign q hq, map_neg proj q⟩
        apply cover_lift_pairing proj A Tpair S (fun _ _ => rfl)
        apply ih (Nat.card T) hSize T rfl Tpair (radicalPairing_alt A alt) _ hIm
        rintro _ ⟨q, hq, rfl⟩ _ ⟨r, hr, rfl⟩
        exact hKill q hq r hr
      have rad_zero (x : V) (hx : x ∈ A.ker) : x = 0 := by
        by_contra h
        exact hRadical ⟨x, hx, h⟩
      push Not at hOrth
      obtain ⟨a, ha, b, hb, hab⟩ := hOrth
      let Pairs := S.toFinset ×ˢ S.toFinset
      have hPairs : Pairs.Nonempty := ⟨(a,b), Finset.mem_product.mpr
        ⟨Set.mem_toFinset.mpr ha, Set.mem_toFinset.mpr hb⟩⟩
      obtain ⟨⟨s,t⟩, hst, hMax⟩ := Finset.exists_max_image Pairs
        (fun z => addOrderOf (A z.1 z.2)) hPairs
      have hs : s ∈ S := Set.mem_toFinset.mp (Finset.mem_product.mp hst).1
      have ht : t ∈ S := Set.mem_toFinset.mp (Finset.mem_product.mp hst).2
      let c := A s t
      let d := addOrderOf c
      have d0 : 0 < d := addOrderOf_pos c
      have one_lt_ab : 1 < addOrderOf (A a b) := by
        have hp0 := addOrderOf_pos (A a b)
        by_contra h
        have hEq : addOrderOf (A a b) = 1 := by omega
        exact hab (AddMonoid.addOrderOf_eq_one_iff.mp hEq)
      have hMax' (q r : V) (hq : q ∈ S) (hr : r ∈ S) :
          addOrderOf (A q r) ≤ d :=
        hMax (q,r) (Finset.mem_product.mpr ⟨Set.mem_toFinset.mpr hq, Set.mem_toFinset.mpr hr⟩)
      have hcAnn : p ^ k • c = 0 := hKill s hs t ht
      have hd_odd : d % 2 = 1 := primary_order_odd hp ho c hcAnn
      have hd : 2 < d := by
        have hLe := hMax' a b ha hb
        omega
      let : NeZero d := ⟨d0.ne'⟩
      obtain ⟨φ, hφ, hφ1, hRange⟩ := cyclic_axis_range c d0
      let D := φ.range
      let W := axisDomain A D s t
      have everyPair (q r : V) (hq : q ∈ S) (hr : r ∈ S) : A q r ∈ D := by
        apply (hRange _).mpr
        exact addOrderOf_dvd_iff_nsmul_eq_zero.mp
          (primary_addOrder_dvd hp _ c (hKill q hq r hr) hcAnn (hMax' q r hq hr))
      have hSub : S ⊆ W := fun q hq => ⟨everyPair q s hq hs, everyPair q t hq ht⟩
      by_cases hOutside : ∃ x : V, x ∉ W
      · let : Fintype W := Fintype.ofFinite W
        obtain ⟨x, hx⟩ := hOutside
        have hSize : Nat.card W < n := by
          have hNo : x ∉ Set.range (fun z : W => z.1) := by
            rintro ⟨z, rfl⟩
            exact hx z.2
          have hLt := Fintype.card_lt_of_injective_of_notMem
            (fun z : W => z.1) Subtype.val_injective hNo
          simpa only [← Nat.card_eq_fintype_card, hCard] using hLt
        let innerA := pullPairing A W.subtype
        let innerS : Set W := Subtype.val ⁻¹' S
        have hInnerSign : ∀ x ∈ innerS, -x ∈ innerS :=
          fun x hx => hSign x.1 hx
        apply axisDomain_extend A D s t S hs ht hSub
        exact ih (Nat.card W) hSize W rfl innerA (fun x => alt x.1) innerS hInnerSign
          (fun q hq r hr => hKill q.1 hq r.1 hr)
      have hW (x : V) : x ∈ W := by
        by_contra h
        exact hOutside ⟨x, h⟩
      have kills (z : V) (hz : ∀ x, A x z ∈ D) : d • z = 0 := by
        apply rad_zero
        apply AddMonoidHom.mem_ker.mpr
        ext x
        change (A.flip x) (d • z) = 0
        rw [map_nsmul, AddMonoidHom.flip_apply, pairing_skew A alt z x, smul_neg,
          (hRange _).mp (hz x), neg_zero]
      have hSrange (x : V) : A x s ∈ D := (hW x).1
      have hTrange (x : V) : A x t ∈ D := (hW x).2
      obtain ⟨H, e, e₁, e₂, hCoords⟩ := plane_split A alt φ hφ s t
        (kills s hSrange) (kills t hTrange) hφ1.symm hSrange hTrange
      let : Fintype H := Fintype.ofFinite H
      let L : Set (Grid d × H) := e ⁻¹' S
      have Lneg (x : Grid d × H) (hx : x ∈ L) : -x ∈ L := by
        change e (-x) ∈ S
        rw [map_neg]
        exact hSign (e x) hx
      have Hneg : ∀ x ∈ Prod.snd '' L, -x ∈ Prod.snd '' L := by
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨-x, Lneg x hx, rfl⟩
      have hSmall : Nat.card H < n := by
        have : Nontrivial (ZMod d) := ZMod.nontrivial_iff.mpr (by omega)
        let inc (x : H) : Grid d × H := (0,x)
        have hx : (((1,0),0) : Grid d × H) ∉ Set.range inc := by
          rintro ⟨y, he⟩
          have h01 : (0 : ZMod d) = 1 :=
            congrArg (fun z : Grid d × H => z.1.1) he
          exact zero_ne_one h01
        have hLt := Fintype.card_lt_of_injective_of_notMem inc
          (fun _ _ he => congrArg Prod.snd he) hx
        have hAll : Nat.card (Grid d × H) = n := (Nat.card_congr e.toEquiv).trans hCard
        simpa only [← Nat.card_eq_fintype_card, hAll] using hLt
      let HA := pullPairing A H.subtype
      have haAlt (x : H) : HA x x = 0 := alt x.1
      have planeAnn (x : ZMod d) : p ^ k • φ x = 0 := by
        have hφd : d • φ x = 0 := (hRange _).mp ⟨x,rfl⟩
        exact addOrderOf_dvd_iff_nsmul_eq_zero.mp
          ((addOrderOf_dvd_of_nsmul_eq_zero hφd).trans (addOrderOf_dvd_of_nsmul_eq_zero hcAnn))
      have HAnn : ∀ x ∈ Prod.snd '' L, ∀ y ∈ Prod.snd '' L, p ^ k • HA x y = 0 := by
        rintro _ ⟨q, hq, rfl⟩ _ ⟨r, hr, rfl⟩
        have he := hKill (e q) hq (e r) hr
        rw [← hCoords q r, splitPairing_apply, smul_add, planeAnn, zero_add] at he
        exact he
      have hH := ih (Nat.card H) hSmall H rfl HA haAlt (Prod.snd '' L) Hneg HAnn
      have h₁ : ((1,0),0) ∈ L := by
        change e ((1,0),0) ∈ S
        rwa [e₁]
      have h₂ : ((0,1),0) ∈ L := by
        change e ((0,1),0) ∈ S
        rwa [e₂]
      apply cover_via_addEquiv e A (splitPairing φ HA) S hCoords
      exact split_pairing_cover hd hd_odd φ hφ HA haAlt L Lneg h₁ h₂ hH
  exact claim (Nat.card G) G rfl B hAlt Q hNeg hAnn

theorem primary_cover {C : Type v} [AddCommGroup C] [Finite C] [IsAddCyclic C]
    {p k : ℕ} (hp : p.Prime) (ho : p % 2 = 1) (hAnn : ∀ c : C, p ^ k • c = 0)
    {G : Type u} [AddCommGroup G] [Finite G]
    (B : Pairing G C) (hAlt : ∀ x, B x x = 0) (Q : Set G)
    (hNeg : ∀ q ∈ Q, -q ∈ Q) : HasCover (directionStep B Q) (active B Q) :=
  primary_direction_cover hp ho B hAlt Q hNeg (fun _ _ _ _ => hAnn _)

end NonorthogonalSums

namespace NonorthogonalSums

variable {G K C D : Type*} [AddCommGroup G] [AddCommGroup K]
  [AddCommGroup C] [AddCommGroup D]

/-- The product pairing that results from separating two coprime factors. -/
def productPairing (B₁ : Pairing G C) (B₂ : Pairing K D) :
    Pairing (G × K) (C × D) where
  toFun x := ((B₁ x.1).comp (AddMonoidHom.fst G K)).prod
    ((B₂ x.2).comp (AddMonoidHom.snd G K))
  map_zero' := by
    apply AddMonoidHom.ext
    intro y
    change (B₁ 0 y.1, B₂ 0 y.2) = (0,0)
    simp
  map_add' x y := by
    apply AddMonoidHom.ext
    intro z
    change (B₁ (x.1 + y.1) z.1, B₂ (x.2 + y.2) z.2) =
      (B₁ x.1 z.1 + B₁ y.1 z.1, B₂ x.2 z.2 + B₂ y.2 z.2)
    simp only [map_add, AddMonoidHom.add_apply]

@[simp]
theorem productPairing_apply (B₁ : Pairing G C) (B₂ : Pairing K D)
    (x y : G × K) : productPairing B₁ B₂ x y = (B₁ x.1 y.1, B₂ x.2 y.2) := rfl

def directionsOrthogonalToSecond (B₂ : Pairing K D) (Q : Set (G × K)) :
    Set (G × K) := {q | q ∈ Q ∧ ∀ r ∈ Q, B₂ q.2 r.2 = 0}

/-- Component covers combine if all first-coordinate detection can use
directions whose second projection preserves second-coordinate inactivity. -/
theorem cover_coprime_product
    (B₁ : Pairing G C) (B₂ : Pairing K D) (Q : Set (G × K))
    (hDetect : active B₁ (Prod.fst '' Q) ⊆
      active B₁ (Prod.fst '' directionsOrthogonalToSecond B₂ Q))
    (hFirst : HasCover
      (directionStep B₁ (Prod.fst '' directionsOrthogonalToSecond B₂ Q))
      (active B₁ (Prod.fst '' directionsOrthogonalToSecond B₂ Q)))
    (hSecond : HasCover (directionStep B₂ (Prod.snd '' Q)) (active B₂ (Prod.snd '' Q))) :
    HasCover (directionStep (productPairing B₁ B₂) Q) (active (productPairing B₁ B₂) Q) := by
  let Q₀ := directionsOrthogonalToSecond B₂ Q
  let B₁' := pullPairing B₁ (AddMonoidHom.fst G K)
  let B₂' := pullPairing B₂ (AddMonoidHom.snd G K)
  let A₁ := active B₁' Q₀
  let A₂ := active B₂' Q
  let L := A₁ \ A₂
  have cover₁ : HasCover (directionStep B₁' Q₀) A₁ :=
    cover_lift_pairing (AddMonoidHom.fst G K) B₁' B₁ Q₀ (fun _ _ => rfl) hFirst
  have cover₂ : HasCover (directionStep B₂' Q) A₂ :=
    cover_lift_pairing (AddMonoidHom.snd G K) B₂' B₂ Q (fun _ _ => rfl) hSecond
  have inc₁ (x y : G × K) (h : directionStep B₁' Q₀ x y) :
      directionStep (productPairing B₁ B₂) Q x y := by
    obtain ⟨q, hq, hB, he⟩ := h
    exact ⟨q, hq.1, fun hz => hB (congrArg Prod.fst hz), he⟩
  have coverL : HasCover (directionStep (productPairing B₁ B₂) Q) L := by
    obtain ⟨f, hMap, hInj, hStep⟩ := cover₁
    refine ⟨f, ?_, fun _ hx _ hy he => hInj hx.1 hy.1 he, fun x hx => inc₁ x _ (hStep x hx.1)⟩
    intro x hx
    refine ⟨hMap hx.1, ?_⟩
    obtain ⟨q, hq, _, hF⟩ := hStep x hx.1
    rintro ⟨r, hr, hB⟩
    apply hx.2
    refine ⟨r, hr, ?_⟩
    change B₂ (f x).2 r.2 ≠ 0 at hB
    rw [hF, Prod.snd_add, map_add, AddMonoidHom.add_apply, hq.2 r hr, add_zero] at hB
    exact hB
  have coverR : HasCover (directionStep (productPairing B₁ B₂) Q) A₂ :=
    cover₂.mono_rel (by
      rintro x y ⟨q, hq, hB, he⟩
      exact ⟨q, hq, fun hz => hB (congrArg Prod.snd hz), he⟩)
  have hDis : Disjoint L A₂ := by
    rw [Set.disjoint_left]
    exact fun _ hx hy => hx.2 hy
  have all : L ∪ A₂ = active (productPairing B₁ B₂) Q := by
    ext x
    constructor
    · rintro (hx | hx)
      · obtain ⟨q, hq, hB⟩ := hx.1
        exact ⟨q, hq.1, fun he => hB (congrArg Prod.fst he)⟩
      · obtain ⟨q, hq, hB⟩ := hx
        exact ⟨q, hq, fun he => hB (congrArg Prod.snd he)⟩
    · intro hx
      by_cases h : x ∈ A₂
      · exact Or.inr h
      · apply Or.inl
        refine ⟨?_, h⟩
        obtain ⟨q, hq, hn⟩ := hx
        have hq₂ : B₂ x.2 q.2 = 0 := by
          by_contra hz
          exact h ⟨q, hq, hz⟩
        have hq₁ : B₁ x.1 q.1 ≠ 0 := by
          intro he
          apply hn
          exact Prod.ext he hq₂
        have hx' := hDetect (show x.1 ∈ active B₁ (Prod.fst '' Q) from
          ⟨q.1, ⟨q, hq, rfl⟩, hq₁⟩)
        obtain ⟨_, ⟨r, hr, rfl⟩, hB⟩ := hx'
        exact ⟨r, hr, hB⟩
  rw [← all]
  exact coverL.union coverR hDis

/-- This criterion also handles two prime-power factors when both have
nonorthogonal directions. -/
theorem cover_two_primary_product [Finite G] [Finite K]
    [Finite C] [IsAddCyclic C] [Finite D] [IsAddCyclic D]
    {p k r l : ℕ} (hp : p.Prime) (hr : r.Prime) (hpOdd : p % 2 = 1) (hrOdd : r % 2 = 1)
    (han₁ : ∀ c : C, p ^ k • c = 0) (han₂ : ∀ d : D, r ^ l • d = 0)
    (B₁ : Pairing G C) (B₂ : Pairing K D) (Q : Set (G × K))
    (alt₁ : ∀ x, B₁ x x = 0) (alt₂ : ∀ x, B₂ x x = 0)
    (hNeg : ∀ q ∈ Q, -q ∈ Q)
    (hDetect : active B₁ (Prod.fst '' Q) ⊆
      active B₁ (Prod.fst '' directionsOrthogonalToSecond B₂ Q)) :
    HasCover (directionStep (productPairing B₁ B₂) Q) (active (productPairing B₁ B₂) Q) := by
  apply cover_coprime_product B₁ B₂ Q hDetect
  · apply primary_cover hp hpOdd han₁ B₁ alt₁
    rintro _ ⟨q, hq, rfl⟩
    refine ⟨-q, ⟨hNeg q hq.1, ?_⟩, rfl⟩
    intro z hz
    change B₂ (-q.2) z.2 = 0
    rw [map_neg, AddMonoidHom.neg_apply, hq.2 z hz, neg_zero]
  · apply primary_cover hr hrOdd han₂ B₂ alt₂
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨-q, hNeg q hq, rfl⟩

end NonorthogonalSums

namespace NonorthogonalSums

open OMA.S_mo_482432

private def matrixPairing {m n : ℕ} : Pairing (Vec m n) (ZMod m) where
  toFun p :=
    { toFun := fun q => pairing p q
      map_zero' := by simp [pairing]
      map_add' := by
        intro q r
        simp only [pairing, Pi.add_apply, mul_add, Finset.sum_add_distrib] }
  map_zero' := by ext q; simp [pairing]
  map_add' p r := by
    apply AddMonoidHom.ext; intro q
    change pairing (p + r) q = pairing p q + pairing r q
    simp only [pairing, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem matrixPairing_apply {m n : ℕ} (p q : Vec m n) :
    matrixPairing p q = pairing p q := rfl

private theorem matrixPairing_alt {m n : ℕ} (q : Vec m n) :
    matrixPairing q q = 0 := by
  rw [matrixPairing_apply]
  let upper (i j : Fin n) : ZMod m := if i < j then q i * q j else 0
  have split (i j : Fin n) :
      q i * (if i < j then 1 else if j < i then -1 else 0) * q j =
        upper i j - upper j i := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [upper, h, not_lt_of_ge h.le]
    · simp [upper]
    · simp [upper, h, not_lt_of_ge h.le]
      ring
  unfold pairing
  simp_rw [split, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := upper), sub_self]

/-- The exact cardinality bound in MO-482432 whenever all mutual direction
pairings are killed by one odd prime power. The ambient modulus is arbitrary. -/
theorem mo_482432_primary_pairings {m p e n : ℕ} (hm : 0 < m)
    (hp : p.Prime) (ho : p % 2 = 1) (P Q : Finset (Vec m n))
    (detects : ∀ x ∈ P, ∃ q ∈ Q, pairing x q ≠ 0)
    (hAnn : ∀ q ∈ Q, ∀ r ∈ Q, p ^ e • pairing q r = 0) :
    P.card ≤ (values P Q).ncard := by
  classical
  let : NeZero m := ⟨hm.ne'⟩
  let B : Pairing (Vec m n) (ZMod m) := matrixPairing
  let directions : Set (Vec m n) :=
    {r | ∃ q ∈ Q, r = q ∨ r = -q}
  have hNeg : ∀ q ∈ directions, -q ∈ directions := by
    rintro w ⟨q, hq, h | h⟩
    · exact ⟨q, hq, Or.inr (congrArg Neg.neg h)⟩
    · exact ⟨q, hq, Or.inl ((congrArg Neg.neg h).trans (neg_neg q))⟩
  have hSigns : ∀ q ∈ directions, ∀ r ∈ directions, p ^ e • B q r = 0 := by
    rintro a ⟨q, hq, ha⟩ b ⟨r, hr, hb⟩
    have he : p ^ e • B q r = 0 := hAnn q hq r hr
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] <;>
      simp only [map_neg, AddMonoidHom.neg_apply, smul_neg, he, neg_zero]
  obtain ⟨f, _, hInj, hAllowed⟩ :=
    primary_direction_cover hp ho B matrixPairing_alt directions hNeg hSigns
  have hActive (x : Vec m n) (hx : x ∈ P) : x ∈ active B directions := by
    obtain ⟨q, hq, hB⟩ := detects x hx
    exact ⟨q, ⟨q, hq, Or.inl rfl⟩, hB⟩
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn f ?_ ?_
  · intro x hx
    obtain ⟨w, ⟨q,hq, hw | hw⟩, hTest, hMove⟩ := hAllowed x (hActive x hx)
    · subst w
      exact ⟨x, hx, q, hq, hTest, Or.inl hMove⟩
    · subst w
      refine ⟨x, hx, q, hq, ?_, Or.inr ?_⟩
      · change B x (-q) ≠ 0 at hTest
        simpa only [map_neg, neg_ne_zero, B, matrixPairing_apply] using hTest
      · simpa only [sub_eq_add_neg] using hMove
  · intro x hx y hy he
    exact hInj (hActive x hx) (hActive y hy) he

/-- In particular, the result holds for every odd prime-power modulus. -/
theorem mo_482432_prime_power {p e n : ℕ} (hp : p.Prime) (ho : p % 2 = 1)
    (P Q : Finset (Vec (p ^ e) n))
    (detects : ∀ x ∈ P, ∃ q ∈ Q, pairing x q ≠ 0) :
    P.card ≤ (values P Q).ncard :=
  mo_482432_primary_pairings (e := e) (pow_pos hp.pos _) hp ho P Q detects
    (fun q _ r _ => ZModModule.char_nsmul_eq_zero (p ^ e) (pairing q r))

end NonorthogonalSums

#print axioms NonorthogonalSums.mo_482432_prime_power
#print axioms NonorthogonalSums.mo_482432_primary_pairings
#print axioms NonorthogonalSums.cover_two_primary_product
