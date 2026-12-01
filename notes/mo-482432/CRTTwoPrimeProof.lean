import PrimePowerProof

namespace NonorthogonalSums

namespace HasCover

/-- Disjoint local covers can be combined without changing any moves. -/
theorem iUnion_of_disjoint {V ι : Type*} {R : V → V → Prop} {S : ι → Set V}
    (hS : ∀ i, HasCover R (S i)) (hDis : Pairwise fun i j => Disjoint (S i) (S j)) :
    HasCover R (⋃ i, S i) := by
  classical
  choose f hMap hInj hMove using hS
  let g (x : V) := if h : ∃ i, x ∈ S i then f (Classical.choose h) x else x
  have on_set (i : ι) (x : V) (hx : x ∈ S i) : g x = f i x := by
    have hn : ∃ j, x ∈ S j := ⟨i, hx⟩
    have hi : Classical.choose hn = i := by
      by_contra he
      exact Set.disjoint_left.mp (hDis he) (Classical.choose_spec hn) hx
    simp only [g, dif_pos hn, hi]
  refine ⟨g, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    rw [on_set i x hi]
    exact Set.mem_iUnion.mpr ⟨i, hMap i hi⟩
  · intro x hx y hy he
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
    rw [on_set i x hi, on_set j y hj] at he
    have hEq : i = j := by
      by_contra hn
      have m := hMap j hj
      rw [← he] at m
      exact Set.disjoint_left.mp (hDis hn) (hMap i hi) m
    subst j
    exact hInj i hi hj he
  · intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    rw [on_set i x hi]
    exact hMove i x hi

end HasCover

def unitCycleStep {n : ℕ} (x y : ZMod n) : Prop := y = x + 1 ∨ y = x - 1

theorem unit_cycle_interval_cover {n : ℕ} [NeZero n] (first len : ℕ)
    (hEven : len % 2 = 0) (hBound : first + len ≤ n) :
    HasCover unitCycleStep {x : ZMod n | first ≤ x.val ∧ x.val < first + len} := by
  obtain ⟨f, hf⟩ := cyclic_interval_matching hEven hBound
  apply HasCover.of_involution f
  · intro x hx
    exact ⟨(hf x hx.1 hx.2).1, (hf x hx.1 hx.2).2.1⟩
  · intro x hx
    exact (hf x hx.1 hx.2).2.2.2
  · intro x hx
    exact (hf x hx.1 hx.2).2.2.1

theorem unit_cycle_single_hole {n : ℕ} [NeZero n] (hOdd : n % 2 = 1) (b : ZMod n) :
    HasCover unitCycleStep {x : ZMod n | x ≠ b} := by
  obtain ⟨f, hf⟩ := cyclic_path_matching hOdd b
  exact HasCover.of_involution f (fun x hx => (hf x hx).1)
    (fun x hx => (hf x hx).2.2) (fun x hx => (hf x hx).2.1)

section Periodic

/-- Remove the prefix of multiples of `b` from zero through `(a-3)*b`.
The surviving intervals have lengths `b-1` and `3*b-1`. -/
theorem unit_cycle_periodic_holes (a b : ℕ) [NeZero (a * b)]
    (ha : 3 ≤ a) (hb : 0 < b) (hOdd : b % 2 = 1) :
    HasCover unitCycleStep {x : ZMod (a * b) | ¬ (b ∣ x.val ∧ x.val ≤ (a - 3) * b)} := by
  let N := a * b
  let L := (a - 3) * b
  have hN : N = L + 3 * b := by
    have hEq : a = (a - 3) + 3 := by omega
    change a * b = (a - 3) * b + 3 * b
    conv_lhs => rw [hEq, Nat.add_mul]
  let row (i : Fin (a - 3)) : Set (ZMod N) :=
    {x | i.val * b < x.val ∧ x.val < (i.val + 1) * b}
  let tail : Set (ZMod N) := {x | L < x.val}
  have coverRow (i : Fin (a-3)) : HasCover unitCycleStep (row i) := by
    have hEnd : i.val * b + 1 + (b - 1) = (i.val + 1) * b := by
      rw [Nat.add_mul, one_mul]
      omega
    have hBound : (i.val + 1) * b ≤ N :=
      Nat.mul_le_mul_right b (by have hi := i.isLt; omega)
    have hEven : (b - 1) % 2 = 0 := by omega
    convert unit_cycle_interval_cover (n := N) (i.val * b + 1) (b - 1)
      hEven (hEnd ▸ hBound) using 1
    ext x
    change (_ < x.val ∧ x.val < _) ↔ (_ + 1 ≤ x.val ∧ x.val < _)
    rw [hEnd]
    omega
  have coverTail : HasCover unitCycleStep tail := by
    have hEnd : L + 1 + (3 * b - 1) = N := by omega
    have hEven : (3 * b - 1) % 2 = 0 := by omega
    convert unit_cycle_interval_cover (n := N) (L + 1) (3*b-1)
      hEven hEnd.le using 1
    ext x
    change L < x.val ↔ L + 1 ≤ x.val ∧ x.val < L + 1 + (3 * b - 1)
    rw [hEnd]
    have hx := ZMod.val_lt x
    omega
  have disjRow : Pairwise (fun i j : Fin (a-3) => Disjoint (row i) (row j)) := by
    intro i j he
    apply Set.disjoint_left.mpr
    intro x hx hy
    change i.val * b < x.val ∧ x.val < (i.val + 1) * b at hx
    change j.val * b < x.val ∧ x.val < (j.val + 1) * b at hy
    rcases lt_trichotomy i.val j.val with hij | hij | hji
    · have hLe : (i.val + 1) * b ≤ j.val * b := Nat.mul_le_mul_right b (by omega)
      exact (not_lt_of_ge hLe) (hy.1.trans hx.2)
    · exact he (Fin.ext hij)
    · have hLe : (j.val + 1) * b ≤ i.val * b := Nat.mul_le_mul_right b (by omega)
      exact (not_lt_of_ge hLe) (hx.1.trans hy.2)
  have disjTail : Disjoint (⋃ i, row i) tail := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    have hLe : (i.val + 1) * b ≤ L := Nat.mul_le_mul_right b (by have hi := i.isLt; omega)
    exact (not_lt_of_ge hLe) (hy.trans hi.2)
  have hUnion : (⋃ i, row i) ∪ tail =
      {x : ZMod N | ¬ (b ∣ x.val ∧ x.val ≤ L)} := by
    ext x
    constructor
    · rintro (h | h)
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
        rintro ⟨⟨j, hj⟩, _⟩
        change i.val * b < x.val ∧ x.val < (i.val + 1) * b at hi
        rw [hj, mul_comm b j] at hi
        have hlo : i.val < j := by
          by_contra hn
          exact (not_lt_of_ge (Nat.mul_le_mul_right b (by omega))) hi.1
        exact (not_lt_of_ge (Nat.mul_le_mul_right b (by omega))) hi.2
      · exact fun hz => (not_le_of_gt h) hz.2
    · intro hx
      by_cases hEnd : L < x.val
      · exact Or.inr hEnd
      · left
        have hNon : ¬b ∣ x.val := fun h => hx ⟨h, by omega⟩
        have hxL : x.val < L := by
          by_contra h
          have eq : x.val = L := by omega
          exact hNon (eq.symm ▸ dvd_mul_left b (a-3))
        let i : Fin (a - 3) := ⟨x.val / b, (Nat.div_lt_iff_lt_mul hb).mpr hxL⟩
        refine Set.mem_iUnion.mpr ⟨i, ?_⟩
        change (x.val / b) * b < x.val ∧ x.val < (x.val / b + 1) * b
        constructor
        · have hMod : x.val % b ≠ 0 := fun h => hNon (Nat.dvd_of_mod_eq_zero h)
          have hSum := Nat.mod_add_div x.val b
          rw [mul_comm b (x.val / b)] at hSum
          omega
        · exact (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self _)
  rw [← hUnion]
  exact (HasCover.iUnion_of_disjoint coverRow disjRow).union coverTail disjTail

end Periodic

end NonorthogonalSums

#print axioms NonorthogonalSums.unit_cycle_periodic_holes

namespace NonorthogonalSums

/-- The signed unit step becomes a simultaneous step on both CRT coordinates. -/
def diagonalStep {a b : ℕ} (x y : ZMod a × ZMod b) : Prop :=
  y = x + (1,1) ∨ y = x - (1,1)

def otherZeroSlots {a b : ℕ} (x : ZMod a × ZMod b) : Prop :=
  x.2 = 0 ∧ x ≠ (0,0) ∧ x ≠ ((b : ZMod a),0)

private theorem crt_step {a b : ℕ} (h : a.Coprime b) (t : ZMod (a*b))
    (x y : ZMod (a*b)) (he : unitCycleStep x y) :
    diagonalStep (ZMod.chineseRemainder h (x+t)) (ZMod.chineseRemainder h (y+t)) := by
  rcases he with he | he
  · left
    rw [he, add_right_comm x 1 t, map_add, map_one]
    rfl
  · right
    rw [he, sub_add_eq_add_sub, map_sub, map_one]
    rfl

private theorem unshifted_slot {a b : ℕ} (cop : a.Coprime b)
    (x : ℕ) : ZMod.chineseRemainder cop (x : ZMod (a*b)) = ((x : ZMod a), (x : ZMod b)) := by
  rw [map_natCast]
  rfl

theorem crt_single_slot_cover {a b : ℕ} [NeZero (a*b)]
    (cop : a.Coprime b) (ha : a % 2 = 1) (hb : b % 2 = 1) :
    HasCover diagonalStep {x : ZMod a × ZMod b | x ≠ ((b : ZMod a),0)} := by
  let e := (ZMod.chineseRemainder cop).toEquiv
  have ho : a*b % 2 = 1 := by simp [Nat.mul_mod, ha, hb]
  have hC := unit_cycle_single_hole ho (b : ZMod (a*b))
  have hs (x y : ZMod (a*b)) (he : unitCycleStep x y) : diagonalStep (e x) (e y) := by
    change diagonalStep (ZMod.chineseRemainder cop x) (ZMod.chineseRemainder cop y)
    simpa only [add_zero] using crt_step cop 0 x y he
  have hHole : e (b : ZMod (a*b)) = ((b : ZMod a),0) := by
    change ZMod.chineseRemainder cop (b : ZMod (a*b)) = _
    rw [unshifted_slot, ZMod.natCast_self]
  have hSets : e '' {x : ZMod (a*b) | x ≠ (b : ZMod (a*b))} =
      {x : ZMod a × ZMod b | x ≠ ((b : ZMod a),0)} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩ hy
      exact hx (e.injective (hy.trans hHole.symm))
    · intro hy
      obtain ⟨x, rfl⟩ := e.surjective y
      exact ⟨x, fun he => hy (he.symm ▸ hHole), rfl⟩
  rw [← hSets]
  exact hC.transport e hs

private theorem periodic_range {a b t : ℕ} (ha : 3 ≤ a) (hb : 0 < b)
    (ht : t < a*b) (hD : b ∣ t) :
    (t ≠ (a-2)*b ∧ t ≠ (a-1)*b) ↔ t ≤ (a-3)*b := by
  obtain ⟨j,rfl⟩ := hD
  rw [mul_comm b j]
  rw [mul_comm b j] at ht
  have hj : j < a := (Nat.mul_lt_mul_right hb).mp ht
  constructor
  · intro h
    have h₁ : j ≠ a-2 := fun he => h.1 (he ▸ rfl)
    have h₂ : j ≠ a-1 := fun he => h.2 (he ▸ rfl)
    exact Nat.mul_le_mul_right b (by omega)
  · intro h
    have hle : j ≤ a-3 := (Nat.mul_le_mul_right_iff hb).mp h
    exact ⟨(Nat.mul_lt_mul_of_pos_right (by omega) hb).ne,
      (Nat.mul_lt_mul_of_pos_right (by omega) hb).ne⟩

/-- In one orbit of the simultaneous step, the slots with zero second
coordinate can be split between two copies. This covers the complement
of every such slot except the origin and the distinguished first slot. -/
theorem crt_other_slots_cover {a b : ℕ} [NeZero (a*b)] [NeZero b]
    (cop : a.Coprime b) (ha : 3 ≤ a) (hb : 0 < b) (hOdd : b % 2 = 1) :
    HasCover diagonalStep {x : ZMod a × ZMod b | ¬ otherZeroSlots x} := by
  let N := a*b
  let e := (Equiv.addRight ((2*b : ℕ) : ZMod N)).trans (ZMod.chineseRemainder cop).toEquiv
  have eSnd (x : ZMod N) : (e x).2 = (x.val : ZMod b) := by
    change (ZMod.chineseRemainder cop (x + ((2*b : ℕ) : ZMod N))).2 = _
    rw [map_add, Prod.snd_add, unshifted_slot]
    have hz : ((2*b : ℕ) : ZMod b) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_left b 2)
    rw [hz, add_zero]
    conv_lhs => rw [← ZMod.natCast_zmod_val x, unshifted_slot]
  let x₀ : ZMod N := ((a-2)*b : ℕ)
  let x₁ : ZMod N := ((a-1)*b : ℕ)
  have e₀ : e x₀ = (0,0) := by
    change ZMod.chineseRemainder cop ((((a-2)*b : ℕ) : ZMod N) + ((2*b : ℕ) : ZMod N)) = _
    have h : (a - 2) * b + 2*b = a*b := by
      rw [← Nat.add_mul]
      congr 1
      omega
    rw [← Nat.cast_add, h, ZMod.natCast_self, map_zero]
    rfl
  have e₁ : e x₁ = ((b : ZMod a),0) := by
    change ZMod.chineseRemainder cop ((((a-1)*b : ℕ) : ZMod N) + ((2*b : ℕ) : ZMod N)) = _
    have h : (a - 1) * b + 2*b = a*b + b := calc
      (a-1)*b + 2*b = (a-1+2)*b := (Nat.add_mul _ _ _).symm
      _ = (a+1)*b := by congr 1; omega
      _ = a*b + b := by rw [Nat.add_mul, one_mul]
    rw [← Nat.cast_add, h, Nat.cast_add, ZMod.natCast_self, zero_add, unshifted_slot,
      ZMod.natCast_self]
  have val₀ : x₀.val = (a-2)*b :=
    ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_right (by omega) hb)
  have val₁ : x₁.val = (a-1)*b :=
    ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_right (by omega) hb)
  have hH (x : ZMod N) : otherZeroSlots (e x) ↔
      b ∣ x.val ∧ x.val ≤ (a-3)*b := by
    unfold otherZeroSlots
    rw [eSnd, ZMod.natCast_eq_zero_iff, ← e₀, ← e₁]
    have hV₀ : x ≠ x₀ ↔ x.val ≠ (a-2)*b := by
      simpa only [val₀] using not_congr ((ZMod.val_injective N).eq_iff (a := x) (b := x₀)).symm
    have hV₁ : x ≠ x₁ ↔ x.val ≠ (a-1)*b := by
      simpa only [val₁] using not_congr ((ZMod.val_injective N).eq_iff (a := x) (b := x₁)).symm
    simp only [ne_eq, e.apply_eq_iff_eq]
    constructor
    · rintro ⟨hd,h₀,h₁⟩
      exact ⟨hd, (periodic_range ha hb (ZMod.val_lt x) hd).mp
        ⟨hV₀.mp h₀, hV₁.mp h₁⟩⟩
    · rintro ⟨hd,hx⟩
      obtain ⟨h₀,h₁⟩ := (periodic_range ha hb (ZMod.val_lt x) hd).mpr hx
      exact ⟨hd,hV₀.mpr h₀,hV₁.mpr h₁⟩
  have eq : e '' {x : ZMod N | ¬ (b ∣ x.val ∧ x.val ≤ (a-3)*b)} =
      {x : ZMod a × ZMod b | ¬ otherZeroSlots x} := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact fun he => hx ((hH x).mp he)
    · intro hy
      obtain ⟨x,rfl⟩ := e.surjective y
      exact ⟨x, fun hx => hy ((hH x).mpr hx), rfl⟩
  rw [← eq]
  exact (unit_cycle_periodic_holes a b ha hb hOdd).transport e (crt_step cop _)

end NonorthogonalSums

#print axioms NonorthogonalSums.crt_other_slots_cover

namespace NonorthogonalSums

def detPairing (n : ℕ) : Pairing (Grid n) (ZMod n) where
  toFun x :=
    { toFun := fun y => x.1*y.2 - x.2*y.1
      map_zero' := by simp
      map_add' := by
        intro y z
        change x.1*(y.2+z.2) - x.2*(y.1+z.1) =
          (x.1*y.2 - x.2*y.1) + (x.1*z.2 - x.2*z.1)
        ring }
  map_zero' := by
    apply AddMonoidHom.ext
    intro x
    change 0*x.2 - 0*x.1 = 0
    simp
  map_add' x y := by
    apply AddMonoidHom.ext
    intro z
    change (x.1+y.1)*z.2 - (x.2+y.2)*z.1 =
      (x.1*z.2 - x.2*z.1) + (y.1*z.2 - y.2*z.1)
    ring

@[simp]
theorem detPairing_apply {n : ℕ} (x y : Grid n) :
    detPairing n x y = x.1*y.2 - x.2*y.1 := rfl

theorem detPairing_alt {n : ℕ} (x : Grid n) : detPairing n x x = 0 := by
  simp [mul_comm]

theorem coordinate_dirs_detect {n : ℕ} (Q : Set (Grid n)) (u : (1,0) ∈ Q)
    (v : (0,1) ∈ Q) : active (detPairing n) Q = {x | x ≠ 0} := by
  ext x
  constructor
  · rintro ⟨q, _, h⟩ rfl
    exact h (by simp)
  · intro hx
    by_cases hy : x.2 = 0
    · refine ⟨(0,1), v, ?_⟩
      have hx' : x.1 ≠ 0 := fun hz => hx (Prod.ext hz hy)
      simpa using hx'
    · refine ⟨(1,0), u, ?_⟩
      simpa using hy

theorem gridStep_direction {n : ℕ} (Q : Set (Grid n)) (u : (1,0) ∈ Q)
    (v : (0,1) ∈ Q) (hNeg : ∀ q ∈ Q, -q ∈ Q)
    {x y : Grid n} (h : gridStep x y) : directionStep (detPairing n) Q x y := by
  rcases h with ⟨hs, hy, hp|hm⟩ | ⟨hs, hx, hp|hm⟩
  · exact ⟨(1,0), u, by simpa using hs, Prod.ext hp (by simpa using hy)⟩
  · refine ⟨-(1,0), hNeg _ u, ?_, ?_⟩
    · simpa [map_neg] using hs
    · exact Prod.ext (by simpa [sub_eq_add_neg] using hm) (by simpa using hy)
  · exact ⟨(0,1), v, by simpa using hs, Prod.ext (by simpa using hx) hp⟩
  · refine ⟨-(0,1), hNeg _ v, ?_, ?_⟩
    · simpa [map_neg] using hs
    · exact Prod.ext (by simpa using hx) (by simpa [sub_eq_add_neg] using hm)

theorem coordinate_dirs_cover {n : ℕ} [NeZero n] (hn : 2 < n) (hOdd : n % 2 = 1)
    (Q : Set (Grid n)) (u : (1,0) ∈ Q) (v : (0,1) ∈ Q) (hNeg : ∀ q ∈ Q, -q ∈ Q) :
    HasCover (directionStep (detPairing n) Q) (active (detPairing n) Q) := by
  rw [coordinate_dirs_detect Q u v]
  have hP : {x : Grid n | x ≠ 0} = punctured := by
    ext x
    exact (mem_punctured_iff x).symm
  rw [hP]
  exact (grid_punctured_cover hn hOdd).mono_rel (fun _ _ h => gridStep_direction Q u v hNeg h)

end NonorthogonalSums

#print axioms NonorthogonalSums.coordinate_dirs_cover

namespace NonorthogonalSums

abbrev CRTGrid (a b : ℕ) := Grid a × Grid b

def linePairing (a b : ℕ) : Pairing (CRTGrid a b) (ZMod a × ZMod b) :=
  productPairing (detPairing a) (detPairing b)

def pureAxis {a b : ℕ} : CRTGrid a b := ((1,0),(0,0))

def coupledAxis {a b : ℕ} : CRTGrid a b := ((0,1),(1,0))

def coupledSecond {a b : ℕ} (r : ZMod a) : CRTGrid a b := ((0,r),(0,1))

private def centerMap (a b : ℕ) : ZMod a × Grid b →+ CRTGrid a b where
  toFun x := ((0,x.1),x.2)
  map_zero' := rfl
  map_add' x y := by simp

private theorem center_cover {a b : ℕ} [NeZero b] (hb : 2 < b) (hOdd : b % 2 = 1)
    (Q : Set (CRTGrid a b)) (r : ZMod a)
    (v : coupledAxis ∈ Q) (w : coupledSecond r ∈ Q) (hNeg : ∀ q ∈ Q, -q ∈ Q) :
    HasCover (directionStep (linePairing a b) Q)
      {x : CRTGrid a b | x.1.1 = 0 ∧ x.2 ≠ 0} := by
  let E := centerMap a b
  let p := AddMonoidHom.snd (ZMod a) (Grid b)
  let D := E ⁻¹' Q
  let B := pullPairing (detPairing b) p
  let T := p '' D
  have hv : (1,0) ∈ T := ⟨(1,(1,0)), v, rfl⟩
  have hw : (0,1) ∈ T := ⟨(r,(0,1)), w, rfl⟩
  have hNegT : ∀ q ∈ T, -q ∈ T := by
    rintro _ ⟨q,hq,rfl⟩
    refine ⟨-q, ?_, map_neg p q⟩
    change E (-q) ∈ Q
    rw [map_neg]
    exact hNeg (E q) hq
  have projCover := coordinate_dirs_cover hb hOdd T hv hw hNegT
  have c := cover_lift_pairing p B (detPairing b) D (fun _ _ => rfl) projCover
  have hActive (x : ZMod a × Grid b) : x ∈ active B D ↔ x.2 ≠ 0 := by
    have h' : x ∈ active B D ↔ p x ∈ active (detPairing b) T := by
      constructor
      · rintro ⟨q,hq,he⟩
        exact ⟨p q, ⟨q,hq,rfl⟩, he⟩
      · rintro ⟨_,⟨q,hq,rfl⟩,he⟩
        exact ⟨q,hq,he⟩
    rw [h', coordinate_dirs_detect T hv hw]
    rfl
  have hInj : Function.Injective E := by
    intro x y he
    have he₁ := congrArg (fun t : CRTGrid a b => t.1.2) he
    have he₂ := congrArg (fun t : CRTGrid a b => t.2) he
    exact Prod.ext he₁ he₂
  have hSet : E '' active B D = {x : CRTGrid a b | x.1.1 = 0 ∧ x.2 ≠ 0} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨rfl,(hActive y).mp hy⟩
    · rintro ⟨h1,h2⟩
      exact ⟨(x.1.2,x.2), (hActive _).mpr h2, Prod.ext (Prod.ext h1.symm rfl) rfl⟩
  rw [← hSet]
  apply c.image E hInj
  rintro x y ⟨q,hq,he,rfl⟩
  exact ⟨E q,hq,fun hn => he (congrArg Prod.snd hn), map_add E x q⟩

def slotSide {a : ℕ} (b : ℕ) (s : ZMod a) : ZMod a :=
  if s = (b : ZMod a) then 1 else -1

private theorem slotSide_nonzero {a b : ℕ} [Nontrivial (ZMod a)] (s : ZMod a) :
    slotSide b s ≠ 0 := by
  unfold slotSide
  split <;> simp

private def exchangeSlots {a b : ℕ} : Set (CRTGrid a b) :=
  {x | x.2 = 0 ∧ x.1.2 ≠ 0 ∧ (x.1.1 = 0 ∨ x.1.1 = slotSide b x.1.2)}

private theorem line_swaps_cover {a b : ℕ} [Nontrivial (ZMod a)] (Q : Set (CRTGrid a b))
    (u : pureAxis ∈ Q) (hNeg : ∀ q ∈ Q, -q ∈ Q) :
    HasCover (directionStep (linePairing a b) Q) exchangeSlots := by
  let B := linePairing a b
  have alt (x : CRTGrid a b) : B x x = 0 := by
    change productPairing (detPairing a) (detPairing b) x x = 0
    exact Prod.ext (detPairing_alt x.1) (detPairing_alt x.2)
  let f (x : CRTGrid a b) : CRTGrid a b :=
    ((if x.1.1 = 0 then slotSide b x.1.2 else 0, x.1.2), x.2)
  have forward (s : ZMod a) (g : Grid b) (hs : s ≠ 0) :
      directionStep B Q ((0,s),g) ((slotSide b s,s),g) := by
    by_cases he : s = (b : ZMod a)
    · refine ⟨pureAxis, u, ?_, ?_⟩
      · intro hn
        apply hs
        simpa [B, linePairing, pureAxis] using congrArg Prod.fst hn
      · simp [slotSide, he, pureAxis, Prod.mk_add_mk]
    · refine ⟨-pureAxis, hNeg _ u, ?_, ?_⟩
      · intro hn
        apply hs
        simpa [B, linePairing, pureAxis] using congrArg Prod.fst hn
      · simp [slotSide, he, pureAxis, Prod.mk_add_mk]
  apply HasCover.of_involution f
  · rintro x ⟨h0,hs,hx⟩
    by_cases ht : x.1.1 = 0
    · exact ⟨h0,hs,Or.inr (if_pos ht)⟩
    · exact ⟨h0,hs,Or.inl (if_neg ht)⟩
  · rintro ⟨⟨t,s⟩,g⟩ ⟨_,_,ht⟩
    have hn : slotSide b s ≠ 0 := slotSide_nonzero s
    rcases ht with ht | ht
    · change t = 0 at ht
      subst t
      simp [f, hn]
    · change t = slotSide b s at ht
      subst t
      simp [f, hn]
  · rintro ⟨⟨t,s⟩,g⟩ ⟨_,hs,ht⟩
    have hn : slotSide b s ≠ 0 := slotSide_nonzero s
    rcases ht with ht | ht
    · change t = 0 at ht
      subst t
      simpa [f] using forward s g hs
    · change t = slotSide b s at ht
      subst t
      simpa [f, hn] using directionStep_symm alt hNeg (forward s g hs)

theorem diagonal_full_cover {a b : ℕ} :
    HasCover (@diagonalStep a b) Set.univ := by
  refine ⟨fun p => p+(1,1), fun _ _ => Set.mem_univ _, ?_, fun _ _ => Or.inl rfl⟩
  intro _ _ _ _ he
  exact add_right_cancel he

theorem crt_row_cover {a b : ℕ} [NeZero (a*b)] [NeZero b]
    [Nontrivial (ZMod a)] (cop : a.Coprime b) (ha : 2 < a) (hb : 0 < b)
    (haOdd : a % 2 = 1) (hbOdd : b % 2 = 1)
    (σ : (b : ZMod a) ≠ 0) (t : ZMod a) (w : ZMod b) :
    HasCover diagonalStep
      {z : ZMod a × ZMod b | ¬ (w = 0 ∧ z.2 = 0 ∧ z.1 ≠ 0 ∧ t = slotSide b z.1)} := by
  let A : Set (ZMod a × ZMod b) :=
    {z | ¬ (w = 0 ∧ z.2 = 0 ∧ z.1 ≠ 0 ∧ t = slotSide b z.1)}
  change HasCover diagonalStep A
  have : Fact (2 < a) := ⟨ha⟩
  have hd : (-1 : ZMod a) ≠ 1 := ZMod.neg_one_ne_one
  by_cases hw : w = 0
  · by_cases hpos : t = 1
    · have e : A = {x : ZMod a × ZMod b | x ≠ ((b : ZMod a),0)} := by
        ext z
        by_cases hc : z.1 = (b : ZMod a)
        · simp [A, hw, hpos, slotSide, hc, σ, Prod.ext_iff]
        · simp [A, hw, hpos, slotSide, hc, hd.symm, Prod.ext_iff]
      rw [e]
      exact crt_single_slot_cover cop haOdd hbOdd
    · by_cases hneg : t = -1
      · have e : A = {x : ZMod a × ZMod b | ¬ otherZeroSlots x} := by
          ext z
          by_cases hc : z.1 = (b : ZMod a) <;>
            simp [A, hw, hneg, slotSide, hc, hd, otherZeroSlots, Prod.ext_iff] <;> tauto
        rw [e]
        exact crt_other_slots_cover cop ha (by omega) hbOdd
      · have e : A = Set.univ := by
          ext z
          by_cases hc : z.1 = (b : ZMod a) <;> simp [A, slotSide, hc, hpos, hneg]
        rw [e]
        exact diagonal_full_cover
  · have e : A = Set.univ := by ext z; simp [A, hw]
    rw [e]
    exact diagonal_full_cover

private def rowRemainder {a b : ℕ} : Set (CRTGrid a b) :=
  {x | x.1.1 ≠ 0 ∧ ¬ (x.2 = 0 ∧ x.1.2 ≠ 0 ∧ x.1.1 = slotSide b x.1.2)}

private theorem cover_row_remainder {a b : ℕ} [NeZero (a*b)] [NeZero b]
    [Nontrivial (ZMod a)] (cop : a.Coprime b) (ha : 2 < a) (hb : 0 < b)
    (haOdd : a % 2 = 1) (hbOdd : b % 2 = 1)
    (σ : (b : ZMod a) ≠ 0) (Q : Set (CRTGrid a b))
    (v : coupledAxis ∈ Q) (hNeg : ∀ q ∈ Q, -q ∈ Q) :
    HasCover (directionStep (linePairing a b) Q) rowRemainder := by
  let I := {i : ZMod a × ZMod b // i.1 ≠ 0}
  let e (i : I) (z : ZMod a × ZMod b) : CRTGrid a b := ((i.1.1,z.1),(z.2,i.1.2))
  let D (i : I) : Set (ZMod a × ZMod b) :=
    {z | ¬ (i.1.2 = 0 ∧ z.2 = 0 ∧ z.1 ≠ 0 ∧ i.1.1 = slotSide b z.1)}
  let A (i : I) := e i '' D i
  have locals (i : I) : HasCover (directionStep (linePairing a b) Q) (A i) := by
    have hc := crt_row_cover cop ha (by omega : 0 < b) haOdd hbOdd σ i.1.1 i.1.2
    apply hc.image (e i)
    · intro x y he
      exact Prod.ext (congrArg (fun z : CRTGrid a b => z.1.2) he)
        (congrArg (fun z : CRTGrid a b => z.2.1) he)
    · intro x y hh
      rcases hh with rfl | rfl
      · refine ⟨coupledAxis,v,?_,?_⟩
        · intro he
          exact i.2 (by simpa [linePairing, e, coupledAxis] using congrArg Prod.fst he)
        · simp [e, coupledAxis, Prod.mk_add_mk]
      · refine ⟨-coupledAxis,hNeg _ v,?_,?_⟩
        · intro he
          exact i.2 (by simpa [linePairing, e, coupledAxis] using congrArg Prod.fst he)
        · simp [e, coupledAxis, sub_eq_add_neg, Prod.mk_add_mk]
  have disj : Pairwise fun i j : I => Disjoint (A i) (A j) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    apply hij
    apply Subtype.ext
    exact Prod.ext ((congrArg (fun z : CRTGrid a b => z.1.1) he).symm)
      ((congrArg (fun z : CRTGrid a b => z.2.2) he).symm)
  have all : (⋃ i, A i) = rowRemainder (a := a) (b := b) := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,z,hz,rfl⟩ := Set.mem_iUnion.mp hx
      refine ⟨i.2, ?_⟩
      rintro ⟨h0,h1,h2⟩
      exact hz ⟨congrArg Prod.snd h0, congrArg Prod.fst h0,h1,h2⟩
    · rintro ⟨h0,hx⟩
      let i : I := ⟨(x.1.1,x.2.2),h0⟩
      let z : ZMod a × ZMod b := (x.1.2,x.2.1)
      refine Set.mem_iUnion.mpr ⟨i,z,?_,rfl⟩
      rintro ⟨hw,hz,hs,ht⟩
      exact hx ⟨Prod.ext hz hw,hs,ht⟩
  rw [← all]
  exact HasCover.iUnion_of_disjoint locals disj

/-- A pure axis and two probes whose first coordinates share the other
axis cover the full punctured grid for any coprime odd moduli. -/
theorem crt_three_directions_cover {a b : ℕ} [NeZero (a*b)] [NeZero b]
    (cop : a.Coprime b) (ha : 2 < a) (hb : 2 < b)
    (haOdd : a % 2 = 1) (hbOdd : b % 2 = 1)
    (Q : Set (CRTGrid a b)) (r : ZMod a)
    (u : pureAxis ∈ Q) (v : coupledAxis ∈ Q) (w : coupledSecond r ∈ Q)
    (hNeg : ∀ q ∈ Q, -q ∈ Q) :
    HasCover (directionStep (linePairing a b) Q) {x | x ≠ 0} := by
  have : Nontrivial (ZMod a) := ZMod.nontrivial_iff.mpr (by omega)
  have σ : (b : ZMod a) ≠ 0 := ((ZMod.isUnit_iff_coprime b a).mpr cop.symm).ne_zero
  let A : Set (CRTGrid a b) := {x | x.1.1 = 0 ∧ x.2 ≠ 0}
  let B : Set (CRTGrid a b) := exchangeSlots
  let C : Set (CRTGrid a b) := rowRemainder
  have ca := center_cover hb hbOdd Q r v w hNeg
  have cb := line_swaps_cover Q u hNeg
  have cc := cover_row_remainder cop ha (by omega : 0 < b) haOdd hbOdd σ Q v hNeg
  have hab : Disjoint A B := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨_,h1⟩ ⟨h2,_,_⟩
    exact h1 h2
  have hDis : Disjoint (A ∪ B) C := by
    apply Set.disjoint_left.mpr
    rintro _ (⟨h1,_⟩ | ⟨h1,h2,h3⟩) ⟨n0,hn⟩
    · exact n0 h1
    · exact h3.elim n0 (fun he => hn ⟨h1,h2,he⟩)
  have all : (A ∪ B) ∪ C = {x | x ≠ 0} := by
    ext x
    have hz : x = 0 ↔ x.1.1 = 0 ∧ x.1.2 = 0 ∧ x.2 = 0 := by
      constructor
      · rintro rfl
        exact ⟨rfl,rfl,rfl⟩
      · rintro ⟨h1,h2,h3⟩
        exact Prod.ext (Prod.ext h1 h2) h3
    change ((x.1.1 = 0 ∧ x.2 ≠ 0) ∨
      (x.2 = 0 ∧ x.1.2 ≠ 0 ∧ (x.1.1 = 0 ∨ x.1.1 = slotSide b x.1.2))) ∨
      (x.1.1 ≠ 0 ∧ ¬ (x.2 = 0 ∧ x.1.2 ≠ 0 ∧ x.1.1 = slotSide b x.1.2)) ↔ x ≠ 0
    simp only [ne_eq, hz]
    tauto
  rw [← all]
  exact (ca.union cb hab).union cc hDis

end NonorthogonalSums

#print axioms NonorthogonalSums.crt_three_directions_cover

namespace NonorthogonalSums

def planeScale {n : ℕ} (r : ZMod n) (u : Grid n) : Grid n :=
  (r*u.1, r*u.2)

def basisMap {n : ℕ} (u v : Grid n) : Grid n →+ Grid n where
  toFun x := (x.1*u.1+x.2*v.1, x.1*u.2+x.2*v.2)
  map_zero' := by simp
  map_add' x y := by
    apply Prod.ext
    · change (x.1+y.1)*u.1+(x.2+y.2)*v.1 =
        (x.1*u.1+x.2*v.1)+(y.1*u.1+y.2*v.1)
      ring
    · change (x.1+y.1)*u.2+(x.2+y.2)*v.2 =
        (x.1*u.2+x.2*v.2)+(y.1*u.2+y.2*v.2)
      ring

@[simp]
theorem basisMap_axis1 {n : ℕ} (u v : Grid n) : basisMap u v (1,0) = u := by
  simp [basisMap]

@[simp]
theorem basisMap_axis2 {n : ℕ} (u v : Grid n) : basisMap u v (0,1) = v := by
  simp [basisMap]

@[simp]
theorem basisMap_line {n : ℕ} (u v : Grid n) (r : ZMod n) :
    basisMap u v (0,r) = planeScale r v := by simp [basisMap, planeScale]

theorem det_basisMap {n : ℕ} (u v x y : Grid n) :
    detPairing n (basisMap u v x) (basisMap u v y) =
      detPairing n u v * detPairing n x y := by
  simp [basisMap]
  ring

theorem det_basis_left {n : ℕ} (u v x : Grid n) :
    detPairing n u (basisMap u v x) = detPairing n u v * x.2 := by
  simp [basisMap]
  ring

theorem det_basis_right {n : ℕ} (u v x : Grid n) :
    detPairing n (basisMap u v x) v = detPairing n u v * x.1 := by
  simp [basisMap]
  ring

theorem det_scale_right {n : ℕ} (x y : Grid n) (r : ZMod n) :
    detPairing n x (planeScale r y) = r * detPairing n x y := by
  simp [planeScale]
  ring

theorem det_skew {n : ℕ} (x y : Grid n) :
    detPairing n x y = -detPairing n y x := by simp; ring

theorem basisMap_injective {n : ℕ} [Fact n.Prime] (u v : Grid n)
    (h : detPairing n u v ≠ 0) : Function.Injective (basisMap u v) := by
  intro x y he
  have h₁ := congrArg (fun z => detPairing n z v) he
  have h₂ := congrArg (fun z => detPairing n u z) he
  rw [det_basis_right, det_basis_right] at h₁
  rw [det_basis_left, det_basis_left] at h₂
  exact Prod.ext (mul_left_cancel₀ h h₁) (mul_left_cancel₀ h h₂)

noncomputable def detBasis {n : ℕ} [Fact n.Prime] (u v : Grid n)
    (h : detPairing n u v ≠ 0) : Grid n ≃+ Grid n :=
  AddEquiv.ofBijective _ ⟨basisMap_injective u v h,
    Finite.injective_iff_surjective.mp (basisMap_injective u v h)⟩

theorem detBasis_apply {n : ℕ} [Fact n.Prime] (u v : Grid n)
    (h : detPairing n u v ≠ 0) (x : Grid n) : detBasis u v h x = basisMap u v x := rfl

theorem det_orthogonal_line {n : ℕ} [Fact n.Prime] {u x : Grid n} (hu : u ≠ 0)
    (h : detPairing n u x = 0) : ∃ r : ZMod n, x = planeScale r u := by
  have hExist : ∃ v, detPairing n u v ≠ 0 := by
    by_cases h0 : u.1 = 0
    · exact ⟨(1,0), by
        simpa using (show u.2 ≠ 0 from fun hv => hu (Prod.ext h0 hv))⟩
    · exact ⟨(0,1), by simpa using h0⟩
  obtain ⟨v, hv⟩ := hExist
  let E := detBasis u v hv
  obtain ⟨z, rfl⟩ := E.surjective x
  change detPairing n u (basisMap u v z) = 0 at h
  rw [det_basis_left] at h
  obtain ⟨r, s⟩ := z
  have hs : s = 0 := (mul_eq_zero.mp h).resolve_left hv
  subst s
  exact ⟨r, by change basisMap u v (r,0) = _; simp [basisMap, planeScale]⟩

theorem det_orthogonal_through {n : ℕ} [Fact n.Prime] {x v y : Grid n} (hv : v ≠ 0)
    (h₁ : detPairing n x v = 0) (h₂ : detPairing n v y = 0) :
    detPairing n x y = 0 := by
  obtain ⟨r, rfl⟩ := det_orthogonal_line hv h₂
  rw [det_scale_right, h₁, mul_zero]

theorem det_pair_detect {n : ℕ} [Fact n.Prime] {v w x : Grid n}
    (h : detPairing n v w ≠ 0) (h₁ : detPairing n v x = 0) (h₂ : detPairing n w x = 0) :
    x = 0 := by
  let E := detBasis v w h
  obtain ⟨z,rfl⟩ := E.surjective x
  change detPairing n v (basisMap v w z) = 0 at h₁
  have h₂' : detPairing n (basisMap v w z) w = 0 := by
    rw [det_skew]
    exact neg_eq_zero.mpr h₂
  rw [det_basis_left] at h₁
  rw [det_basis_right] at h₂'
  have v0 : z.1 = 0 := (mul_eq_zero.mp h₂').resolve_left h
  have v1 : z.2 = 0 := (mul_eq_zero.mp h₁).resolve_left h
  have hz : z = 0 := Prod.ext v0 v1
  simp [hz]

end NonorthogonalSums

#print axioms NonorthogonalSums.det_pair_detect

namespace NonorthogonalSums

/-- Coordinatization only has to preserve the zero test for a move. -/
theorem cover_via_zero_equiv {G H C D : Type*}
    [AddCommGroup G] [AddCommGroup H] [AddCommGroup C] [AddCommGroup D]
    (E : G ≃+ H) (B : Pairing G C) (T : Pairing H D) (Q : Set H)
    (hZero : ∀ x y, B x y = 0 ↔ T (E x) (E y) = 0)
    (h : HasCover (directionStep B (E ⁻¹' Q)) (active B (E ⁻¹' Q))) :
    HasCover (directionStep T Q) (active T Q) := by
  have he : E '' active B (E ⁻¹' Q) = active T Q := by
    ext z
    constructor
    · rintro ⟨x,⟨q,hq,hB⟩,rfl⟩
      exact ⟨E q,hq,fun hz => hB ((hZero x q).mpr hz)⟩
    · obtain ⟨x,rfl⟩ := E.surjective z
      rintro ⟨w,hw,hT⟩
      obtain ⟨q,rfl⟩ := E.surjective w
      exact ⟨x,⟨q,hw,fun hz => hT ((hZero x q).mp hz)⟩,rfl⟩
  rw [← he]
  apply h.image E E.injective
  rintro x y ⟨q,hq,hB,rfl⟩
  exact ⟨E q,hq,fun hz => hB ((hZero x q).mpr hz),map_add E x q⟩

theorem active_eq_nonzero_of_cover {G C : Type*} [AddCommGroup G] [AddCommGroup C]
    (B : Pairing G C) (Q : Set G) (h : HasCover (directionStep B Q) {x | x ≠ 0}) :
    active B Q = {x | x ≠ 0} := by
  ext x
  constructor
  · rintro ⟨q,_,hB⟩ rfl
    exact hB (by simp)
  · intro hx
    obtain ⟨f,_,_,hStep⟩ := h
    obtain ⟨q,hq,hB,_⟩ := hStep x hx
    exact ⟨q,hq,hB⟩

def gridCRT {a b : ℕ} (cop : a.Coprime b) : Grid (a*b) ≃+ CRTGrid a b where
  toFun x :=
    (((ZMod.chineseRemainder cop x.1).1, (ZMod.chineseRemainder cop x.2).1),
      ((ZMod.chineseRemainder cop x.1).2, (ZMod.chineseRemainder cop x.2).2))
  invFun x :=
    ((ZMod.chineseRemainder cop).symm (x.1.1,x.2.1),
      (ZMod.chineseRemainder cop).symm (x.1.2,x.2.2))
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by simp [map_add, Prod.mk_add_mk]

@[simp]
theorem gridCRT_axis1 {a b : ℕ} (c : a.Coprime b) :
    gridCRT c (1,0) = ((1,0),(1,0)) := by simp [gridCRT]

@[simp]
theorem gridCRT_axis2 {a b : ℕ} (c : a.Coprime b) :
    gridCRT c (0,1) = ((0,1),(0,1)) := by simp [gridCRT]

theorem gridCRT_det {a b : ℕ} (cop : a.Coprime b) (x y : Grid (a*b)) :
    linePairing a b (gridCRT cop x) (gridCRT cop y) =
      ZMod.chineseRemainder cop (detPairing (a*b) x y) := by
  change ((ZMod.chineseRemainder cop x.1).1 * (ZMod.chineseRemainder cop y.2).1 -
      (ZMod.chineseRemainder cop x.2).1 * (ZMod.chineseRemainder cop y.1).1,
      (ZMod.chineseRemainder cop x.1).2 * (ZMod.chineseRemainder cop y.2).2 -
      (ZMod.chineseRemainder cop x.2).2 * (ZMod.chineseRemainder cop y.1).2) =
    ZMod.chineseRemainder cop (x.1*y.2 - x.2*y.1)
  rw [map_sub, map_mul, map_mul]
  rfl

section Basis
variable {a b : ℕ} [Fact a.Prime] [Fact b.Prime]

noncomputable def productBasis (u v : Grid a) (z w : Grid b)
    (h₁ : detPairing a u v ≠ 0) (h₂ : detPairing b z w ≠ 0) : CRTGrid a b ≃+ CRTGrid a b :=
  (detBasis u v h₁).prodCongr (detBasis z w h₂)

theorem productBasis_zero (u v : Grid a) (z w : Grid b)
    (h₁ : detPairing a u v ≠ 0) (h₂ : detPairing b z w ≠ 0) (x y : CRTGrid a b) :
    linePairing a b x y = 0 ↔
      linePairing a b (productBasis u v z w h₁ h₂ x) (productBasis u v z w h₁ h₂ y) = 0 := by
  change (detPairing a x.1 y.1, detPairing b x.2 y.2) = (0,0) ↔
    (detPairing a (basisMap u v x.1) (basisMap u v y.1),
      detPairing b (basisMap z w x.2) (basisMap z w y.2)) = (0,0)
  rw [det_basisMap, det_basisMap]
  simp only [Prod.ext_iff, mul_eq_zero, h₁, h₂, false_or]

/-- A direction pair independent in both factors is the coordinate pair
of a single grid over the product modulus. -/
theorem crt_independent_pair_cover [NeZero (a*b)] (cop : a.Coprime b)
    (ha : 2 < a) (hb : 2 < b) (haOdd : a % 2 = 1) (hbOdd : b % 2 = 1)
    (Q : Set (CRTGrid a b)) (hNeg : ∀ q ∈ Q, -q ∈ Q)
    {u v : CRTGrid a b} (hu : u ∈ Q) (hv : v ∈ Q)
    (h₁ : detPairing a u.1 v.1 ≠ 0) (h₂ : detPairing b u.2 v.2 ≠ 0) :
    HasCover (directionStep (linePairing a b) Q) (active (linePairing a b) Q) := by
  let E := (gridCRT cop).trans (productBasis u.1 v.1 u.2 v.2 h₁ h₂)
  have b₁ : (1,0) ∈ E ⁻¹' Q := by
    change productBasis u.1 v.1 u.2 v.2 h₁ h₂ (gridCRT cop (1,0)) ∈ Q
    rw [gridCRT_axis1]
    change (basisMap u.1 v.1 (1,0),basisMap u.2 v.2 (1,0)) ∈ Q
    simpa only [basisMap_axis1, Prod.mk.eta] using hu
  have b₂ : (0,1) ∈ E ⁻¹' Q := by
    change productBasis u.1 v.1 u.2 v.2 h₁ h₂ (gridCRT cop (0,1)) ∈ Q
    rw [gridCRT_axis2]
    change (basisMap u.1 v.1 (0,1),basisMap u.2 v.2 (0,1)) ∈ Q
    simpa only [basisMap_axis2, Prod.mk.eta] using hv
  have hh (x y : Grid (a*b)) : detPairing (a*b) x y = 0 ↔
      linePairing a b (E x) (E y) = 0 := by
    calc
      detPairing (a*b) x y = 0 ↔ ZMod.chineseRemainder cop (detPairing (a*b) x y) = 0 := by
        constructor
        · intro he
          rw [he,map_zero]
        · intro he
          exact (ZMod.chineseRemainder cop).injective (he.trans (map_zero _).symm)
      _ ↔ linePairing a b (E x) (E y) = 0 := by
        rw [← gridCRT_det]
        exact productBasis_zero u.1 v.1 u.2 v.2 h₁ h₂ (gridCRT cop x) (gridCRT cop y)
  have hN : 2 < a*b := by
    have he : a*1 ≤ a*b := Nat.mul_le_mul_left a (by omega)
    omega
  have hOdd : a*b % 2 = 1 := by simp [Nat.mul_mod,haOdd,hbOdd]
  apply cover_via_zero_equiv E (detPairing (a*b)) (linePairing a b) Q hh
  apply coordinate_dirs_cover hN hOdd (E ⁻¹' Q) b₁ b₂
  intro q hq
  change E (-q) ∈ Q
  rw [map_neg]
  exact hNeg (E q) hq

end Basis

end NonorthogonalSums

#print axioms NonorthogonalSums.crt_independent_pair_cover

namespace NonorthogonalSums

section
variable {a b : ℕ} [Fact a.Prime] [Fact b.Prime]

private theorem sign_preimage {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (E : G ≃+ H) (Q : Set H) (hNeg : ∀ q ∈ Q, -q ∈ Q) :
    ∀ q ∈ E ⁻¹' Q, -q ∈ E ⁻¹' Q := by
  intro q hq
  change E (-q) ∈ Q
  rw [map_neg]
  exact hNeg (E q) hq

private theorem separated_cover (haOdd : a % 2 = 1) (hbOdd : b % 2 = 1)
    (Q : Set (CRTGrid a b)) (hNeg : ∀ q ∈ Q, -q ∈ Q)
    (hDetect : active (detPairing a) (Prod.fst '' Q) ⊆
      active (detPairing a) (Prod.fst '' directionsOrthogonalToSecond (detPairing b) Q)) :
    HasCover (directionStep (linePairing a b) Q) (active (linePairing a b) Q) :=
  cover_two_primary_product (k := 1) (l := 1)
    (Fact.out : a.Prime) (Fact.out : b.Prime) haOdd hbOdd
    (fun x => by simpa only [pow_one] using ZModModule.char_nsmul_eq_zero a x)
    (fun x => by simpa only [pow_one] using ZModModule.char_nsmul_eq_zero b x)
    (detPairing a) (detPairing b) Q detPairing_alt detPairing_alt hNeg hDetect

private theorem second_orthogonal_cover (haOdd : a % 2 = 1) (hbOdd : b % 2 = 1)
    (Q : Set (CRTGrid a b)) (hNeg : ∀ q ∈ Q, -q ∈ Q)
    (hIso : ∀ q ∈ Q, ∀ r ∈ Q, detPairing b q.2 r.2 = 0) :
    HasCover (directionStep (linePairing a b) Q) (active (linePairing a b) Q) := by
  apply separated_cover haOdd hbOdd Q hNeg
  intro x hx
  obtain ⟨_,⟨q,hq,rfl⟩,he⟩ := hx
  exact ⟨q.1,⟨q,⟨hq,hIso q hq⟩,rfl⟩,he⟩

private def swapped (a b : ℕ) : CRTGrid b a ≃+ CRTGrid a b where
  toFun x := (x.2,x.1)
  invFun x := (x.2,x.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private theorem restore_swap (Q : Set (CRTGrid a b))
    (h : HasCover (directionStep (linePairing b a) (swapped a b ⁻¹' Q))
      (active (linePairing b a) (swapped a b ⁻¹' Q))) :
    HasCover (directionStep (linePairing a b) Q) (active (linePairing a b) Q) := by
  apply cover_via_zero_equiv (swapped a b) (linePairing b a) (linePairing a b) Q ?_ h
  intro x y
  constructor <;> intro he
  · exact Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he)
  · exact Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he)

private theorem pick_not_orthogonal {d : ℕ} [Fact d.Prime] {V : Type*}
    (Q : Set V) (F : V → Grid d) (v : Grid d) (hv : v ≠ 0)
    (h : ¬∀ x ∈ Q, ∀ y ∈ Q, detPairing d (F x) (F y) = 0) :
    ∃ q ∈ Q, detPairing d v (F q) ≠ 0 := by
  by_contra hNone
  apply h
  intro x hx y hy
  have h₁ : detPairing d v (F x) = 0 := by
    by_contra he
    exact hNone ⟨x,hx,he⟩
  have h₂ : detPairing d v (F y) = 0 := by
    by_contra he
    exact hNone ⟨y,hy,he⟩
  have h₁' : detPairing d (F x) v = 0 := by rw [det_skew, h₁, neg_zero]
  exact det_orthogonal_through hv h₁' h₂

private theorem first_line_cover [NeZero (a*b)] (cop : a.Coprime b)
    (ha : 2 < a) (hb : 2 < b) (haOdd : a % 2 = 1) (hbOdd : b % 2 = 1)
    (Q : Set (CRTGrid a b)) (hNeg : ∀ q ∈ Q, -q ∈ Q)
    (hA : ¬∀ x ∈ Q, ∀ y ∈ Q, detPairing a x.1 y.1 = 0)
    (hB : ¬∀ x ∈ Q, ∀ y ∈ Q, detPairing b x.2 y.2 = 0)
    {v : CRTGrid a b} (hv : v ∈ Q) (v₁ : v.1 ≠ 0) (v₂ : v.2 ≠ 0)
    (hLine : ∀ q ∈ Q, q.1 ≠ 0 → q.2 ≠ 0 → detPairing a v.1 q.1 = 0) :
    HasCover (directionStep (linePairing a b) Q) (active (linePairing a b) Q) := by
  obtain ⟨u,hu,hvu⟩ := pick_not_orthogonal Q Prod.fst v.1 v₁ hA
  obtain ⟨w,hw,hvw⟩ := pick_not_orthogonal Q Prod.snd v.2 v₂ hB
  have u₂ : u.2 = 0 := by
    by_contra he
    have hn : u.1 ≠ 0 := fun hz => hvu (by simp [hz])
    exact hvu (hLine u hu hn he)
  have w₂ : w.2 ≠ 0 := fun hz => hvw (by simp [hz])
  have hW : ∃ r : ZMod a, w.1 = planeScale r v.1 := by
    by_cases he : w.1 = 0
    · refine ⟨0,he.trans ?_⟩
      apply Prod.ext <;> simp [planeScale]
    · exact det_orthogonal_line v₁ (hLine w hw he w₂)
  obtain ⟨r,hr⟩ := hW
  have huv : detPairing a u.1 v.1 ≠ 0 := by
    intro h
    exact hvu (by rw [det_skew,h,neg_zero])
  let E := productBasis u.1 v.1 v.2 w.2 huv hvw
  have pu : pureAxis ∈ E ⁻¹' Q := by
    change (basisMap u.1 v.1 (1,0), basisMap v.2 w.2 0) ∈ Q
    rw [basisMap_axis1,map_zero,← u₂]
    exact hu
  have cv : coupledAxis ∈ E ⁻¹' Q := by
    change (basisMap u.1 v.1 (0,1), basisMap v.2 w.2 (1,0)) ∈ Q
    simpa only [basisMap_axis1,basisMap_axis2, Prod.mk.eta] using hv
  have cw : coupledSecond r ∈ E ⁻¹' Q := by
    change (basisMap u.1 v.1 (0,r), basisMap v.2 w.2 (0,1)) ∈ Q
    rw [basisMap_line,basisMap_axis2,← hr]
    exact hw
  have C := crt_three_directions_cover cop ha hb haOdd hbOdd
    (E ⁻¹' Q) r pu cv cw (sign_preimage E Q hNeg)
  have he := active_eq_nonzero_of_cover (linePairing a b) (E ⁻¹' Q) C
  apply cover_via_zero_equiv E (linePairing a b) (linePairing a b) Q
    (productBasis_zero u.1 v.1 v.2 w.2 huv hvw)
  rwa [he]

/-- In two planes over distinct odd prime fields, every family of signed
directions has a cover of its active set. -/
theorem crt_two_prime_planes_cover [NeZero (a*b)] (cop : a.Coprime b)
    (ha : 2 < a) (hb : 2 < b) (haOdd : a % 2 = 1) (hbOdd : b % 2 = 1)
    (Q : Set (CRTGrid a b)) (hNeg : ∀ q ∈ Q, -q ∈ Q) :
    HasCover (directionStep (linePairing a b) Q) (active (linePairing a b) Q) := by
  classical
  by_cases iB : ∀ x ∈ Q, ∀ y ∈ Q, detPairing b x.2 y.2 = 0
  · exact second_orthogonal_cover haOdd hbOdd Q hNeg iB
  let E := swapped a b
  let T := E ⁻¹' Q
  have hNegT : ∀ t ∈ T, -t ∈ T := sign_preimage E Q hNeg
  by_cases iA : ∀ x ∈ Q, ∀ y ∈ Q, detPairing a x.1 y.1 = 0
  · exact restore_swap Q (second_orthogonal_cover hbOdd haOdd T hNegT
      (fun x hx y hy => iA (E x) hx (E y) hy))
  by_cases both : ∃ x ∈ Q, ∃ y ∈ Q,
      detPairing a x.1 y.1 ≠ 0 ∧ detPairing b x.2 y.2 ≠ 0
  · obtain ⟨u,hu,v,hv,h₁,h₂⟩ := both
    exact crt_independent_pair_cover cop ha hb haOdd hbOdd Q hNeg hu hv h₁ h₂
  have opposite1 (x : CRTGrid a b) (hx : x ∈ Q) (y : CRTGrid a b) (hy : y ∈ Q)
      (h : detPairing a x.1 y.1 ≠ 0) : detPairing b x.2 y.2 = 0 := by
    by_contra h'
    exact both ⟨x,hx,y,hy,h,h'⟩
  have opposite2 (x : CRTGrid a b) (hx : x ∈ Q) (y : CRTGrid a b) (hy : y ∈ Q)
      (h : detPairing b x.2 y.2 ≠ 0) : detPairing a x.1 y.1 = 0 := by
    by_contra h'
    exact both ⟨x,hx,y,hy,h',h⟩
  by_cases mixed : ∃ x ∈ Q, x.1 ≠ 0 ∧ x.2 ≠ 0
  · obtain ⟨v,hv,v₁,v₂⟩ := mixed
    by_cases aligned : ∀ q ∈ Q, q.1 ≠ 0 → q.2 ≠ 0 → detPairing a v.1 q.1 = 0
    · exact first_line_cover cop ha hb haOdd hbOdd Q hNeg iA iB hv v₁ v₂ aligned
    push Not at aligned
    obtain ⟨w,hw,w₁,w₂,hvw⟩ := aligned
    have hvw₂ := opposite1 v hv w hw hvw
    have second (q : CRTGrid a b) (hq : q ∈ Q) (q₁ : q.1 ≠ 0) (_ : q.2 ≠ 0) :
        detPairing b v.2 q.2 = 0 := by
      by_contra he
      have he' : detPairing b w.2 q.2 ≠ 0 :=
        fun h => he (det_orthogonal_through w₂ hvw₂ h)
      exact q₁ (det_pair_detect hvw (opposite2 v hv q hq he) (opposite2 w hw q hq he'))
    have iB' : ¬∀ x ∈ T, ∀ y ∈ T, detPairing b x.1 y.1 = 0 := by
      intro h
      apply iB
      intro x hx y hy
      exact h (x.2,x.1) hx (y.2,y.1) hy
    have iA' : ¬∀ x ∈ T, ∀ y ∈ T, detPairing a x.2 y.2 = 0 := by
      intro h
      apply iA
      intro x hx y hy
      exact h (x.2,x.1) hx (y.2,y.1) hy
    let : NeZero (b*a) := ⟨by positivity⟩
    apply restore_swap Q
    apply first_line_cover cop.symm hb ha hbOdd haOdd T hNegT iB' iA'
      (v := (v.2,v.1)) hv v₂ v₁
    intro q hq h₁ h₂
    exact second (E q) hq h₂ h₁
  · apply separated_cover haOdd hbOdd Q hNeg
    intro x hx
    obtain ⟨_,⟨q,hq,rfl⟩,he⟩ := hx
    have q₁ : q.1 ≠ 0 := fun h => he (by simp [h])
    have q₂ : q.2 = 0 := by
      by_contra h
      exact mixed ⟨q,hq,q₁,h⟩
    exact ⟨q.1,⟨q,⟨hq,fun _ _ => by simp [q₂]⟩,rfl⟩,he⟩

end

end NonorthogonalSums

#print axioms NonorthogonalSums.crt_two_prime_planes_cover

namespace NonorthogonalSums

open OMA.S_mo_482432

/-- The two coordinates in the original matrix formulation. -/
def vecTwoGrid (m : ℕ) : Vec m 2 ≃+ Grid m where
  toFun x := (x 0,x 1)
  invFun x i := Fin.cases x.1 (fun _ => x.2) i
  left_inv x := by
    funext i
    fin_cases i <;> rfl
  right_inv x := rfl
  map_add' _ _ := rfl

theorem vecTwoGrid_pairing (m : ℕ) (x y : Vec m 2) :
    pairing x y = detPairing m (vecTwoGrid m x) (vecTwoGrid m y) := by
  change pairing x y = x 0*y 1 - x 1*y 0
  norm_num [pairing, Fin.sum_univ_two, sub_eq_add_neg]

/-- The MO-482432 inequality holds for arbitrary direction sets in
dimension two over a product of two distinct odd primes. -/
theorem mo_482432_two_prime_dim_two {p r : ℕ}
    (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r)
    (hpo : p % 2 = 1) (hro : r % 2 = 1)
    (P Q : Finset (Vec (p*r) 2))
    (detects : ∀ x ∈ P, ∃ q ∈ Q, pairing x q ≠ 0) :
    P.card ≤ (values P Q).ncard := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : Fact r.Prime := ⟨hr⟩
  let : NeZero (p*r) := ⟨mul_ne_zero hp.ne_zero hr.ne_zero⟩
  have hp3 : 2 < p := by have h := hp.two_le; omega
  have hr3 : 2 < r := by have h := hr.two_le; omega
  let A : Set (Vec (p*r) 2) := {x | ∃ q ∈ Q, x = q ∨ x = -q}
  have hSign : ∀ x ∈ A, -x ∈ A := by
    rintro x ⟨q,hq,h|h⟩
    · exact ⟨q,hq,Or.inr (congrArg Neg.neg h)⟩
    · exact ⟨q,hq,Or.inl ((congrArg Neg.neg h).trans (neg_neg q))⟩
  let F := gridCRT cop
  let E := F.symm.trans (vecTwoGrid (p*r)).symm
  let B := pullPairing (detPairing (p*r)) (vecTwoGrid (p*r)).toAddMonoidHom
  have B_eq (x y : Vec (p*r) 2) : B x y = pairing x y :=
    (vecTwoGrid_pairing (p*r) x y).symm
  have hNeg : ∀ x ∈ E ⁻¹' A, -x ∈ E ⁻¹' A := by
    intro x hx
    change E (-x) ∈ A
    rw [map_neg]
    exact hSign (E x) hx
  have hZero (x y : CRTGrid p r) : linePairing p r x y = 0 ↔ B (E x) (E y) = 0 := by
    have he : B (E x) (E y) =
        detPairing (p*r) (F.symm x) (F.symm y) := by
      rw [B_eq, vecTwoGrid_pairing]
      simp [E]
    have hf : linePairing p r x y =
        ZMod.chineseRemainder cop (detPairing (p*r) (F.symm x) (F.symm y)) := by
      have hv := gridCRT_det cop (F.symm x) (F.symm y)
      change linePairing p r (F (F.symm x)) (F (F.symm y)) =
        ZMod.chineseRemainder cop (detPairing (p*r) (F.symm x) (F.symm y)) at hv
      simpa only [AddEquiv.apply_symm_apply] using hv
    rw [hf,he]
    constructor
    · intro h
      exact (ZMod.chineseRemainder cop).injective (h.trans (map_zero _).symm)
    · intro h
      rw [h,map_zero]
  obtain ⟨f,_,hInj,hStep⟩ := cover_via_zero_equiv E (linePairing p r) B A hZero
    (crt_two_prime_planes_cover cop hp3 hr3 hpo hro (E ⁻¹' A) hNeg)
  have hActive (x : Vec (p*r) 2) (hx : x ∈ P) : x ∈ active B A := by
    obtain ⟨q,hq,hB⟩ := detects x hx
    exact ⟨q, ⟨q,hq,Or.inl rfl⟩, by simpa only [B_eq] using hB⟩
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn f ?_ ?_
  · intro x hx
    obtain ⟨w,⟨q,hq,h | h⟩,hB,he⟩ := hStep x (hActive x hx)
    · subst w
      exact ⟨x,hx,q,hq,by simpa only [B_eq] using hB,Or.inl he⟩
    · subst w
      refine ⟨x,hx,q,hq,?_,Or.inr ?_⟩
      · change B x (-q) ≠ 0 at hB
        rw [map_neg, neg_ne_zero] at hB
        simpa only [B_eq] using hB
      · simpa only [sub_eq_add_neg] using he
  · intro x hx y hy he
    exact hInj (hActive x hx) (hActive y hy) he

end NonorthogonalSums

#print axioms NonorthogonalSums.mo_482432_two_prime_dim_two
