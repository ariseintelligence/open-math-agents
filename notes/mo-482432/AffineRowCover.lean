import CRTLaneProof

namespace NonorthogonalSums

variable {F V K : Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup K]

def affineShiftPoint (w b : V) (x : F × K) : V × K := (b + x.1 • w,x.2)

/-- Decomposition into parallel lines along a shift. A linear coordinate
nonzero on the shift gives each line a unique origin. -/
theorem cover_shift_of_linear_slices (a : V →ₗ[F] F) (w : V) (ha : a w ≠ 0)
    (v : K) (S : Set (V × K))
    (hLocal : ∀ b : a.ker,
      HasCover (signedShift ((1 : F),v)) (affineShiftPoint (F := F) (K := K) w b.1 ⁻¹' S)) :
    HasCover (signedShift (w,v)) S := by
  classical
  let e (b : a.ker) : F × K → V × K := affineShiftPoint (F := F) (K := K) w b.1
  let A (b : a.ker) := e b '' (e b ⁻¹' S)
  let index (x : V) := x - (a x / a w) • w
  have hEval (b : a.ker) (x : F × K) : a (e b x).1 = x.1 * a w := by
    change a (b.1 + x.1 • w) = _
    rw [map_add,LinearMap.mem_ker.mp b.2,map_smul,zero_add,smul_eq_mul]
  have hIdx (b : a.ker) (x : F × K) : index (e b x).1 = b.1 := by
    change b.1 + x.1 • w - (a (e b x).1 / a w) • w = b.1
    rw [hEval,mul_div_cancel_right₀ _ ha,add_sub_cancel_right]
  have covers (b : a.ker) : HasCover (signedShift (w,v)) (A b) := by
    apply (hLocal b).image (e b)
    · intro x y h
      have he := congrArg (fun z : V × K => a z.1) h
      rw [hEval,hEval] at he
      exact Prod.ext (mul_right_cancel₀ ha he) (congrArg (fun z : V × K => z.2) h)
    · intro x y h
      rcases h with rfl | rfl
      · left
        simp [e,affineShiftPoint,Prod.mk_add_mk,add_smul,add_assoc]
      · right
        simp [e,affineShiftPoint,Prod.mk_add_mk,sub_eq_add_neg,add_smul,add_assoc]
  have hDis : Pairwise fun i j : a.ker => Disjoint (A i) (A j) := by
    intro i j h
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,_,rfl⟩ ⟨y,_,he⟩
    have hE := congrArg (fun z : V × K => index z.1) he
    rw [hIdx,hIdx] at hE
    exact h (Subtype.ext hE.symm)
  have hSet : (⋃ b, A b) = S := by
    ext z
    constructor
    · intro hz
      obtain ⟨b,x,hx,rfl⟩ := Set.mem_iUnion.mp hz
      exact hx
    · intro hz
      let k := a z.1 / a w
      have hk : k * a w = a z.1 := div_mul_cancel₀ _ ha
      let b : a.ker := ⟨z.1 - k • w, by
        apply LinearMap.mem_ker.mpr
        rw [map_sub,map_smul,smul_eq_mul,hk,sub_self]⟩
      have he : e b (k,z.2) = z := by
        apply Prod.ext
        · change z.1 - k • w + k • w = z.1
          exact sub_add_cancel _ _
        · rfl
      exact Set.mem_iUnion.mpr ⟨b,(k,z.2),he.symm ▸ hz,he⟩
  rw [← hSet]
  exact HasCover.iUnion_of_disjoint covers hDis

theorem cover_full_signed_shift {G : Type*} [AddCommGroup G] (w : G) :
    HasCover (signedShift w) Set.univ :=
  ⟨fun x => x + w,fun _ _ => Set.mem_univ _,fun _ _ _ _ h => add_right_cancel h,
    fun _ _ => Or.inl rfl⟩

/-- A nonzero slot coordinate behaves like the one-dimensional cyclic
construction when the remaining tests are constant along the line. -/
theorem cover_shift_linear_slots {p : ℕ} [Fact p.Prime] [Module (ZMod p) V] [Finite K]
    (hp : 2 < p) (hpo : p % 2 = 1) (a : V →ₗ[ZMod p] ZMod p) (w : V) (ha : a w ≠ 0)
    (v : K) (S : AddSubgroup K) (cop : p.Coprime (addOrderOf v)) (hvo : addOrderOf v % 2 = 1)
    (eligible : V → Prop) (hStay : ∀ b (c : ZMod p), eligible (b + c • w) ↔ eligible b)
    (t : ZMod p) :
    HasCover (signedShift (w,v)) {x : V × K | ¬ (x.2 ∈ S ∧ eligible x.1 ∧ a x.1 ≠ 0 ∧
      t = slotSide (addOrderOf (QuotientAddGroup.mk' S v)) (a x.1 / a w))} := by
  let d := addOrderOf (QuotientAddGroup.mk' S v)
  apply cover_shift_of_linear_slices a w ha v
  intro b
  have hEval (x : ZMod p × K) : a (affineShiftPoint (F := ZMod p) (K := K) w b.1 x).1 = x.1 * a w := by
    change a (b.1 + x.1 • w) = _
    rw [map_add,LinearMap.mem_ker.mp b.2,map_smul,zero_add,smul_eq_mul]
  by_cases hb : eligible b.1
  · have hSet : affineShiftPoint (F := ZMod p) (K := K) w b.1 ⁻¹'
        {x : V × K | ¬ (x.2 ∈ S ∧ eligible x.1 ∧ a x.1 ≠ 0 ∧ t = slotSide d (a x.1 / a w))} =
        {z : ZMod p × K | ¬ (z.2 ∈ S ∧ z.1 ≠ 0 ∧ t = slotSide d z.1)} := by
      ext x
      change ¬ (x.2 ∈ S ∧ eligible (b.1 + x.1 • w) ∧ a (affineShiftPoint (F := ZMod p) (K := K) w b.1 x).1 ≠ 0 ∧
        t = slotSide d (a (affineShiftPoint (F := ZMod p) (K := K) w b.1 x).1 / a w)) ↔ _
      rw [hStay,hEval,mul_div_cancel_right₀ _ ha]
      simp [hb,mul_eq_zero,ha]
    rw [hSet]
    exact cover_diagonal_subgroup_slots hp hpo v S cop hvo t
  · have hSet : affineShiftPoint (F := ZMod p) (K := K) w b.1 ⁻¹'
        {x : V × K | ¬ (x.2 ∈ S ∧ eligible x.1 ∧ a x.1 ≠ 0 ∧ t = slotSide d (a x.1 / a w))} =
        Set.univ := by
      ext x
      change ¬ (_ ∧ eligible (b.1 + x.1 • w) ∧ _ ∧ _) ↔ True
      simp [hStay,hb]
    rw [hSet]
    exact cover_full_signed_shift _

/-- An affine line meeting the eligible hyperplane has a single
first-coordinate hole on each relevant cyclic orbit. -/
theorem cover_shift_single_linear_slot {p : ℕ} [Fact p.Prime] [Module (ZMod p) V] [Finite K]
    (hp : 2 < p) (hpo : p % 2 = 1) (a : V →ₗ[ZMod p] ZMod p) (w : V) (ha : a w ≠ 0)
    (v : K) (S : AddSubgroup K) (cop : p.Coprime (addOrderOf v)) (hvo : addOrderOf v % 2 = 1)
    (eligible : V → Prop) :
    HasCover (signedShift (w,v)) {x : V × K | ¬ (x.2 ∈ S ∧ a x.1 = 0 ∧ eligible x.1)} := by
  apply cover_shift_of_linear_slices a w ha v
  intro b
  have hEval (x : ZMod p × K) : a (affineShiftPoint (F := ZMod p) (K := K) w b.1 x).1 = x.1 * a w := by
    change a (b.1 + x.1 • w) = _
    rw [map_add,LinearMap.mem_ker.mp b.2,map_smul,zero_add,smul_eq_mul]
  by_cases hb : eligible b.1
  · have hSet : affineShiftPoint (F := ZMod p) (K := K) w b.1 ⁻¹'
        {x : V × K | ¬ (x.2 ∈ S ∧ a x.1 = 0 ∧ eligible x.1)} =
        {z : ZMod p × K | ¬ (z.2 ∈ S ∧ z.1 = 0)} := by
      ext x
      change ¬ (x.2 ∈ S ∧ a (affineShiftPoint (F := ZMod p) (K := K) w b.1 x).1 = 0 ∧ eligible (b.1 + x.1 • w)) ↔ _
      rw [hEval]
      by_cases h : x.1 = 0 <;> simp [h,hb,mul_eq_zero,ha]
    rw [hSet]
    exact cover_diagonal_subgroup_one_slot hp hpo v S cop hvo
  · have hSet : affineShiftPoint (F := ZMod p) (K := K) w b.1 ⁻¹'
        {x : V × K | ¬ (x.2 ∈ S ∧ a x.1 = 0 ∧ eligible x.1)} = Set.univ := by
      ext x
      change ¬ (x.2 ∈ S ∧ a (affineShiftPoint (F := ZMod p) (K := K) w b.1 x).1 = 0 ∧ eligible (b.1 + x.1 • w)) ↔ True
      rw [hEval]
      by_cases h : x.1 = 0 <;> simp [h,hb,mul_eq_zero,ha]
    rw [hSet]
    exact cover_full_signed_shift _

end NonorthogonalSums

#print axioms NonorthogonalSums.cover_shift_of_linear_slices
#print axioms NonorthogonalSums.cover_shift_linear_slots
#print axioms NonorthogonalSums.cover_shift_single_linear_slot