import CRTTwoPrimeProof

namespace NonorthogonalSums

def signedShift {G : Type*} [AddGroup G] (u : G) (x y : G) : Prop :=
  y = x + u ∨ y = x - u

theorem cover_signed_shift_lift {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (p : G →+ H) (u : G) (S : Set H)
    (h : HasCover (signedShift (p u)) S) :
    HasCover (signedShift u) (p ⁻¹' S) := by
  classical
  obtain ⟨f,hF,hInj,hStep⟩ := h
  let g (x : G) := if f (p x) = p x + p u then x + u else x - u
  have hProj (x : G) (hx : p x ∈ S) : p (g x) = f (p x) := by
    by_cases he : f (p x) = p x + p u
    · simpa only [g,if_pos he,map_add] using he.symm
    · have hm := (hStep _ hx).resolve_left he
      simpa only [g,if_neg he,map_sub] using hm.symm
  refine ⟨g, ?_, ?_, ?_⟩
  · intro x hx
    change p x ∈ S at hx
    change p (g x) ∈ S
    rw [hProj x hx]
    exact hF hx
  · intro x hx y hy he
    have hep := congrArg p he
    rw [hProj x hx, hProj y hy] at hep
    have eqp := hInj hx hy hep
    change (if f (p x) = p x + p u then x + u else x - u) =
      (if f (p y) = p y + p u then y + u else y - u) at he
    rw [eqp] at he
    split at he
    · exact add_right_cancel he
    · exact add_right_cancel (by simpa only [sub_eq_add_neg] using he)
  · intro x _
    unfold g
    split
    · exact Or.inl rfl
    · exact Or.inr rfl

private def diagonalQuotient {a d e : ℕ} (h : d ∣ e) :
    (ZMod a × ZMod e) →+ (ZMod a × ZMod d) :=
  (AddMonoidHom.fst _ _).prod
    (((ZMod.castHom h (ZMod d)).toAddMonoidHom).comp (AddMonoidHom.snd _ _))

theorem cover_diagonal_preimage {a d e : ℕ} (hle : d ∣ e) (S : Set (ZMod a × ZMod d))
    (h : HasCover diagonalStep S) :
    HasCover diagonalStep {x : ZMod a × ZMod e | (x.1,ZMod.castHom hle (ZMod d) x.2) ∈ S} := by
  let p := diagonalQuotient (a := a) hle
  have hp : p (1,1) = (1,1) := by
    change ((1 : ZMod a), ZMod.castHom hle (ZMod d) 1) = _
    rw [map_one]
  have h' : HasCover (signedShift (p (1,1))) S := by
    rw [hp]
    exact h
  exact cover_signed_shift_lift p (1,1) S h'

private theorem axisHom_integer {K : Type*} [AddCommGroup K] (v : K) {e : ℕ}
    (hv : e • v = 0) (k : ℤ) : axisHom v hv (k : ZMod e) = k • v := by
  rw [axisHom,ZMod.lift_coe]
  rfl

private theorem axisHom_inj_order {K : Type*} [AddCommGroup K] (v : K) :
    Function.Injective (axisHom v (addOrderOf_nsmul_eq_zero v)) := by
  unfold axisHom
  rw [ZMod.lift_injective]
  intro n hn
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd n _).mpr
    (addOrderOf_dvd_iff_zsmul_eq_zero.mpr (show n • v = 0 from hn))

private theorem proj_axis_zero {K : Type*} [AddCommGroup K] (v : K) (S : AddSubgroup K)
    (e d : ℕ)
    (hd : d = addOrderOf (QuotientAddGroup.mk' S v)) (hle : d ∣ e)
    (hV : e • v = 0) (k : ZMod e) :
    QuotientAddGroup.mk' S (axisHom v hV k) = 0 ↔ ZMod.castHom hle (ZMod d) k = 0 := by
  obtain ⟨n,rfl⟩ := ZMod.intCast_surjective k
  rw [axisHom_integer,map_zsmul,map_intCast,ZMod.intCast_zmod_eq_zero_iff_dvd,hd,
    addOrderOf_dvd_iff_zsmul_eq_zero]

theorem quotient_axis_order_dvd {K : Type*} [AddCommGroup K] (v : K) (S : AddSubgroup K) :
    addOrderOf (QuotientAddGroup.mk' S v) ∣ addOrderOf v :=
  addOrderOf_dvd_of_nsmul_eq_zero (by rw [← map_nsmul,addOrderOf_nsmul_eq_zero,map_zero])

/-- A cyclic orbit that meets a subgroup can be tested on the quotient
order of its shift. The first-coordinate hole set can be arbitrary. -/
theorem cover_diagonal_subgroup_complement {a : ℕ} {K : Type*} [AddCommGroup K] [Finite K]
    (v : K) (S : AddSubgroup K) (D : Set (ZMod a))
    (hCover : HasCover (@diagonalStep a (addOrderOf (QuotientAddGroup.mk' S v)))
      {z | ¬ (z.2 = 0 ∧ z.1 ∈ D)}) :
    HasCover (signedShift ((1 : ZMod a),v)) {x : ZMod a × K | ¬ (x.2 ∈ S ∧ x.1 ∈ D)} := by
  classical
  let p := QuotientAddGroup.mk' S
  let e := addOrderOf v
  let d := addOrderOf (p v)
  have hdle : d ∣ e := quotient_axis_order_dvd v S
  let φ := axisHom v (addOrderOf_nsmul_eq_zero v)
  have hφ : Function.Injective φ := axisHom_inj_order v
  let J := K ⧸ AddSubgroup.zmultiples v
  let π := QuotientAddGroup.mk' (AddSubgroup.zmultiples v)
  let meets (j : J) : Prop := ∃ y ∈ S, π y = j
  have get_rep (j : J) : ∃ y : K, π y = j :=
    QuotientAddGroup.mk'_surjective _ j
  let rep (j : J) : K := if h : meets j then Classical.choose h
    else Classical.choose (get_rep j)
  have rep_spec (j : J) : π (rep j) = j := by
    by_cases h : meets j
    · simpa only [rep,dif_pos h] using (Classical.choose_spec h).2
    · simpa only [rep,dif_neg h] using Classical.choose_spec (get_rep j)
  have rep_mem (j : J) (h : meets j) : rep j ∈ S := by
    simpa only [rep,dif_pos h] using (Classical.choose_spec h).1
  have φ_mem (k : ZMod e) : φ k ∈ AddSubgroup.zmultiples v := by
    obtain ⟨n,rfl⟩ := ZMod.intCast_surjective k
    change axisHom v (addOrderOf_nsmul_eq_zero v) (n : ZMod e) ∈ _
    rw [axisHom_integer]
    exact AddSubgroup.zsmul_mem_zmultiples v n
  have φ_exists (z : K) (hz : z ∈ AddSubgroup.zmultiples v) : ∃ k : ZMod e, φ k = z := by
    obtain ⟨n,rfl⟩ := hz
    exact ⟨(n : ZMod e), axisHom_integer v _ n⟩
  have pi_zero (z : K) (hz : z ∈ AddSubgroup.zmultiples v) : π z = 0 := by
    apply AddMonoidHom.mem_ker.mp
    rw [QuotientAddGroup.ker_mk']
    exact hz
  have p_zero (z : K) : p z = 0 ↔ z ∈ S := by
    change z ∈ p.ker ↔ z ∈ S
    rw [QuotientAddGroup.ker_mk']
  let lift (j : J) (x : ZMod a × ZMod e) : ZMod a × K :=
    (x.1, rep j + φ x.2)
  have lift_idx (j : J) (x : ZMod a × ZMod e) : π (lift j x).2 = j := by
    change π (rep j + φ x.2) = j
    rw [map_add,rep_spec,pi_zero _ (φ_mem _),add_zero]
  let W (j : J) : Set (ZMod a × ZMod e) :=
    {x | ¬ ((lift j x).2 ∈ S ∧ x.1 ∈ D)}
  have locals (j : J) : HasCover diagonalStep (W j) := by
    by_cases hh : meets j
    · have mem (x : ZMod a × ZMod e) :
          (lift j x).2 ∈ S ↔ ZMod.castHom hdle (ZMod d) x.2 = 0 := by
        rw [← p_zero]
        change p (rep j + φ x.2) = 0 ↔ _
        rw [map_add,(p_zero _).mpr (rep_mem j hh),zero_add]
        exact proj_axis_zero v S e d rfl hdle _ x.2
      have hSets : W j =
          {x | (x.1,ZMod.castHom hdle (ZMod d) x.2) ∈
            ({z : ZMod a × ZMod d | ¬ (z.2 = 0 ∧ z.1 ∈ D)} : Set (ZMod a × ZMod d))} := by
        ext x
        simp only [W,Set.mem_ofPred_eq,mem]
      rw [hSets]
      apply cover_diagonal_preimage
      exact hCover
    · have hSets : W j = Set.univ := by
        ext x
        simp only [W,Set.mem_ofPred_eq,Set.mem_univ,iff_true]
        rintro ⟨hz,_⟩
        exact hh ⟨(lift j x).2,hz,lift_idx j x⟩
      rw [hSets]
      exact diagonal_full_cover
  let A (j : J) := lift j '' W j
  have images (j : J) : HasCover (signedShift ((1 : ZMod a),v)) (A j) := by
    apply (locals j).image (lift j)
    · intro x y h
      have hx := congrArg (fun z : ZMod a × K => z.1) h
      have hy := congrArg (fun z : ZMod a × K => z.2) h
      exact Prod.ext hx (hφ (add_left_cancel hy))
    · intro x y h
      have h1 : φ 1 = v := axisHom_one v _
      rcases h with rfl | rfl
      · left
        simp [lift,map_add,h1,add_assoc,Prod.mk_add_mk]
      · right
        simp [lift,h1,sub_eq_add_neg,add_assoc]
  have disj : Pairwise fun i j : J => Disjoint (A i) (A j) := by
    intro i j he
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,_,rfl⟩ ⟨y,_,hh⟩
    have eqp := congrArg (fun z : ZMod a × K => π z.2) hh
    rw [lift_idx,lift_idx] at eqp
    exact he eqp.symm
  have all : (⋃ j, A j) = {x : ZMod a × K | ¬ (x.2 ∈ S ∧ x.1 ∈ D)} := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,z,hz,rfl⟩ := Set.mem_iUnion.mp hx
      exact hz
    · intro hx
      let j := π x.2
      obtain ⟨z,hz,eq⟩ := (QuotientAddGroup.mk'_eq_mk' _).mp (rep_spec j)
      obtain ⟨k,hk⟩ := φ_exists z hz
      have hEq : lift j (x.1,k) = x := by
        apply Prod.ext
        · rfl
        · change rep j + φ k = x.2
          rwa [hk]
      refine Set.mem_iUnion.mpr ⟨j,(x.1,k),?_,hEq⟩
      change ¬ ((lift j (x.1,k)).2 ∈ S ∧ (x.1,k).1 ∈ D)
      rw [hEq]
      exact hx
  rw [← all]
  exact HasCover.iUnion_of_disjoint images disj

private theorem quotient_axis_order_odd {K : Type*} [AddCommGroup K]
    (v : K) (S : AddSubgroup K) (ho : addOrderOf v % 2 = 1) :
    addOrderOf (QuotientAddGroup.mk' S v) % 2 = 1 := by
  let d := addOrderOf (QuotientAddGroup.mk' S v)
  obtain ⟨k,hk⟩ := quotient_axis_order_dvd v S
  by_contra h
  change d % 2 ≠ 1 at h
  have hd0 : d % 2 = 0 := by omega
  rw [hk,Nat.mul_mod,show addOrderOf (QuotientAddGroup.mk' S v) % 2 = 0 from hd0,
    zero_mul,Nat.zero_mod] at ho
  contradiction

/-- The slot criterion is periodic on each odd cyclic orbit. -/
theorem cover_diagonal_subgroup_slots {a : ℕ} {K : Type*} [AddCommGroup K] [Finite K]
    (ha : 2 < a) (haOdd : a % 2 = 1) (v : K) (S : AddSubgroup K)
    (cop : a.Coprime (addOrderOf v)) (ho : addOrderOf v % 2 = 1) (t : ZMod a) :
    HasCover (signedShift ((1 : ZMod a),v))
      {x : ZMod a × K | ¬ (x.2 ∈ S ∧ x.1 ≠ 0 ∧
        t = slotSide (addOrderOf (QuotientAddGroup.mk' S v)) x.1)} := by
  let d := addOrderOf (QuotientAddGroup.mk' S v)
  have hdpos : 0 < d := addOrderOf_pos _
  have hcop : a.Coprime d := cop.of_dvd_right (quotient_axis_order_dvd v S)
  let : NeZero d := ⟨hdpos.ne'⟩
  let : NeZero (a*d) := ⟨mul_ne_zero (by omega) hdpos.ne'⟩
  let : Nontrivial (ZMod a) := ZMod.nontrivial_iff.mpr (by omega)
  have bNotZero : (d : ZMod a) ≠ 0 :=
    ((ZMod.isUnit_iff_coprime d a).mpr hcop.symm).ne_zero
  apply cover_diagonal_subgroup_complement v S {x | x ≠ 0 ∧ t = slotSide d x}
  change HasCover (@diagonalStep a d) {z | ¬ (z.2 = 0 ∧ z.1 ≠ 0 ∧ t = slotSide d z.1)}
  simpa only [true_and] using
    crt_row_cover hcop ha hdpos haOdd (quotient_axis_order_odd v S ho) bNotZero t (0 : ZMod d)

/-- A single first-coordinate hole per quotient orbit always leaves
an even path, with no need to split holes between two rows. -/
theorem cover_diagonal_subgroup_one_slot {a : ℕ} {K : Type*} [AddCommGroup K] [Finite K]
    (ha : 2 < a) (haOdd : a % 2 = 1) (v : K) (S : AddSubgroup K)
    (cop : a.Coprime (addOrderOf v)) (ho : addOrderOf v % 2 = 1) :
    HasCover (signedShift ((1 : ZMod a),v)) {x : ZMod a × K | ¬ (x.2 ∈ S ∧ x.1 = 0)} := by
  let d := addOrderOf (QuotientAddGroup.mk' S v)
  have hcop : a.Coprime d := cop.of_dvd_right (quotient_axis_order_dvd v S)
  have hdOdd : d % 2 = 1 := quotient_axis_order_odd v S ho
  let : NeZero (a*d) := ⟨mul_ne_zero (by omega) (addOrderOf_pos _).ne'⟩
  apply cover_diagonal_subgroup_complement v S {x | x = 0}
  let hole : ZMod a × ZMod d := ((d : ZMod a),0)
  let f (x : ZMod a × ZMod d) := x - hole
  have hSet : f '' {x : ZMod a × ZMod d | x ≠ hole} =
      {z : ZMod a × ZMod d | ¬ (z.2 = 0 ∧ z.1 = 0)} := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩ ⟨he₂,he₁⟩
      exact hx (sub_eq_zero.mp (Prod.ext he₁ he₂ : f x = 0))
    · intro hz
      refine ⟨z + hole,?_,add_sub_cancel_right _ _⟩
      intro h
      have he : z = 0 := add_right_cancel (h.trans (zero_add hole).symm)
      exact hz ⟨congrArg Prod.snd he,congrArg Prod.fst he⟩
  change HasCover (@diagonalStep a d) {z | ¬ (z.2 = 0 ∧ z.1 = 0)}
  rw [← hSet]
  apply (crt_single_slot_cover hcop haOdd hdOdd).image f
  · intro x y h
    exact sub_left_inj.mp h
  · intro x y h
    rcases h with rfl | rfl
    · left
      dsimp only [f]
      abel
    · right
      dsimp only [f]
      abel

end NonorthogonalSums

#print axioms NonorthogonalSums.cover_diagonal_subgroup_slots

namespace NonorthogonalSums

abbrev LaneGrid (a : ℕ) (K : Type*) := Grid a × K

variable {a : ℕ} {K C COut : Type*} [AddCommGroup K] [AddCommGroup C] [AddCommGroup COut]

def laneDirections (Q : Set (LaneGrid a K)) : Set K :=
  Prod.snd '' {q ∈ Q | q.1.1 = 0}

def laneAnnihilator (B : Pairing K C) (T : Set K) : AddSubgroup K where
  carrier := {y | ∀ q ∈ T, B y q = 0}
  zero_mem' := by intro q _; simp
  add_mem' := by
    intro x y hx hy q hq
    change B (x+y) q = 0
    simp [hx q hq, hy q hq]
  neg_mem' := by
    intro y hy q hq
    change B (-y) q = 0
    simp [hy q hq]

theorem mem_active_iff_not_mem_laneAnnihilator {B : Pairing K C} {T : Set K} {y : K} :
    y ∈ active B T ↔ y ∉ laneAnnihilator B T := by
  classical
  change (∃ q ∈ T, B y q ≠ 0) ↔ ¬ (∀ q ∈ T, B y q = 0)
  push Not
  rfl

theorem laneDirections_neg (Q : Set (LaneGrid a K)) (hNeg : ∀ q ∈ Q, -q ∈ Q) :
    ∀ y ∈ laneDirections Q, -y ∈ laneDirections Q := by
  rintro _ ⟨q,⟨hq,hz⟩,rfl⟩
  exact ⟨-q, ⟨hNeg q hq, by simpa using hz⟩, rfl⟩

private def laneMap (a : ℕ) (K : Type*) [AddCommGroup K] : ZMod a × K →+ LaneGrid a K where
  toFun x := ((0,x.1),x.2)
  map_zero' := rfl
  map_add' x y := by simp

private theorem lane_center_cover (P : Pairing (LaneGrid a K) COut)
    (B : Pairing K C) (Q : Set (LaneGrid a K))
    (hLane : ∀ x q, x.1.1 = 0 → q.1.1 = 0 → P x q = 0 → B x.2 q.2 = 0)
    (hCover : HasCover (directionStep B (laneDirections Q)) (active B (laneDirections Q))) :
    HasCover (directionStep P Q)
      {x : LaneGrid a K | x.1.1 = 0 ∧ x.2 ∉ laneAnnihilator B (laneDirections Q)} := by
  let E := laneMap a K
  let p := AddMonoidHom.snd (ZMod a) K
  let D := E ⁻¹' Q
  have hProj : p '' D = laneDirections Q := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨E x,⟨hx,rfl⟩,rfl⟩
    · rintro ⟨q,⟨hq,hz⟩,rfl⟩
      have he : E (q.1.2,q.2) = q := Prod.ext (Prod.ext hz.symm rfl) rfl
      exact ⟨(q.1.2,q.2),he.symm ▸ hq,rfl⟩
  have hLift : HasCover (directionStep (pullPairing B p) D) (active (pullPairing B p) D) :=
    cover_lift_pairing p (pullPairing B p) B D (fun _ _ => rfl) (hProj.symm ▸ hCover)
  have hActive (x : ZMod a × K) :
      x ∈ active (pullPairing B p) D ↔ x.2 ∉ laneAnnihilator B (laneDirections Q) := by
    rw [← mem_active_iff_not_mem_laneAnnihilator, ← hProj]
    constructor
    · rintro ⟨q,hq,he⟩
      exact ⟨p q,⟨q,hq,rfl⟩,he⟩
    · rintro ⟨_,⟨q,hq,rfl⟩,he⟩
      exact ⟨q,hq,he⟩
  have hInj : Function.Injective E := by
    intro x y he
    exact Prod.ext (congrArg (fun z : LaneGrid a K => z.1.2) he)
      (congrArg (fun z : LaneGrid a K => z.2) he)
  have hSet : E '' active (pullPairing B p) D =
      {x : LaneGrid a K | x.1.1 = 0 ∧ x.2 ∉ laneAnnihilator B (laneDirections Q)} := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨rfl,(hActive y).mp hy⟩
    · rintro ⟨h1,h2⟩
      exact ⟨(x.1.2,x.2),(hActive _).mpr h2,Prod.ext (Prod.ext h1.symm rfl) rfl⟩
  rw [← hSet]
  apply hLift.image E hInj
  rintro x y ⟨q,hq,he,rfl⟩
  exact ⟨E q,hq,fun hn => he (hLane (E x) (E q) rfl rfl hn),map_add E x q⟩

private def lanePure : LaneGrid a K := ((1,0),0)

private def laneCoupled (v : K) : LaneGrid a K := ((0,1),v)

private def laneSlots (S : AddSubgroup K) (d : ℕ) : Set (LaneGrid a K) :=
  {x | x.2 ∈ S ∧ x.1.2 ≠ 0 ∧ (x.1.1 = 0 ∨ x.1.1 = slotSide d x.1.2)}

private theorem lane_slots_cover [Nontrivial (ZMod a)]
    (P : Pairing (LaneGrid a K) COut) (hAlt : ∀ x, P x x = 0)
    (hAxis : ∀ (s : ZMod a) (y : K), s ≠ 0 → P ((0,s),y) lanePure ≠ 0)
    (S : AddSubgroup K) (d : ℕ) (Q : Set (LaneGrid a K))
    (hPure : lanePure ∈ Q) (hNeg : ∀ q ∈ Q, -q ∈ Q) :
    HasCover (directionStep P Q) (laneSlots S d) := by
  let f (x : LaneGrid a K) : LaneGrid a K :=
    ((if x.1.1 = 0 then slotSide d x.1.2 else 0,x.1.2),x.2)
  have side_ne_zero (s : ZMod a) : slotSide d s ≠ 0 := by
    unfold slotSide
    split <;> simp
  have forward (s : ZMod a) (y : K) (hs : s ≠ 0) :
      directionStep P Q ((0,s),y) ((slotSide d s,s),y) := by
    by_cases he : s = (d : ZMod a)
    · refine ⟨lanePure,hPure,?_,?_⟩
      · exact hAxis s y hs
      · simp [slotSide,he,lanePure,Prod.mk_add_mk]
    · refine ⟨-lanePure,hNeg _ hPure,?_,?_⟩
      · simpa only [map_neg,neg_ne_zero] using hAxis s y hs
      · simp [slotSide,he,lanePure,Prod.mk_add_mk]
  apply HasCover.of_involution f
  · rintro x ⟨h0,hs,hx⟩
    by_cases ht : x.1.1 = 0
    · exact ⟨h0,hs,Or.inr (if_pos ht)⟩
    · exact ⟨h0,hs,Or.inl (if_neg ht)⟩
  · rintro ⟨⟨t,s⟩,y⟩ ⟨_,_,ht⟩
    rcases ht with ht | ht
    · change t = 0 at ht
      subst t
      simp [f,side_ne_zero]
    · change t = slotSide d s at ht
      subst t
      simp [f,side_ne_zero]
  · rintro ⟨⟨t,s⟩,y⟩ ⟨_,hs,ht⟩
    rcases ht with ht | ht
    · change t = 0 at ht
      subst t
      simpa [f] using forward s y hs
    · change t = slotSide d s at ht
      subst t
      simpa [f,side_ne_zero] using directionStep_symm hAlt hNeg (forward s y hs)

private def laneRemainder (S : AddSubgroup K) (d : ℕ) : Set (LaneGrid a K) :=
  {x | x.1.1 ≠ 0 ∧ ¬ (x.2 ∈ S ∧ x.1.2 ≠ 0 ∧ x.1.1 = slotSide d x.1.2)}

private theorem lane_remainder_cover [Finite K] (P : Pairing (LaneGrid a K) COut) (S : AddSubgroup K)
    (ha : 2 < a) (haOdd : a % 2 = 1) (v : K)
    (hAxis : ∀ (t s : ZMod a) (y : K), t ≠ 0 → P ((t,s),y) (laneCoupled v) ≠ 0)
    (cop : a.Coprime (addOrderOf v)) (ho : addOrderOf v % 2 = 1)
    (Q : Set (LaneGrid a K)) (hCoupled : laneCoupled v ∈ Q)
    (hNeg : ∀ q ∈ Q, -q ∈ Q) :
    HasCover (directionStep P Q)
      (laneRemainder S (addOrderOf (QuotientAddGroup.mk' S v))) := by
  let d := addOrderOf (QuotientAddGroup.mk' S v)
  let I := {t : ZMod a // t ≠ 0}
  let e (i : I) (x : ZMod a × K) : LaneGrid a K := ((i,x.1),x.2)
  let D (i : I) : Set (ZMod a × K) :=
    {x | ¬ (x.2 ∈ S ∧ x.1 ≠ 0 ∧ i.1 = slotSide d x.1)}
  let A (i : I) := e i '' D i
  have locals (i : I) : HasCover (directionStep P Q) (A i) := by
    apply (cover_diagonal_subgroup_slots ha haOdd v S cop ho i.1).image (e i)
    · intro x y he
      exact Prod.ext (congrArg (fun z : LaneGrid a K => z.1.2) he)
        (congrArg (fun z : LaneGrid a K => z.2) he)
    · intro x y hh
      rcases hh with rfl | rfl
      · refine ⟨laneCoupled v,hCoupled,?_,?_⟩
        · exact hAxis i.1 x.1 x.2 i.2
        · simp [e,laneCoupled,Prod.mk_add_mk]
      · refine ⟨-laneCoupled v,hNeg _ hCoupled,?_,?_⟩
        · simpa only [map_neg,neg_ne_zero] using hAxis i.1 x.1 x.2 i.2
        · simp [e,laneCoupled,sub_eq_add_neg,Prod.mk_add_mk]
  have hDis : Pairwise fun i j : I => Disjoint (A i) (A j) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,_,rfl⟩ ⟨y,_,he⟩
    exact hij (Subtype.ext (congrArg (fun z : LaneGrid a K => z.1.1) he).symm)
  have hSet : (⋃ i, A i) = laneRemainder S d := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,z,hz,rfl⟩ := Set.mem_iUnion.mp hx
      exact ⟨i.2,hz⟩
    · rintro ⟨ht,hx⟩
      exact Set.mem_iUnion.mpr ⟨⟨x.1.1,ht⟩,(x.1.2,x.2),hx,rfl⟩
  rw [← hSet]
  exact HasCover.iUnion_of_disjoint locals hDis

/-- The lane cover uses the pairing only for the two selected axes and the
directions on the lane. This permits the plane value and a component of the
orthogonal complement's value to lie in the same cyclic group. -/
theorem cover_with_detecting_lane [Finite K]
    (P : Pairing (LaneGrid a K) COut) (hAlt : ∀ x, P x x = 0) (B : Pairing K C)
    (ha : 2 < a) (haOdd : a % 2 = 1) (v : K)
    (cop : a.Coprime (addOrderOf v)) (ho : addOrderOf v % 2 = 1)
    (Q : Set (LaneGrid a K)) (hPure : ((1,0),0) ∈ Q) (hCoupled : ((0,1),v) ∈ Q)
    (hNeg : ∀ q ∈ Q, -q ∈ Q)
    (hLane : ∀ x q, x.1.1 = 0 → q.1.1 = 0 → P x q = 0 → B x.2 q.2 = 0)
    (hOrigin : ∀ x q, x.1 = 0 → B x.2 q.2 = 0 → P x q = 0)
    (hPureTest : ∀ (s : ZMod a) (y : K), s ≠ 0 → P ((0,s),y) ((1,0),0) ≠ 0)
    (hCoupledTest : ∀ (t s : ZMod a) (y : K), t ≠ 0 → P ((t,s),y) ((0,1),v) ≠ 0)
    (hDetect : active B (Prod.snd '' Q) ⊆ active B (laneDirections Q))
    (hCover : HasCover (directionStep B (laneDirections Q)) (active B (laneDirections Q))) :
    HasCover (directionStep P Q) (active P Q) := by
  have : Nontrivial (ZMod a) := ZMod.nontrivial_iff.mpr (by omega)
  let S := laneAnnihilator B (laneDirections Q)
  let d := addOrderOf (QuotientAddGroup.mk' S v)
  let A : Set (LaneGrid a K) := {x | x.1.1 = 0 ∧ x.2 ∉ S}
  let T : Set (LaneGrid a K) := laneSlots S d
  let R : Set (LaneGrid a K) := laneRemainder S d
  have hAT : Disjoint A T := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨_,hn⟩ ⟨hs,_,_⟩
    exact hn hs
  have hATR : Disjoint (A ∪ T) R := by
    apply Set.disjoint_left.mpr
    rintro _ (⟨h1,_⟩ | ⟨h1,h2,h3⟩) ⟨n0,hn⟩
    · exact n0 h1
    · exact h3.elim n0 (fun he => hn ⟨h1,h2,he⟩)
  have hUnion : HasCover (directionStep P Q) ((A ∪ T) ∪ R) :=
    ((lane_center_cover P B Q hLane hCover).union
      (lane_slots_cover P hAlt hPureTest S d Q hPure hNeg) hAT).union
      (lane_remainder_cover P S ha haOdd v hCoupledTest cop ho Q hCoupled hNeg) hATR
  have hSet : ((A ∪ T) ∪ R) = active P Q := by
    ext x
    constructor
    · intro hx
      obtain ⟨f,_,_,step⟩ := hUnion
      obtain ⟨q,hq,hq0,_⟩ := step x hx
      exact ⟨q,hq,hq0⟩
    · intro hx
      by_cases ht : x.1.1 = 0
      · by_cases hs : x.2 ∈ S
        · have hn : x.1.2 ≠ 0 := by
            intro hz
            obtain ⟨q,hq,hPair⟩ := hx
            have fst_zero : x.1 = 0 := Prod.ext ht hz
            have hTwo : x.2 ∈ active B (Prod.snd '' Q) := by
              refine ⟨q.2,⟨q,hq,rfl⟩,?_⟩
              intro h0
              exact hPair (hOrigin x q fst_zero h0)
            exact (mem_active_iff_not_mem_laneAnnihilator.mp (hDetect hTwo)) hs
          exact Or.inl (Or.inr ⟨hs,hn,Or.inl ht⟩)
        · exact Or.inl (Or.inl ⟨ht,hs⟩)
      · by_cases hh : x.2 ∈ S ∧ x.1.2 ≠ 0 ∧ x.1.1 = slotSide d x.1.2
        · exact Or.inl (Or.inr ⟨hh.1,hh.2.1,Or.inr hh.2.2⟩)
        · exact Or.inr ⟨ht,hh⟩
  rw [← hSet]
  exact hUnion

/-- A pure axis and a coupled transverse direction suffice whenever the directions
along the center detect all activity of the second factor and admit a cover there. -/
theorem cover_plane_with_detecting_lane [Finite K]
    (B : Pairing K C) (hAlt : ∀ x, B x x = 0)
    (ha : 2 < a) (haOdd : a % 2 = 1) (v : K)
    (cop : a.Coprime (addOrderOf v)) (ho : addOrderOf v % 2 = 1)
    (Q : Set (LaneGrid a K)) (hPure : ((1,0),0) ∈ Q) (hCoupled : ((0,1),v) ∈ Q)
    (hNeg : ∀ q ∈ Q, -q ∈ Q)
    (hDetect : active B (Prod.snd '' Q) ⊆ active B (laneDirections Q))
    (hCover : HasCover (directionStep B (laneDirections Q)) (active B (laneDirections Q))) :
    HasCover (directionStep (productPairing (detPairing a) B) Q)
      (active (productPairing (detPairing a) B) Q) := by
  let P := productPairing (detPairing a) B
  apply cover_with_detecting_lane P (fun x => Prod.ext (detPairing_alt x.1) (hAlt x.2))
    B ha haOdd v cop ho Q hPure hCoupled hNeg ?_ ?_ ?_ ?_ hDetect hCover
  · exact fun _ _ _ _ h => congrArg Prod.snd h
  · intro x q hx h
    simp [P,hx,h]
  · intro s y hs hn
    exact hs (by simpa [P] using congrArg Prod.fst hn)
  · intro t s y ht hn
    exact ht (by simpa [P] using congrArg Prod.fst hn)

/-- Cyclic primary pairings among the lane directions supply its cover,
regardless of the pairings among directions off the lane. -/
theorem cover_plane_with_primary_lane [Finite K] [Finite C] [IsAddCyclic C]
    (B : Pairing K C) (hAlt : ∀ x, B x x = 0)
    (ha : 2 < a) (haOdd : a % 2 = 1) (v : K)
    (cop : a.Coprime (addOrderOf v)) (ho : addOrderOf v % 2 = 1)
    (Q : Set (LaneGrid a K)) (hPure : ((1,0),0) ∈ Q) (hCoupled : ((0,1),v) ∈ Q)
    (hNeg : ∀ q ∈ Q, -q ∈ Q)
    (hDetect : active B (Prod.snd '' Q) ⊆ active B (laneDirections Q))
    {p k : ℕ} (hp : p.Prime) (hpOdd : p % 2 = 1)
    (hAnn : ∀ q ∈ laneDirections Q, ∀ r ∈ laneDirections Q, p ^ k • B q r = 0) :
    HasCover (directionStep (productPairing (detPairing a) B) Q)
      (active (productPairing (detPairing a) B) Q) :=
  cover_plane_with_detecting_lane B hAlt ha haOdd v cop ho Q hPure hCoupled hNeg hDetect
    (primary_direction_cover hp hpOdd B hAlt (laneDirections Q) (laneDirections_neg Q hNeg) hAnn)

end NonorthogonalSums

#print axioms NonorthogonalSums.cover_with_detecting_lane
#print axioms NonorthogonalSums.cover_plane_with_detecting_lane
#print axioms NonorthogonalSums.cover_plane_with_primary_lane
