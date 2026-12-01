import OrthogonalCovers

namespace NonorthogonalSums

variable {G C : Type*} [AddCommGroup G] [AddCommGroup C]

/-- Three signed directions have a cover whenever one pairing is nonzero
and its order is divisible by the orders of the other two pairings. -/
theorem cover_signedTriple_dominating_pair [Finite G] [Finite C] [IsAddCyclic C]
    (hOdd : ∀ c : C, addOrderOf c % 2 = 1)
    (B : Pairing G C) (hAlt : ∀ x, B x x = 0) (u v w : G)
    (huv : B u v ≠ 0)
    (hwu : addOrderOf (B u v) • B w u = 0)
    (hwv : addOrderOf (B u v) • B w v = 0) :
    HasCover (directionStep B (signedTriple u v w)) (active B (signedTriple u v w)) := by
  classical
  let c := B u v
  let d := addOrderOf c
  have hd0 : 0 < d := addOrderOf_pos c
  have hdOdd : d % 2 = 1 := hOdd c
  have hd1 : d ≠ 1 := fun h => huv (AddMonoid.addOrderOf_eq_one_iff.mp h)
  have hd : 2 < d := by omega
  let : NeZero d := ⟨hd0.ne'⟩
  obtain ⟨φ,hφ,hφ1,hRange⟩ := cyclic_axis_range c hd0
  let D := φ.range
  let W := axisDomain B D u v
  let Q := signedTriple u v w
  have hc : c ∈ D := (hRange c).mpr (addOrderOf_nsmul_eq_zero c)
  have hu : u ∈ W := (axisDomain_mem B D u v u).mpr ⟨by rw [hAlt]; exact D.zero_mem,hc⟩
  have hv : v ∈ W := (axisDomain_mem B D u v v).mpr ⟨by rw [pairing_skew B hAlt v u]; exact D.neg_mem hc,
    by rw [hAlt]; exact D.zero_mem⟩
  have hw : w ∈ W := ⟨(hRange _).mpr hwu,(hRange _).mpr hwv⟩
  have hQ : Q ⊆ W := by
    rintro q (((he | rfl | rfl) | rfl | rfl) | rfl | rfl)
    · exact False.elim he
    · exact hw
    · exact W.neg_mem hw
    · exact hv
    · exact W.neg_mem hv
    · exact hu
    · exact W.neg_mem hu
  apply axisDomain_extend B D u v Q (Or.inr (Or.inl rfl)) (Or.inl (Or.inr (Or.inl rfl))) hQ
  let U : W := ⟨u,hu⟩
  let V : W := ⟨v,hv⟩
  let Z : W := ⟨w,hw⟩
  let P := pullPairing B W.subtype
  have hPre : Subtype.val ⁻¹' Q = signedTriple U V Z := by
    change W.subtype ⁻¹' signedTriple (W.subtype U) (W.subtype V) (W.subtype Z) = _
    simp only [signedTriple,preimage_adjoinSigned W.subtype Subtype.val_injective,Set.preimage_empty]
  change HasCover (directionStep P (Subtype.val ⁻¹' Q)) (active P (Subtype.val ⁻¹' Q))
  rw [hPre]
  have hPAlt (x : W) : P x x = 0 := hAlt x.1
  let π := QuotientAddGroup.mk' P.ker
  let A := radicalPairing P hPAlt
  have hAAlt : ∀ x, A x x = 0 := radicalPairing_alt P hPAlt
  have hR₁ (x : W) : P x U ∈ D := x.2.1
  have hR₂ (x : W) : P x V ∈ D := x.2.2
  have kill (z : W) (hz : ∀ x, P x z ∈ D) : d • π z = 0 := by
    rw [← map_nsmul]
    apply AddMonoidHom.mem_ker.mp
    rw [QuotientAddGroup.ker_mk']
    apply AddMonoidHom.mem_ker.mpr
    ext x
    change (P.flip x) (d • z) = 0
    rw [map_nsmul,AddMonoidHom.flip_apply,pairing_skew P hPAlt z x,smul_neg,
      (hRange _).mp (hz x),neg_zero]
  have hAxis₁ (x : W ⧸ P.ker) : A x (π U) ∈ D := by
    obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective P.ker x
    exact hR₁ y
  have hAxis₂ (x : W ⧸ P.ker) : A x (π V) ∈ D := by
    obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective P.ker x
    exact hR₂ y
  apply cover_lift_pairing π P A (signedTriple U V Z) (fun _ _ => rfl)
  rw [image_signedTriple]
  obtain ⟨H,e,e₁,e₂,hCoord⟩ := plane_split A hAAlt φ hφ _ _
    (kill U hR₁) (kill V hR₂) hφ1.symm hAxis₁ hAxis₂
  exact cover_signedTriple_from_plane hd hdOdd A hAAlt (π U) (π V) (π Z) φ hφ H e e₁ e₂ hCoord

open OMA.S_mo_482432

set_option maxHeartbeats 800000 in
/-- The original inequality for three directions over any odd modulus
when the other two pairing orders divide the order of the chosen pair. -/
theorem mo_482432_three_of_dominating_pair {m n : ℕ} (hm : 2 < m) (ho : m % 2 = 1)
    (P : Finset (Vec m n)) (u v w : Vec m n) (Q : Finset (Vec m n)) (hQ : Q = {u,v,w})
    (huv : pairing u v ≠ 0)
    (hwu : addOrderOf (pairing u v) • pairing w u = 0)
    (hwv : addOrderOf (pairing u v) • pairing w v = 0)
    (detects : ∀ x ∈ P, ∃ q ∈ Q, pairing x q ≠ 0) : P.card ≤ (values P Q).ncard := by
  let : NeZero m := ⟨by omega⟩
  apply matrix_values_bound_of_cover P Q (signedTriple u v w) ?_
    (cover_signedTriple_dominating_pair (zmod_addOrder_odd ho)
      matrixPairing matrixPairing_alt u v w huv hwu hwv) detects
  intro q
  rw [hQ]
  exact mem_signedTriple_iff

set_option maxHeartbeats 800000 in
/-- The original statement is reduced by a test that uses only pairings
incident to the candidate axes. -/
theorem mo_482432_from_axis_pair_cores {m n : ℕ} (hm : 2 < m) (ho : m % 2 = 1)
    (hCore : ∀ (A : Type) [AddCommGroup A] [Finite A],
      ∀ (B : Pairing A (ZMod m)), (∀ x, B x x = 0) →
      ∀ (T : Set A), (∀ q ∈ T, -q ∈ T) → IsAxisPairCore B T →
        HasCover (directionStep B T) (active B T))
    (P Q : Finset (Vec m n))
    (detects : ∀ x ∈ P, ∃ q ∈ Q, pairing x q ≠ 0) : P.card ≤ (values P Q).ncard := by
  let : NeZero m := ⟨by omega⟩
  let T : Set (Vec m n) := {q | ∃ z ∈ Q, q = z ∨ q = -z}
  have hNeg : ∀ q ∈ T, -q ∈ T := by
    rintro q ⟨z,hz,e | e⟩
    · exact ⟨z,hz,Or.inr (congrArg Neg.neg e)⟩
    · exact ⟨z,hz,Or.inl ((congrArg Neg.neg e).trans (neg_neg z))⟩
  exact matrix_values_bound_of_cover P Q T (fun _ => Iff.rfl)
    (cover_of_axis_pair_cores (zmod_addOrder_odd ho) hCore
      (Vec m n) matrixPairing matrixPairing_alt T hNeg) detects

end NonorthogonalSums

#print axioms NonorthogonalSums.cover_signedTriple_dominating_pair
#print axioms NonorthogonalSums.mo_482432_three_of_dominating_pair
#print axioms NonorthogonalSums.mo_482432_from_axis_pair_cores