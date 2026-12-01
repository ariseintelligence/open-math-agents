import PrimePowerProof

namespace NonorthogonalSums

universe u

private theorem smaller_orthogonal_complement {d : ℕ} (hd : 2 < d) [NeZero d]
    {G H : Type u} [AddCommGroup G] [AddCommGroup H] [Finite G] [Finite H]
    (e : (Grid d × H) ≃+ G) : Nat.card H < Nat.card G := by
  classical
  let : Fintype H := Fintype.ofFinite H
  have : Nontrivial (ZMod d) := ZMod.nontrivial_iff.mpr (by omega)
  let inc (x : H) : Grid d × H := (0,x)
  have hx : (((1,0),0) : Grid d × H) ∉ Set.range inc := by
    rintro ⟨y,he⟩
    exact zero_ne_one (congrArg (fun z : Grid d × H => z.1.1) he)
  have hLt := Fintype.card_lt_of_injective_of_notMem inc
    (fun _ _ he => congrArg Prod.snd he) hx
  simpa only [← Nat.card_eq_fintype_card, Nat.card_congr e.toEquiv] using hLt

private theorem smaller_radical_quotient {G : Type u} [AddCommGroup G] [Finite G]
    (S : AddSubgroup G) {x : G} (hx : x ∈ S) (hx0 : x ≠ 0) :
    Nat.card (G ⧸ S) < Nat.card G := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let : Fintype (G ⧸ S) := Fintype.ofFinite (G ⧸ S)
  let π := QuotientAddGroup.mk' S
  have hs : Function.Surjective π := QuotientAddGroup.mk'_surjective S
  have hn : ¬ Function.Injective π := by
    intro h
    apply hx0
    apply h
    rw [map_zero]
    apply AddMonoidHom.mem_ker.mp
    rw [QuotientAddGroup.ker_mk']
    exact hx
  simpa only [Nat.card_eq_fintype_card] using
    Fintype.card_lt_of_surjective_not_injective π hs hn

variable {G C : Type*} [AddCommGroup G] [AddCommGroup C]

/-- A nonzero pairing dominates the direction pairings if its cyclic subgroup
contains every pairing between the permitted directions. -/
def HasDominatingPair (B : Pairing G C) (Q : Set G) : Prop :=
  ∃ s ∈ Q, ∃ t ∈ Q, B s t ≠ 0 ∧
    ∀ q ∈ Q, ∀ r ∈ Q, addOrderOf (B s t) • B q r = 0

/-- Core instances are nondegenerate and have nonzero direction pairings,
but no one direction pairing generates the subgroup they all generate. -/
def IsMixedPairingCore (B : Pairing G C) (Q : Set G) : Prop :=
  (∀ x ∈ B.ker, x = 0) ∧
    (∃ q ∈ Q, ∃ r ∈ Q, B q r ≠ 0) ∧ ¬ HasDominatingPair B Q

/-- In an odd cyclic value group, it suffices to cover the nondegenerate
instances whose direction pairings have no greatest order under divisibility.
A largest-order pairing gives a plane split, after restricting the group
on which the two pairing coordinates land in its cyclic subgroup. -/
theorem cover_of_mixed_pairing_core {C : Type*}
    [AddCommGroup C] [Finite C] [IsAddCyclic C] (hOdd : ∀ c : C, addOrderOf c % 2 = 1)
    (hCore : ∀ (G : Type u) [AddCommGroup G] [Finite G],
      ∀ (B : Pairing G C), (∀ x, B x x = 0) →
      ∀ (Q : Set G), (∀ q ∈ Q, -q ∈ Q) → IsMixedPairingCore B Q →
        HasCover (directionStep B Q) (active B Q))
    (G : Type u) [AddCommGroup G] [Finite G]
    (B : Pairing G C) (hAlt : ∀ x, B x x = 0)
    (Q : Set G) (hNeg : ∀ q ∈ Q, -q ∈ Q) :
    HasCover (directionStep B Q) (active B Q) := by
  classical
  have claim : ∀ n : ℕ, ∀ (V : Type u) [AddCommGroup V] [Finite V], Nat.card V = n →
      ∀ (A : Pairing V C), (∀ x, A x x = 0) →
      ∀ (S : Set V), (∀ q ∈ S, -q ∈ S) → HasCover (directionStep A S) (active A S) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro V _ _ hCard A alt S sign
      let : Fintype V := Fintype.ofFinite V
      by_cases hOrth : ∀ q ∈ S, ∀ r ∈ S, A q r = 0
      · exact isotropic_cover A S hOrth
      by_cases hasRad : ∃ x ∈ A.ker, x ≠ 0
      · obtain ⟨x,hx,hx0⟩ := hasRad
        let π := QuotientAddGroup.mk' A.ker
        let D := radicalPairing A alt
        have hSmall : Nat.card (V ⧸ A.ker) < n := hCard ▸ smaller_radical_quotient A.ker hx hx0
        have hSign' : ∀ z ∈ π '' S, -z ∈ π '' S := by
          rintro _ ⟨z,hz,rfl⟩
          exact ⟨-z,sign z hz,map_neg π z⟩
        exact cover_lift_pairing π A D S (fun _ _ => rfl)
          (ih _ hSmall _ rfl D (radicalPairing_alt A alt) (π '' S) hSign')
      have rad_zero (x : V) (hx : x ∈ A.ker) : x = 0 := by
        by_contra he
        exact hasRad ⟨x,hx,he⟩
      by_cases hDom : HasDominatingPair A S
      · obtain ⟨s,hs,t,ht,hst,hAll⟩ := hDom
        let c := A s t
        let d := addOrderOf c
        have d0 : 0 < d := addOrderOf_pos c
        have dOdd : d % 2 = 1 := hOdd c
        have h1 : d ≠ 1 := fun h => hst (AddMonoid.addOrderOf_eq_one_iff.mp h)
        have hd : 2 < d := by omega
        let : NeZero d := ⟨d0.ne'⟩
        obtain ⟨φ,hφ,hφ1,hRange⟩ := cyclic_axis_range c d0
        let D := φ.range
        let W := axisDomain A D s t
        have hSub : S ⊆ W := fun q hq =>
          ⟨(hRange _).mpr (hAll q hq s hs),(hRange _).mpr (hAll q hq t ht)⟩
        by_cases hOutside : ∃ x : V, x ∉ W
        · let : Fintype W := Fintype.ofFinite W
          obtain ⟨x,hx⟩ := hOutside
          have hNo : x ∉ Set.range (fun z : W => z.1) := by
            rintro ⟨z,rfl⟩
            exact hx z.2
          have hSize : Nat.card W < n := by
            have hLt := Fintype.card_lt_of_injective_of_notMem
              (fun z : W => z.1) Subtype.val_injective hNo
            simpa only [← Nat.card_eq_fintype_card,hCard] using hLt
          apply axisDomain_extend A D s t S hs ht hSub
          exact ih _ hSize W rfl (pullPairing A W.subtype) (fun x => alt x.1)
            (Subtype.val ⁻¹' S) (fun x hx => sign x.1 hx)
        have hW (x : V) : x ∈ W := by
          by_contra h
          exact hOutside ⟨x,h⟩
        have kills (z : V) (hz : ∀ x, A x z ∈ D) : d • z = 0 := by
          apply rad_zero
          apply AddMonoidHom.mem_ker.mpr
          ext x
          change (A.flip x) (d • z) = 0
          rw [map_nsmul,AddMonoidHom.flip_apply,pairing_skew A alt z x,smul_neg,
            (hRange _).mp (hz x),neg_zero]
        have hsRange (x : V) : A x s ∈ D := (hW x).1
        have htRange (x : V) : A x t ∈ D := (hW x).2
        obtain ⟨H,e,e₁,e₂,hCoords⟩ := plane_split A alt φ hφ s t
          (kills s hsRange) (kills t htRange) hφ1.symm hsRange htRange
        let : Fintype H := Fintype.ofFinite H
        let L : Set (Grid d × H) := e ⁻¹' S
        have Lneg (x : Grid d × H) (hx : x ∈ L) : -x ∈ L := by
          change e (-x) ∈ S
          rw [map_neg]
          exact sign (e x) hx
        have Hneg : ∀ x ∈ Prod.snd '' L, -x ∈ Prod.snd '' L := by
          rintro _ ⟨x,hx,rfl⟩
          exact ⟨-x,Lneg x hx,rfl⟩
        have hSmall : Nat.card H < n := hCard ▸ smaller_orthogonal_complement hd e
        let HA := pullPairing A H.subtype
        have haAlt (x : H) : HA x x = 0 := alt x.1
        have h₁ : ((1,0),0) ∈ L := by
          change e ((1,0),0) ∈ S
          rwa [e₁]
        have h₂ : ((0,1),0) ∈ L := by
          change e ((0,1),0) ∈ S
          rwa [e₂]
        exact cover_via_addEquiv e A (splitPairing φ HA) S hCoords
          (split_pairing_cover hd dOdd φ hφ HA haAlt L Lneg h₁ h₂
            (ih _ hSmall H rfl HA haAlt (Prod.snd '' L) Hneg))
      push Not at hOrth
      exact hCore V A alt S sign ⟨rad_zero,hOrth,hDom⟩
  exact claim (Nat.card G) G rfl B hAlt Q hNeg

private theorem zmod_addOrder_odd {m : ℕ} [NeZero m] (hm : m % 2 = 1) (c : ZMod m) :
    addOrderOf c % 2 = 1 := by
  have hDiv : addOrderOf c ∣ m :=
    addOrderOf_dvd_of_nsmul_eq_zero (ZModModule.char_nsmul_eq_zero m c)
  obtain ⟨k,hk⟩ := hDiv
  by_contra h
  have he : addOrderOf c % 2 = 0 := by omega
  rw [hk,Nat.mul_mod,he,zero_mul,Nat.zero_mod] at hm
  contradiction

open OMA.S_mo_482432

set_option maxHeartbeats 800000 in
/-- The original inequality at an odd modulus follows from the smaller
class of mixed core cover problems at the same modulus. -/
theorem mo_482432_from_mixed_pairing_cores {m n : ℕ} (hm : 2 < m) (ho : m % 2 = 1)
    (hCore : ∀ (G : Type) [AddCommGroup G] [Finite G],
      ∀ (B : Pairing G (ZMod m)), (∀ x, B x x = 0) →
      ∀ (A : Set G), (∀ q ∈ A, -q ∈ A) → IsMixedPairingCore B A →
        HasCover (directionStep B A) (active B A))
    (P Q : Finset (Vec m n)) (detects : ∀ x ∈ P, ∃ q ∈ Q, pairing x q ≠ 0) :
    P.card ≤ (values P Q).ncard := by
  classical
  let : NeZero m := ⟨by omega⟩
  let B : Pairing (Vec m n) (ZMod m) := matrixPairing
  let A : Set (Vec m n) := {r | ∃ q ∈ Q, r = q ∨ r = -q}
  have hNeg : ∀ q ∈ A, -q ∈ A := by
    rintro r ⟨q,hq,h | h⟩
    · exact ⟨q,hq,Or.inr (congrArg Neg.neg h)⟩
    · exact ⟨q,hq,Or.inl ((congrArg Neg.neg h).trans (neg_neg q))⟩
  obtain ⟨f,_,hInj,hStep⟩ := cover_of_mixed_pairing_core (zmod_addOrder_odd ho) hCore
    (Vec m n) B matrixPairing_alt A hNeg
  have hActive (x : Vec m n) (hx : x ∈ P) : x ∈ active B A := by
    obtain ⟨q,hq,hB⟩ := detects x hx
    exact ⟨q,⟨q,hq,Or.inl rfl⟩,hB⟩
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn f ?_ ?_
  · intro x hx
    obtain ⟨w,⟨q,hq,hw | hw⟩,hTest,hMove⟩ := hStep x (hActive x hx)
    · subst w
      exact ⟨x,hx,q,hq,hTest,Or.inl hMove⟩
    · subst w
      refine ⟨x,hx,q,hq,?_,Or.inr ?_⟩
      · simpa only [map_neg,neg_ne_zero,B,matrixPairing_apply] using hTest
      · simpa only [sub_eq_add_neg] using hMove
  · intro x hx y hy he
    exact hInj (hActive x hx) (hActive y hy) he

end NonorthogonalSums

#print axioms NonorthogonalSums.cover_of_mixed_pairing_core
#print axioms NonorthogonalSums.mo_482432_from_mixed_pairing_cores