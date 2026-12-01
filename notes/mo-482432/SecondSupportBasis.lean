import SinglePrimePairSupport
import TestProfileBasis

namespace NonorthogonalSums

variable {G : Type*} [AddCommGroup G]

theorem signedDirectionsOfFinset_union [DecidableEq G] (A T : Finset G) :
    signedDirectionsOfFinset (A ∪ T) = signedDirectionsOfFinset A ∪ signedDirectionsOfFinset T := by
  ext x
  constructor
  · rintro ⟨q,hq,he⟩
    rcases Finset.mem_union.mp hq with h | h
    · exact Or.inl ⟨q,h,he⟩
    · exact Or.inr ⟨q,h,he⟩
  · rintro (⟨q,hq,he⟩ | ⟨q,hq,he⟩)
    · exact ⟨q,Finset.mem_union_left _ hq,he⟩
    · exact ⟨q,Finset.mem_union_right _ hq,he⟩

/-- First-prime tests of a direction on the indexed core directions. -/
def firstPairingProfile {p r : ℕ} (cop : p.Coprime r)
    (B : Pairing G (ZMod (p*r))) (A : Finset G) (t : G) : A → ZMod p :=
  fun a => (ZMod.chineseRemainder cop (B a.1 t)).1
set_option maxHeartbeats 1200000 in
/-- If the outside directions are isotropic and invisible to the second
prime on the core, a basis of first-prime tests on the core suffices.
The remaining outside family has at most as many directions as the core. -/
theorem cover_reduce_isotropic_outside_dimension {p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (cop : p.Coprime r) [DecidableEq G] (B : Pairing G (ZMod (p*r))) (A T : Finset G)
    (iso : ∀ x ∈ T,∀ y ∈ T,B x y = 0)
    (outside : ∀ x ∈ A,∀ y ∈ T,(ZMod.chineseRemainder cop (B x y)).2 = 0) :
    ∃ S : Finset G,S ⊆ T ∧ S.card ≤ Module.finrank (ZMod p) (Submodule.span (ZMod p)
      (firstPairingProfile cop B A '' (T : Set G))) ∧
      (HasCover (directionStep B (signedDirectionsOfFinset (A ∪ S)))
        (active B (signedDirectionsOfFinset (A ∪ S))) →
      HasCover (directionStep B (signedDirectionsOfFinset (A ∪ T)))
        (active B (signedDirectionsOfFinset (A ∪ T)))) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero r := ⟨hr.ne_zero⟩
  let : NeZero (p*r) := ⟨mul_ne_zero hp.ne_zero hr.ne_zero⟩
  let E := (ZMod.chineseRemainder cop).toAddEquiv
  let F := (AddMonoidHom.fst (ZMod p) (ZMod r)).comp E.toAddMonoidHom
  let D := (AddMonoidHom.snd (ZMod p) (ZMod r)).comp E.toAddMonoidHom
  let profile := firstPairingProfile cop B A
  obtain ⟨S,hSub,hSize,hSpan⟩ := exists_spanning_test_subfamily_dimension hp T profile
  refine ⟨S,hSub,hSize,?_⟩
  intro hCover
  rw [signedDirectionsOfFinset_union] at hCover ⊢
  have hRange : Set.range (fun s : S => profile s.1) = profile '' (S : Set G) := by
    ext x
    constructor
    · rintro ⟨s,rfl⟩
      exact ⟨s.1,s.2,rfl⟩
    · rintro ⟨s,hs,rfl⟩
      exact ⟨⟨s,hs⟩,rfl⟩
  have hRaw (t : G) (ht : t ∈ T) : ∃ d : G,
      (∀ q ∈ A ∪ T,B q d = 0) ∧ ∀ x,(∀ s ∈ S,B x s = 0) → B x t = B x d := by
    have hIn : profile t ∈ Submodule.span (ZMod p) (Set.range (fun s : S => profile s.1)) := by
      rw [hRange]
      exact hSpan t ht
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod p)).mp hIn
    let d := t - ∑ s : S,(c s).val • s.1
    have hDiff (x : G) : B x d = B x t - ∑ s : S,(c s).val • B x s.1 := by
      simp only [d,map_sub,map_sum,map_nsmul]
    refine ⟨d,?_,?_⟩
    · intro q hq
      rcases Finset.mem_union.mp hq with ha | hq
      · apply E.injective
        apply Prod.ext
        · change F (B q d) = F 0
          rw [hDiff,map_sub,map_sum,map_zero,sub_eq_zero]
          simp only [map_nsmul]
          simp only [nsmul_eq_mul,ZMod.natCast_zmod_val]
          have h := congrFun hc (⟨q,ha⟩ : A)
          simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,profile,firstPairingProfile] at h
          exact h.symm
        · change D (B q d) = D 0
          have hT : D (B q t) = 0 := outside q ha t ht
          have hS (s : S) : D (B q s.1) = 0 := outside q ha s.1 (hSub s.2)
          simp only [hDiff,map_sub,map_sum,map_nsmul,hT,hS,nsmul_zero,Finset.sum_const_zero,
            sub_zero,map_zero]
      · have hz (s : S) : B q s.1 = 0 := iso q hq s.1 (hSub s.2)
        simp only [hDiff,iso q hq t ht,hz,nsmul_zero,Finset.sum_const_zero,sub_zero]
    · intro x h
      have hz (s : S) : B x s.1 = 0 := h s.1 s.2
      simp only [hDiff,hz,nsmul_zero,Finset.sum_const_zero,sub_zero]
  have hSignedSubset : signedDirectionsOfFinset S ⊆ signedDirectionsOfFinset T := by
    rintro x ⟨s,hs,he⟩
    exact ⟨s,hSub hs,he⟩
  apply cover_of_isotropic_test_subfamily B _ _ _ hSignedSubset ?_ ?_ hCover
  · rintro x ⟨a,ha,hx⟩ y ⟨b,hb,hy⟩
    have hz := iso a ha b hb
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx,hy] <;>
      simpa only [map_neg,AddMonoidHom.neg_apply,neg_eq_zero] using hz
  · rintro y ⟨t,ht,hy⟩
    obtain ⟨d,hd,hTests⟩ := hRaw t ht
    have hSigned (q : G) (hq : q ∈ signedDirectionsOfFinset A ∪ signedDirectionsOfFinset T) :
        B q d = 0 := by
      rw [← signedDirectionsOfFinset_union] at hq
      obtain ⟨a,ha,h | h⟩ := hq
      · rw [h]
        exact hd a ha
      · rw [h,map_neg,AddMonoidHom.neg_apply,hd a ha,neg_zero]
    have test (x : G) (h : ∀ q ∈ signedDirectionsOfFinset S,B x q = 0) :
        B x t = B x d := hTests x (fun s hs => h s ⟨s,hs,Or.inl rfl⟩)
    rcases hy with hy | hy
    · exact ⟨d,hSigned,fun x h => hy ▸ test x h⟩
    · refine ⟨-d,fun q hq => by rw [map_neg,hSigned q hq,neg_zero],?_⟩
      intro x h
      rw [hy,map_neg,map_neg,test x h]

theorem cover_reduce_isotropic_outside {p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (cop : p.Coprime r) [DecidableEq G] (B : Pairing G (ZMod (p*r))) (A T : Finset G)
    (iso : ∀ x ∈ T,∀ y ∈ T,B x y = 0)
    (outside : ∀ x ∈ A,∀ y ∈ T,(ZMod.chineseRemainder cop (B x y)).2 = 0) :
    ∃ S : Finset G,S ⊆ T ∧ S.card ≤ A.card ∧
      (HasCover (directionStep B (signedDirectionsOfFinset (A ∪ S)))
        (active B (signedDirectionsOfFinset (A ∪ S))) →
      HasCover (directionStep B (signedDirectionsOfFinset (A ∪ T)))
        (active B (signedDirectionsOfFinset (A ∪ T)))) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨S,hSub,hDim,hRed⟩ := cover_reduce_isotropic_outside_dimension hp hr cop B A T iso outside
  refine ⟨S,hSub,hDim.trans ?_,hRed⟩
  exact (Submodule.finrank_le _).trans_eq
    ((Module.finrank_fintype_fun_eq_card (ZMod p)).trans (Fintype.card_coe A))

/-- A factorization of the cross-pairing matrix through `l` coordinates
bounds the number of independent first-prime tests of outside directions. -/
theorem firstPairingProfile_dimension_le {p r l : ℕ} (hp : p.Prime) (cop : p.Coprime r)
    (B : Pairing G (ZMod (p*r))) (A T : Finset G)
    (f g : G → Fin l → ZMod p)
    (factor : ∀ x ∈ A,∀ y ∈ T,(ZMod.chineseRemainder cop (B x y)).1 =
      ∑ i,f x i * g y i) :
    Module.finrank (ZMod p) (Submodule.span (ZMod p) (firstPairingProfile cop B A '' (T : Set G))) ≤ l := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let generators (i : Fin l) (x : A) := f x.1 i
  have hSpan : Submodule.span (ZMod p) (firstPairingProfile cop B A '' (T : Set G)) ≤
      Submodule.span (ZMod p) (Set.range generators) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y,hy,rfl⟩
    apply (Submodule.mem_span_range_iff_exists_fun (ZMod p)).mpr
    refine ⟨g y,?_⟩
    funext x
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,generators,firstPairingProfile,mul_comm (g y _)]
    exact (factor x.1 x.2 y hy).symm
  exact (Submodule.finrank_mono hSpan).trans (by simpa only [Set.finrank,Fintype.card_fin] using
    (finrank_range_le_card (R := ZMod p) generators))
end NonorthogonalSums

#print axioms NonorthogonalSums.cover_reduce_isotropic_outside_dimension
#print axioms NonorthogonalSums.cover_reduce_isotropic_outside
#print axioms NonorthogonalSums.firstPairingProfile_dimension_le
