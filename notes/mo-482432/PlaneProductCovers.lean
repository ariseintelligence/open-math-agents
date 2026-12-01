import StarRestriction

namespace NonorthogonalSums

variable {G K C D : Type*} [AddCommGroup G] [AddCommGroup K]
  [AddCommGroup C] [AddCommGroup D]

/-- A cover for one direction family can absorb a second family using only
the latter's second-factor moves, if the first family already detects all
first-factor activity and preserves inactivity of the second family. -/
theorem cover_product_detecting_subfamily (B : Pairing G C) (E : Pairing K D)
    (A T : Set (G × K))
    (hOrth : ∀ a ∈ A, ∀ t ∈ T, E a.2 t.2 = 0)
    (hDetect : active B (Prod.fst '' (A ∪ T)) ⊆ active B (Prod.fst '' A))
    (hA : HasCover (directionStep (productPairing B E) A) (active (productPairing B E) A))
    (hT : HasCover (directionStep E (Prod.snd '' T)) (active E (Prod.snd '' T))) :
    HasCover (directionStep (productPairing B E) (A ∪ T)) (active (productPairing B E) (A ∪ T)) := by
  let P := productPairing B E
  let F := pullPairing E (AddMonoidHom.snd G K)
  let S := active F T
  let R := active P A \ S
  have cS : HasCover (directionStep P (A ∪ T)) S :=
    (cover_lift_pairing (AddMonoidHom.snd G K) F E T (fun _ _ => rfl) hT).mono_rel (by
      rintro x y ⟨q,hq,hn,he⟩
      exact ⟨q,Or.inr hq,fun h => hn (congrArg Prod.snd h),he⟩)
  have cR : HasCover (directionStep P (A ∪ T)) R := by
    obtain ⟨f,hf,hI,hM⟩ := hA
    refine ⟨f, ?_, fun _ hx _ hy he => hI hx.1 hy.1 he, ?_⟩
    · intro x hx
      refine ⟨hf hx.1, ?_⟩
      obtain ⟨a,ha,_,hm⟩ := hM x hx.1
      rintro ⟨t,ht,hd⟩
      apply hx.2
      refine ⟨t,ht,?_⟩
      change E (f x).2 t.2 ≠ 0 at hd
      rw [hm,Prod.snd_add,map_add,AddMonoidHom.add_apply,hOrth a ha t ht,add_zero] at hd
      exact hd
    · intro x hx
      obtain ⟨a,ha,hn,he⟩ := hM x hx.1
      exact ⟨a,Or.inl ha,hn,he⟩
  have hDis : Disjoint R S := Set.disjoint_left.mpr (fun _ hx hy => hx.2 hy)
  have hSet : R ∪ S = active P (A ∪ T) := by
    ext x
    constructor
    · rintro (hx | hx)
      · obtain ⟨a,ha,h⟩ := hx.1
        exact ⟨a,Or.inl ha,h⟩
      · obtain ⟨t,ht,h⟩ := hx
        exact ⟨t,Or.inr ht,fun he => h (congrArg Prod.snd he)⟩
    · rintro ⟨q,hq,h⟩
      by_cases hs : x ∈ S
      · exact Or.inr hs
      · apply Or.inl
        refine ⟨?_,hs⟩
        rcases hq with ha | ht
        · exact ⟨q,ha,h⟩
        · have hZero : E x.2 q.2 = 0 := by
            by_contra hn
            exact hs ⟨q,ht,hn⟩
          have hNonzero : B x.1 q.1 ≠ 0 :=
            fun hz => h (Prod.ext hz hZero)
          obtain ⟨_,⟨a,ha,rfl⟩,hA₁⟩ := hDetect ⟨q.1,⟨q,Or.inr ht,rfl⟩,hNonzero⟩
          exact ⟨a,ha,fun he => hA₁ (congrArg Prod.fst he)⟩
  rw [← hSet]
  exact cR.union cS hDis

private theorem into_orthogonal_directions {p r : ℕ} [NeZero p] [NeZero r] [Finite K]
    (hp : p.Prime) (hr : r.Prime) (hpo : p % 2 = 1) (hro : r % 2 = 1)
    (E : Pairing K (ZMod r)) (hE : ∀ x, E x x = 0) (Q : Set (Grid p × K))
    (hSign : ∀ x ∈ Q, -x ∈ Q)
    (hDetect : active (detPairing p) (Prod.fst '' Q) ⊆
      active (detPairing p) (Prod.fst '' directionsOrthogonalToSecond E Q)) :
    HasCover (directionStep (productPairing (detPairing p) E) Q)
      (active (productPairing (detPairing p) E) Q) :=
  cover_two_primary_product (k := 1) (l := 1) hp hr hpo hro
    (fun x => by simpa only [pow_one] using ZModModule.char_nsmul_eq_zero p x)
    (fun x => by simpa only [pow_one] using ZModModule.char_nsmul_eq_zero r x)
    (detPairing p) E Q detPairing_alt hE hSign hDetect

/-- One prime-factor plane and an arbitrary second factor admit a cover
if there are a second-orthogonal axis and an independent direction, every pure second-factor direction
is orthogonal to the family in that factor, and no two directions pair
nontrivially in both factors. -/
theorem cover_plane_product_of_orthogonal_axis [Finite K] {p r : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hpo : p % 2 = 1) (hro : r % 2 = 1) (cop : p.Coprime r)
    (hK : ∀ x : K, r • x = 0) (E : Pairing K (ZMod r)) (hE : ∀ x, E x x = 0)
    (Q : Set (Grid p × K)) (hSign : ∀ q ∈ Q, -q ∈ Q)
    (hPureSecondOrth : ∀ q ∈ Q, q.1 = 0 → ∀ z ∈ Q, E q.2 z.2 = 0)
    (hNoJoint : ∀ q ∈ Q, ∀ z ∈ Q, detPairing p q.1 z.1 ≠ 0 → E q.2 z.2 = 0)
    (u : Grid p × K) (hu : u ∈ Q) (hOrthAxis : ∀ q ∈ Q, E u.2 q.2 = 0)
    (v : Grid p × K) (hv : v ∈ Q)
    (hInd : detPairing p u.1 v.1 ≠ 0) :
    HasCover (directionStep (productPairing (detPairing p) E) Q)
      (active (productPairing (detPairing p) E) Q) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero r := ⟨hr.ne_zero⟩
  let B := detPairing p
  let L : Set (Grid p × K) := {q | q ∈ Q ∧ B v.1 q.1 = 0}
  let A := adjoinSigned u L
  let T := Q \ A
  have hv₁ : v.1 ≠ 0 := fun h => hInd (by simp [h])
  have hvL : v ∈ L := ⟨hv,detPairing_alt v.1⟩
  have hNegL : ∀ q ∈ L, -q ∈ L := by
    rintro q ⟨hq,hqv⟩
    refine ⟨hSign q hq,?_⟩
    change B v.1 (-q.1) = 0
    rw [map_neg,hqv,neg_zero]
  have hNegA := adjoinSigned_neg u L hNegL
  have hIn : A ⊆ Q := by
    rintro q (⟨hq,_⟩ | rfl | rfl)
    · exact hq
    · exact hu
    · exact hSign _ hu
  have hUnion : A ∪ T = Q := by
    ext q
    constructor
    · rintro (h | ⟨h,_⟩)
      · exact hIn h
      · exact h
    · intro h
      by_cases ha : q ∈ A
      · exact Or.inl ha
      · exact Or.inr ⟨h,ha⟩
  have hIso : ∀ q ∈ L, ∀ z ∈ L, B q.1 z.1 = 0 := by
    rintro q ⟨_,hq⟩ z ⟨_,hz⟩
    exact det_orthogonal_through hv₁ (by rw [det_skew,hq,neg_zero]) hz
  have hCross : ∀ q ∈ A, ∀ z ∈ T, E q.2 z.2 = 0 := by
    rintro q (⟨hq,hqv⟩ | rfl | rfl) z ⟨hz,hnA⟩
    · by_cases hq₁ : q.1 = 0
      · exact hPureSecondOrth q hq hq₁ z hz
      · apply hNoJoint q hq z hz
        intro h
        exact hnA (Or.inl ⟨hz,det_orthogonal_through hq₁ hqv h⟩)
    · exact hOrthAxis _ hz
    · change E (-u.2) z.2 = 0
      rw [map_neg,AddMonoidHom.neg_apply,hOrthAxis _ hz,neg_zero]
  have hA : HasCover (directionStep (productPairing B E) A) (active (productPairing B E) A) := by
    apply cover_product_star hp hr hpo hro cop ?_ hK B E detPairing_alt hE u L hNegL hIso
      (fun q hq => hOrthAxis q hq.1) v hvL hInd
    intro x
    exact Prod.ext (ZModModule.char_nsmul_eq_zero p x.1) (ZModModule.char_nsmul_eq_zero p x.2)
  have hDetect : active B (Prod.fst '' (A ∪ T)) ⊆ active B (Prod.fst '' A) := by
    rintro x ⟨_,⟨q,_,rfl⟩,h⟩
    by_contra hn
    have huAct : B x u.1 = 0 := by
      by_contra hz
      exact hn ⟨u.1,⟨u,Or.inr (Or.inl rfl),rfl⟩,hz⟩
    have hvAct : B x v.1 = 0 := by
      by_contra hz
      exact hn ⟨v.1,⟨v,Or.inl hvL,rfl⟩,hz⟩
    have hx : x = 0 := det_pair_detect hInd (by rw [det_skew,huAct,neg_zero])
      (by rw [det_skew,hvAct,neg_zero])
    exact h (by simp [hx])
  have hT : HasCover (directionStep E (Prod.snd '' T)) (active E (Prod.snd '' T)) := by
    apply primary_cover (k := 1) hr hro
      (fun x => by simpa only [pow_one] using ZModModule.char_nsmul_eq_zero r x) E hE
    rintro _ ⟨q,⟨hq,hn⟩,rfl⟩
    refine ⟨-q,⟨hSign q hq,?_⟩,rfl⟩
    intro he
    exact hn (by simpa only [neg_neg] using hNegA (-q) he)
  rw [← hUnion]
  exact cover_product_detecting_subfamily B E A T hCross hDetect hA hT

/-- For a first factor of dimension two, a direction with nonzero first component and
second component orthogonal to the family suffices under the two orthogonality conditions. -/
theorem cover_plane_product_with_orthogonal_axis [Finite K] {p r : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hpo : p % 2 = 1) (hro : r % 2 = 1) (cop : p.Coprime r)
    (hK : ∀ x : K, r • x = 0) (E : Pairing K (ZMod r)) (hE : ∀ x, E x x = 0)
    (Q : Set (Grid p × K)) (hSign : ∀ q ∈ Q, -q ∈ Q)
    (hPureSecondOrth : ∀ q ∈ Q, q.1 = 0 → ∀ z ∈ Q, E q.2 z.2 = 0)
    (hNoJoint : ∀ q ∈ Q, ∀ z ∈ Q, detPairing p q.1 z.1 ≠ 0 → E q.2 z.2 = 0)
    (u : Grid p × K) (hu₀ : u.1 ≠ 0) (hu : u ∈ Q) (hOrthAxis : ∀ q ∈ Q, E u.2 q.2 = 0) :
    HasCover (directionStep (productPairing (detPairing p) E) Q)
      (active (productPairing (detPairing p) E) Q) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero r := ⟨hr.ne_zero⟩
  by_cases hIndependent : ∃ q ∈ Q, detPairing p u.1 q.1 ≠ 0
  · obtain ⟨v,hv,hInd⟩ := hIndependent
    exact cover_plane_product_of_orthogonal_axis hp hr hpo hro cop hK E hE Q hSign
      hPureSecondOrth hNoJoint u hu hOrthAxis v hv hInd
  apply into_orthogonal_directions hp hr hpo hro E hE Q hSign
  rintro x ⟨_,⟨q,hq,rfl⟩,h⟩
  have hOne : detPairing p u.1 q.1 = 0 := by
    by_contra hn
    exact hIndependent ⟨q,hq,hn⟩
  have hx : detPairing p x u.1 ≠ 0 := fun hz => h (det_orthogonal_through hu₀ hz hOne)
  exact ⟨u.1,⟨u,⟨hu,hOrthAxis⟩,rfl⟩,hx⟩

/-- A cover lifts if the projection preserves the zero test for the
permitted directions, even when it discards other pairing coordinates. -/
theorem cover_lift_on_directions (f : G →+ K) (B : Pairing G C) (E : Pairing K D)
    (Q : Set G) (hTest : ∀ x q, q ∈ Q → (B x q = 0 ↔ E (f x) (f q) = 0))
    (hCov : HasCover (directionStep E (f '' Q)) (active E (f '' Q))) :
    HasCover (directionStep B Q) (active B Q) := by
  let E' := pullPairing E f
  have hSet : active E' Q = active B Q := by
    ext x
    constructor
    · rintro ⟨q,hq,hE⟩
      exact ⟨q,hq,fun h => hE ((hTest x q hq).mp h)⟩
    · rintro ⟨q,hq,hB⟩
      exact ⟨q,hq,fun h => hB ((hTest x q hq).mpr h)⟩
  rw [← hSet]
  apply (cover_lift_pairing f E' E Q (fun _ _ => rfl) hCov).mono_rel
  rintro x y ⟨q,hq,hn,he⟩
  exact ⟨q,hq,fun hz => hn ((hTest x q hq).mp hz),he⟩

/-- The first factor may have arbitrary ambient dimension if its tests
on the permitted directions compress to an alternating plane. -/
theorem cover_product_from_plane_projection [Finite K] {p r : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hpo : p % 2 = 1) (hro : r % 2 = 1) (cop : p.Coprime r)
    (hK : ∀ x : K, r • x = 0)
    (B : Pairing G (ZMod p)) (E : Pairing K (ZMod r)) (hE : ∀ x, E x x = 0)
    (π : G →+ Grid p) (Q : Set (G × K)) (hSign : ∀ q ∈ Q, -q ∈ Q)
    (hTest : ∀ x q, q ∈ Q → (B x q.1 = 0 ↔ detPairing p (π x) (π q.1) = 0))
    (hPureSecondOrth : ∀ q ∈ Q, π q.1 = 0 → ∀ z ∈ Q, E q.2 z.2 = 0)
    (hNoJoint : ∀ q ∈ Q, ∀ z ∈ Q, B q.1 z.1 ≠ 0 → E q.2 z.2 = 0)
    (u : G × K) (hu₀ : π u.1 ≠ 0) (hu : u ∈ Q) (hOrthAxis : ∀ q ∈ Q, E u.2 q.2 = 0) :
    HasCover (directionStep (productPairing B E) Q) (active (productPairing B E) Q) := by
  let f : (G × K) →+ (Grid p × K) := π.prodMap (AddMonoidHom.id K)
  let R := productPairing B E
  let P := productPairing (detPairing p) E
  have hZero (x q : G × K) (hq : q ∈ Q) : R x q = 0 ↔ P (f x) (f q) = 0 := by
    constructor
    · intro h
      have h₁ := congrArg (fun t : ZMod p × ZMod r => t.1) h
      have h₂ := congrArg (fun t : ZMod p × ZMod r => t.2) h
      exact Prod.ext ((hTest x.1 q hq).mp h₁) h₂
    · intro h
      have h₁ := congrArg (fun t : ZMod p × ZMod r => t.1) h
      have h₂ := congrArg (fun t : ZMod p × ZMod r => t.2) h
      exact Prod.ext ((hTest x.1 q hq).mpr h₁) h₂
  apply cover_lift_on_directions f R P Q hZero
  have sign : ∀ q ∈ f '' Q, -q ∈ f '' Q := by
    rintro _ ⟨q,hq,rfl⟩
    exact ⟨-q,hSign q hq,map_neg f q⟩
  have pure : ∀ q ∈ f '' Q, q.1 = 0 → ∀ z ∈ f '' Q, E q.2 z.2 = 0 := by
    rintro _ ⟨q,hq,rfl⟩ he _ ⟨z,hz,rfl⟩
    exact hPureSecondOrth q hq he z hz
  have separate : ∀ q ∈ f '' Q, ∀ z ∈ f '' Q,
      detPairing p q.1 z.1 ≠ 0 → E q.2 z.2 = 0 := by
    rintro _ ⟨q,hq,rfl⟩ _ ⟨z,hz,rfl⟩ hn
    exact hNoJoint q hq z hz (fun he => hn ((hTest q.1 z hz).mp he))
  have axis : ∀ q ∈ f '' Q, E (f u).2 q.2 = 0 := by
    rintro _ ⟨q,hq,rfl⟩
    exact hOrthAxis q hq
  exact cover_plane_product_with_orthogonal_axis hp hr hpo hro cop hK E hE (f '' Q)
    sign pure separate (f u) hu₀ ⟨u,hu,rfl⟩ axis

end NonorthogonalSums

#print axioms NonorthogonalSums.cover_product_detecting_subfamily
#print axioms NonorthogonalSums.cover_plane_product_with_orthogonal_axis
#print axioms NonorthogonalSums.cover_lift_on_directions
#print axioms NonorthogonalSums.cover_product_from_plane_projection