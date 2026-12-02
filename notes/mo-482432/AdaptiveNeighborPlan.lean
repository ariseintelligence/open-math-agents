import NeighborRemovalCover

namespace NonorthogonalSums

universe u v

def signedRemovalPlan {X : Type*} [AddCommGroup X]
    (steps : List (NeighborRemoval X)) (T : Set X) : Set X :=
  steps.foldr NeighborRemoval.add T

def validRemovalPlan {X M N : Type*} [AddCommGroup X] [Zero M] [Neg M] [Zero N] [Neg N]
    (B : X → X → M) (D : X → X → N) (T : Set X) : List (NeighborRemoval X) → Prop
  | [] => True
  | step :: steps => step.valid B D (signedRemovalPlan steps T) ∧ validRemovalPlan B D T steps

private theorem subset_signedRemovalPlan {X : Type*} [AddCommGroup X]
    (steps : List (NeighborRemoval X)) (T : Set X) : T ⊆ signedRemovalPlan steps T := by
  induction steps with
  | nil => exact Set.Subset.rfl
  | cons s steps ih => exact ih.trans (s.tail_subset (signedRemovalPlan steps T))

private theorem signedRemovalPlan_neg {X : Type*} [AddCommGroup X]
    (steps : List (NeighborRemoval X)) (T : Set X) (negT : ∀ x ∈ T, -x ∈ T) :
    ∀ x ∈ signedRemovalPlan steps T, -x ∈ signedRemovalPlan steps T := by
  induction steps with
  | nil => exact negT
  | cons s steps ih => exact s.add_neg _ ih

private theorem image_signedRemovalPlan {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (f : X → Y) (steps : List (NeighborRemoval X)) (T : Set X)
    (hNeg : ∀ x ∈ signedRemovalPlan steps T, f (-x) = -(f x)) :
    f '' signedRemovalPlan steps T =
      signedRemovalPlan (steps.map (NeighborRemoval.map f)) (f '' T) := by
  induction steps with
  | nil => rfl
  | cons s steps ih =>
    let S := signedRemovalPlan steps T
    change f '' s.add S = (s.map f).add (signedRemovalPlan (steps.map (NeighborRemoval.map f)) (f '' T))
    rw [s.image_add S f hNeg,ih (fun x hx => hNeg x (s.tail_subset S hx))]

private theorem validRemovalPlan_map {X Y M N : Type*}
    [AddCommGroup X] [AddCommGroup Y] [Zero M] [Neg M] [Zero N] [Neg N]
    (B : X → X → M) (D : X → X → N) (B' : Y → Y → M) (D' : Y → Y → N)
    (steps : List (NeighborRemoval X)) (T : Set X) (f : X → Y)
    (h : validRemovalPlan B D T steps)
    (hNeg : ∀ x ∈ signedRemovalPlan steps T, f (-x) = -(f x))
    (hFirst : ∀ x ∈ signedRemovalPlan steps T, ∀ y ∈ signedRemovalPlan steps T, B' (f x) (f y) = B x y)
    (hSecond : ∀ x ∈ signedRemovalPlan steps T, ∀ y ∈ signedRemovalPlan steps T, D' (f x) (f y) = D x y) :
    validRemovalPlan B' D' (f '' T) (steps.map (NeighborRemoval.map f)) := by
  induction steps with
  | nil => trivial
  | cons s steps ih =>
    obtain ⟨hs,ht⟩ := h
    let S := signedRemovalPlan steps T
    have hS : S ⊆ s.add S := s.tail_subset S
    have negS (x : X) (hx : x ∈ S) : f (-x) = -(f x) := hNeg _ (hS hx)
    refine ⟨?_,ih ht negS (fun x hx y hy => hFirst x (hS hx) y (hS hy))
      (fun x hx y hy => hSecond x (hS hx) y (hS hy))⟩
    rw [← image_signedRemovalPlan f steps T negS]
    exact s.valid_map S f B D B' D' hs hFirst hSecond

theorem ProjectedTailCover.of_image {G G' : Type u} {K K' : Type v}
    [AddCommGroup G] [AddCommGroup G'] [AddCommGroup K] [AddCommGroup K'] {p r : ℕ}
    {B : Pairing G (ZMod p)} {D : Pairing K (ZMod r)}
    {B' : Pairing G' (ZMod p)} {D' : Pairing K' (ZMod r)}
    {T : Set (G × K)} (h : ProjectedTailCover B D T) (f : G × K → G' × K')
    (hNeg : ∀ x ∈ T, f (-x) = -(f x))
    (hFirst : ∀ x ∈ T, ∀ y ∈ T, B' (f x).1 (f y).1 = B x.1 y.1)
    (hSecond : ∀ x ∈ T, ∀ y ∈ T, D' (f x).2 (f y).2 = D x.2 y.2) :
    ProjectedTailCover B' D' (f '' T) := by
  intro V W _ _ _ _ hp hr P Q hAltP hAltQ g negG first second
  rw [Set.image_image]
  apply h V W hp hr P Q hAltP hAltQ (g ∘ f)
  · intro x hx
    change g (f (-x)) = -g (f x)
    rw [hNeg x hx,negG _ ⟨x,hx,rfl⟩]
  · intro x hx y hy
    exact (first (f x) ⟨x,hx,rfl⟩ (f y) ⟨y,hy,rfl⟩).trans (hFirst x hx y hy)
  · intro x hx y hy
    exact (second (f x) ⟨x,hx,rfl⟩ (f y) ⟨y,hy,rfl⟩).trans (hSecond x hx y hy)

set_option maxHeartbeats 2600000 in
private theorem cover_removal_plan_of_length {p r : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hpo : p % 2 = 1) (hro : r % 2 = 1) :
    ∀ (m : ℕ) (G : Type u) (K : Type v) [AddCommGroup G] [AddCommGroup K] [Finite G] [Finite K],
      (∀ x : G, p • x = 0) → (∀ y : K, r • y = 0) →
      ∀ (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r)),
      (∀ x, B x x = 0) → (∀ x, D x x = 0) →
      ∀ (T : Set (G × K)) (steps : List (NeighborRemoval (G × K))), steps.length ≤ m →
      (∀ x ∈ T, -x ∈ T) →
      validRemovalPlan (fun x y => B x.1 y.1) (fun x y => D x.2 y.2) T steps →
      ProjectedTailCover B D T →
      HasCover (directionStep (productPairing B D) (signedRemovalPlan steps T))
        (active (productPairing B D) (signedRemovalPlan steps T)) := by
  intro m
  induction m with
  | zero =>
    intro G K _ _ _ _ hG hK B D hAltB hAltD T steps hLen _ _ core
    cases steps with
    | nil =>
      have he := core G K hG hK B D hAltB hAltD id
        (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
      rwa [Set.image_id] at he
    | cons _ _ => simp at hLen
  | succ m ih =>
    intro G K _ _ _ _ hG hK B D hAltB hAltD T steps hLen negT hValid core
    cases steps with
    | nil =>
      have he := core G K hG hK B D hAltB hAltD id
        (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
      rwa [Set.image_id] at he
    | cons s steps =>
      let S := signedRemovalPlan steps T
      have hLength : steps.length ≤ m := by simpa using hLen
      obtain ⟨hs,ht⟩ := hValid
      change HasCover (directionStep (productPairing B D) (s.add S))
        (active (productPairing B D) (s.add S))
      apply s.cover_product hp hr hpo hro hG hK B D hAltB hAltD S (signedRemovalPlan_neg steps T negT) hs
      intro G' K' _ _ _ _ hG' hK' B' D' hAltB' hAltD' f hNeg hFirst hSecond
      have hSub : T ⊆ S := subset_signedRemovalPlan steps T
      have fNeg (x : G × K) (hx : x ∈ T) : f (-x) = -(f x) := hNeg _ (hSub hx)
      have negT' : ∀ x ∈ f '' T, -x ∈ f '' T := by
        rintro _ ⟨x,hx,rfl⟩
        exact ⟨-x,negT x hx,fNeg x hx⟩
      have hCore : ProjectedTailCover B' D' (f '' T) :=
        core.of_image f fNeg (fun x hx y hy => hFirst x (hSub hx) y (hSub hy))
          (fun x hx y hy => hSecond x (hSub hx) y (hSub hy))
      rw [image_signedRemovalPlan f steps T hNeg]
      apply ih G' K' hG' hK' B' D' hAltB' hAltD' (f '' T) (steps.map (NeighborRemoval.map f))
        (by simpa using hLength) negT' _ hCore
      exact validRemovalPlan_map
        (fun x y : G × K => B x.1 y.1) (fun x y : G × K => D x.2 y.2)
        (fun x y : G' × K' => B' x.1 y.1) (fun x y : G' × K' => D' x.2 y.2)
        steps T f ht hNeg hFirst hSecond

/-- An ordered sequence of reductions can use either prime at each step.
Every step preserves both pairing matrices needed by all later steps. -/
theorem cover_product_with_removal_plan_of_core {G : Type u} {K : Type v}
    [AddCommGroup G] [AddCommGroup K] [Finite G] [Finite K] {p r : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hpo : p % 2 = 1) (hro : r % 2 = 1)
    (hG : ∀ x : G, p • x = 0) (hK : ∀ y : K, r • y = 0)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ x, B x x = 0) (hAltD : ∀ x, D x x = 0)
    (T : Set (G × K)) (steps : List (NeighborRemoval (G × K))) (negT : ∀ x ∈ T, -x ∈ T)
    (valid : validRemovalPlan (fun x y => B x.1 y.1) (fun x y => D x.2 y.2) T steps)
    (core : ProjectedTailCover B D T) :
    HasCover (directionStep (productPairing B D) (signedRemovalPlan steps T))
      (active (productPairing B D) (signedRemovalPlan steps T)) :=
  cover_removal_plan_of_length hp hr hpo hro steps.length G K hG hK B D hAltB hAltD T steps
    le_rfl negT valid core

def removalPlanFinset {X : Type*} [DecidableEq X]
    (steps : List (NeighborRemoval X)) (T : Finset X) : Finset X :=
  steps.foldr (fun s rest => s.directions.toFinset ∪ rest) T

private theorem signedDirectionsOfFinset_removalPlanFinset {X : Type*} [DecidableEq X] [AddCommGroup X]
    (steps : List (NeighborRemoval X)) (T : Finset X) :
    signedDirectionsOfFinset (removalPlanFinset steps T) =
      signedRemovalPlan steps (signedDirectionsOfFinset T) := by
  induction steps with
  | nil => rfl
  | cons s steps ih =>
    let Q := removalPlanFinset steps T
    change signedDirectionsOfFinset (s.directions.toFinset ∪ Q) =
      s.add (signedRemovalPlan steps (signedDirectionsOfFinset T))
    rw [← ih]
    ext x
    rw [NeighborRemoval.mem_add_iff]
    constructor
    · rintro ⟨z,hz,he⟩
      rcases Finset.mem_union.mp hz with h | h
      · exact Or.inr ⟨z,List.mem_toFinset.mp h,he⟩
      · exact Or.inl ⟨z,h,he⟩
    · rintro (⟨z,hz,he⟩ | ⟨z,hz,he⟩)
      · exact ⟨z,Finset.mem_union_right _ hz,he⟩
      · exact ⟨z,Finset.mem_union_left _ (List.mem_toFinset.mpr hz),he⟩

open OMA.S_mo_482432

private theorem matrix_values_bound_of_crt_image_cover {p r n : ℕ}
    (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r)
    (P Q : Finset (Vec (p*r) n))
    (cover : let F := vectorsCRT cop n
             let S := F '' signedDirectionsOfFinset Q
             let B := productPairing (matrixPairing : Pairing (Vec p n) (ZMod p))
               (matrixPairing : Pairing (Vec r n) (ZMod r))
             HasCover (directionStep B S) (active B S))
    (detect : ∀ x ∈ P, ∃ z ∈ Q, pairing x z ≠ 0) :
    P.card ≤ (values P Q).ncard := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero r := ⟨hr.ne_zero⟩
  let : NeZero (p*r) := ⟨mul_ne_zero hp.ne_zero hr.ne_zero⟩
  let F := vectorsCRT cop n
  let e := F.symm
  let S := signedDirectionsOfFinset Q
  let B : Pairing (Vec p n) (ZMod p) := matrixPairing
  let D : Pairing (Vec r n) (ZMod r) := matrixPairing
  apply matrix_values_bound_of_cover P Q S (fun _ => Iff.rfl) ?_ detect
  apply cover_via_zero_equiv e (productPairing B D) matrixPairing S
  · intro x y
    have h : ZMod.chineseRemainder cop (matrixPairing (e x) (e y)) = productPairing B D x y := by
      simpa only [F,e,AddEquiv.apply_symm_apply] using vectorsCRT_pairing cop (e x) (e y)
    rw [← h]
    constructor
    · intro hz
      exact (ZMod.chineseRemainder cop).injective (hz.trans (map_zero _).symm)
    · intro hz
      rw [hz,map_zero]
  · have hPre : e ⁻¹' S = F '' S := by
      ext x
      constructor
      · intro hx
        exact ⟨e x,hx,F.apply_symm_apply x⟩
      · rintro ⟨y,hy,rfl⟩
        change e (F y) ∈ S
        rwa [F.symm_apply_apply]
    rw [hPre]
    exact cover

set_option maxHeartbeats 1300000 in
/-- The original cardinality inequality for any sequence of eligible
reductions, with either prime available at every step. A cover of the
remaining family may use any criterion preserved by its pairing matrices. -/
theorem mo_482432_two_prime_with_removal_plan_of_core {p r l n : ℕ}
    (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r) (hpo : p % 2 = 1) (hro : r % 2 = 1)
    (P Q : Finset (Vec (p*r) n)) (q : Fin l → Vec (p*r) n)
    (steps : List (NeighborRemoval (Vec (p*r) n)))
    (hQ : Q = removalPlanFinset steps (Finset.univ.image q))
    (valid : let F := vectorsCRT cop n
             validRemovalPlan (fun x y : Vec p n × Vec r n => matrixPairing x.1 y.1)
               (fun x y => matrixPairing x.2 y.2)
               (indexedSignedDirections (F ∘ q)) (steps.map (NeighborRemoval.map F)))
    (core : ProjectedTailCover (matrixPairing : Pairing (Vec p n) (ZMod p))
      (matrixPairing : Pairing (Vec r n) (ZMod r)) (indexedSignedDirections (vectorsCRT cop n ∘ q)))
    (detect : ∀ x ∈ P, ∃ z ∈ Q, pairing x z ≠ 0) :
    P.card ≤ (values P Q).ncard := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero r := ⟨hr.ne_zero⟩
  let F := vectorsCRT cop n
  apply matrix_values_bound_of_crt_image_cover hp hr cop P Q ?_ detect
  let T := indexedSignedDirections q
  have hCore : F '' T = indexedSignedDirections (F ∘ q) :=
    image_indexed_signed_of_neg q F (fun i => map_neg F (q i))
  have hImage : F '' signedDirectionsOfFinset Q =
      signedRemovalPlan (steps.map (NeighborRemoval.map F)) (indexedSignedDirections (F ∘ q)) := by
    rw [hQ,signedDirectionsOfFinset_removalPlanFinset,signed_image_indexed]
    change F '' signedRemovalPlan steps T = _
    rw [image_signedRemovalPlan F steps T (fun x _ => map_neg F x),hCore]
  change HasCover (directionStep (productPairing matrixPairing matrixPairing) (F '' signedDirectionsOfFinset Q))
    (active (productPairing matrixPairing matrixPairing) (F '' signedDirectionsOfFinset Q))
  rw [hImage]
  apply cover_product_with_removal_plan_of_core hp hr hpo hro
    (fun x => funext (fun j => ZModModule.char_nsmul_eq_zero p (x j)))
    (fun x => funext (fun j => ZModModule.char_nsmul_eq_zero r (x j)))
    matrixPairing matrixPairing matrixPairing_alt matrixPairing_alt
    (indexedSignedDirections (F ∘ q)) (steps.map (NeighborRemoval.map F)) ?_ valid core
  rintro _ ⟨i,rfl | rfl⟩
  · exact ⟨i,Or.inr rfl⟩
  · exact ⟨i,Or.inl (neg_neg _)⟩

end NonorthogonalSums

#print axioms NonorthogonalSums.cover_product_with_removal_plan_of_core
#print axioms NonorthogonalSums.mo_482432_two_prime_with_removal_plan_of_core
