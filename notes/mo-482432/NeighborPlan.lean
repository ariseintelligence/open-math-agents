import PairingPreservingNeighbors

namespace NonorthogonalSums

universe u v

/-- A triple lists the center direction followed by its two neighbors. -/
abbrev NeighborTriple (X : Type*) := X × X × X

def mapNeighborTriple {X Y : Type*} (f : X → Y) (t : NeighborTriple X) : NeighborTriple Y :=
  (f t.1,f t.2.1,f t.2.2)

def signedNeighborPlan {X : Type*} [AddCommGroup X] :
    List (NeighborTriple X) → Set X → Set X
  | [], T => T
  | t :: ts, T => adjoinSigned t.2.2 (adjoinSigned t.1 (adjoinSigned t.2.1 (signedNeighborPlan ts T)))

/-- Each center has two specified first-prime neighbors and no second-prime
pairings with the directions still present at that step. -/
def validNeighborPlan {G K : Type*} [AddCommGroup G] [AddCommGroup K] {p r : ℕ}
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r)) (T : Set (G × K)) :
    List (NeighborTriple (G × K)) → Prop
  | [] => True
  | t :: ts =>
      B t.1.1 t.2.1.1 ≠ 0 ∧ B t.1.1 t.2.2.1 ≠ 0 ∧
      D t.1.2 t.2.1.2 = 0 ∧ D t.1.2 t.2.2.2 = 0 ∧
      (∀ q ∈ signedNeighborPlan ts T, B q.1 t.1.1 = 0 ∧ D t.1.2 q.2 = 0) ∧
      validNeighborPlan B D T ts

private theorem subset_signedNeighborPlan {X : Type*} [AddCommGroup X]
    (ts : List (NeighborTriple X)) (T : Set X) : T ⊆ signedNeighborPlan ts T := by
  induction ts with
  | nil => exact Set.Subset.rfl
  | cons t ts ih => exact fun _ hx => Or.inl (Or.inl (Or.inl (ih hx)))

private theorem signedNeighborPlan_neg {X : Type*} [AddCommGroup X] (ts : List (NeighborTriple X))
    (T : Set X) (hNeg : ∀ q ∈ T, -q ∈ T) :
    ∀ q ∈ signedNeighborPlan ts T, -q ∈ signedNeighborPlan ts T := by
  induction ts with
  | nil => exact hNeg
  | cons t ts ih =>
    exact adjoinSigned_neg _ _ (adjoinSigned_neg _ _ (adjoinSigned_neg _ _ ih))

private theorem image_signedNeighborPlan {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (f : X → Y) (ts : List (NeighborTriple X)) (T : Set X)
    (hNeg : ∀ q ∈ signedNeighborPlan ts T, f (-q) = -(f q)) :
    f '' signedNeighborPlan ts T = signedNeighborPlan (ts.map (mapNeighborTriple f)) (f '' T) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    let S := signedNeighborPlan ts T
    have hInner (q : X) (hq : q ∈ S) : f (-q) = -(f q) :=
      hNeg q (Or.inl (Or.inl (Or.inl hq)))
    have ha := hNeg t.1 (Or.inl (Or.inr (Or.inl rfl)))
    have hb := hNeg t.2.1 (Or.inl (Or.inl (Or.inr (Or.inl rfl))))
    have hc := hNeg t.2.2 (Or.inr (Or.inl rfl))
    change f '' adjoinSigned t.2.2 (adjoinSigned t.1 (adjoinSigned t.2.1 S)) =
      adjoinSigned (f t.2.2) (adjoinSigned (f t.1) (adjoinSigned (f t.2.1)
        (signedNeighborPlan (ts.map (mapNeighborTriple f)) (f '' T))))
    rw [image_adjoinSigned_of_map_neg f _ _ hc,image_adjoinSigned_of_map_neg f _ _ ha,
      image_adjoinSigned_of_map_neg f _ _ hb,ih hInner]

set_option maxHeartbeats 1400000 in
private theorem map_validNeighborPlan {G K G' K' : Type*}
    [AddCommGroup G] [AddCommGroup K] [AddCommGroup G'] [AddCommGroup K'] {p r : ℕ}
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (B' : Pairing G' (ZMod p)) (D' : Pairing K' (ZMod r))
    (f : G × K → G' × K') (T : Set (G × K)) (ts : List (NeighborTriple (G × K)))
    (valid : validNeighborPlan B D T ts)
    (hNeg : ∀ q ∈ signedNeighborPlan ts T, f (-q) = -(f q))
    (hFirst : ∀ a ∈ signedNeighborPlan ts T, ∀ b ∈ signedNeighborPlan ts T, B' (f a).1 (f b).1 = B a.1 b.1)
    (hSecond : ∀ a ∈ signedNeighborPlan ts T, ∀ b ∈ signedNeighborPlan ts T, D' (f a).2 (f b).2 = D a.2 b.2) :
    validNeighborPlan B' D' (f '' T) (ts.map (mapNeighborTriple f)) := by
  induction ts with
  | nil => trivial
  | cons t ts ih =>
    obtain ⟨a,b,c⟩ := t
    let S := signedNeighborPlan ts T
    let All := signedNeighborPlan ((a,b,c) :: ts) T
    have aIn : a ∈ All := Or.inl (Or.inr (Or.inl rfl))
    have bIn : b ∈ All := Or.inl (Or.inl (Or.inr (Or.inl rfl)))
    have cIn : c ∈ All := Or.inr (Or.inl rfl)
    have inner (z : G × K) (hz : z ∈ S) : z ∈ All := Or.inl (Or.inl (Or.inl hz))
    have hNegInner (z : G × K) (hz : z ∈ S) : f (-z) = -(f z) := hNeg _ (inner _ hz)
    obtain ⟨hB,hC,hD,hE,hTail,hRest⟩ := valid
    have hB' := hFirst _ aIn _ bIn
    have hC' := hFirst _ aIn _ cIn
    have hD' := hSecond _ aIn _ bIn
    have hE' := hSecond _ aIn _ cIn
    refine ⟨hB'.symm ▸ hB,hC'.symm ▸ hC,hD'.trans hD,hE'.trans hE,?_,?_⟩
    · intro z hz
      rw [← image_signedNeighborPlan f ts T hNegInner] at hz
      obtain ⟨q,hq,rfl⟩ := hz
      exact ⟨(hFirst _ (inner _ hq) _ aIn).trans (hTail _ hq).1,
        (hSecond _ aIn _ (inner _ hq)).trans (hTail _ hq).2⟩
    · exact ih hRest hNegInner (fun x hx y hy => hFirst x (inner x hx) y (inner y hy))
        (fun x hx y hy => hSecond x (inner x hx) y (inner y hy))

set_option maxHeartbeats 2400000 in
private theorem cover_neighbor_plan_of_length {p r l : ℕ}
    (hp : p.Prime) (hpo : p % 2 = 1)
    (first : Fin l → Fin l → ZMod p) (second : Fin l → Fin l → ZMod r)
    (coreCover : ∀ (G : Type u) (K : Type v) [AddCommGroup G] [AddCommGroup K] [Finite G] [Finite K],
      (∀ x : G, p • x = 0) → (∀ y : K, r • y = 0) →
      ∀ (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r)),
      (∀ x, B x x = 0) → (∀ x, D x x = 0) →
      ∀ q : Fin l → G × K, (∀ i j, B (q i).1 (q j).1 = first i j) →
      (∀ i j, D (q i).2 (q j).2 = second i j) →
      HasCover (directionStep (productPairing B D) (indexedSignedDirections q))
        (active (productPairing B D) (indexedSignedDirections q))) :
    ∀ (m : ℕ) (G : Type u) (K : Type v) [AddCommGroup G] [AddCommGroup K] [Finite G] [Finite K],
      (∀ x : G, p • x = 0) → (∀ y : K, r • y = 0) →
      ∀ (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r)),
      (∀ x, B x x = 0) → (∀ x, D x x = 0) →
      ∀ (q : Fin l → G × K) (ts : List (NeighborTriple (G × K))), ts.length ≤ m →
      (∀ i j, B (q i).1 (q j).1 = first i j) →
      (∀ i j, D (q i).2 (q j).2 = second i j) →
      validNeighborPlan B D (indexedSignedDirections q) ts →
      HasCover (directionStep (productPairing B D) (signedNeighborPlan ts (indexedSignedDirections q)))
        (active (productPairing B D) (signedNeighborPlan ts (indexedSignedDirections q))) := by
  intro m
  induction m with
  | zero =>
    intro G K _ _ _ _ hG hK B D hAltB hAltD q ts hLen hCoreFirst hCoreSecond _
    cases ts with
    | nil => exact coreCover G K hG hK B D hAltB hAltD q hCoreFirst hCoreSecond
    | cons t ts => simp at hLen
  | succ m ih =>
    intro G K _ _ _ _ hG hK B D hAltB hAltD q ts hLen hCoreFirst hCoreSecond hValid
    cases ts with
    | nil => exact coreCover G K hG hK B D hAltB hAltD q hCoreFirst hCoreSecond
    | cons t ts =>
      obtain ⟨a,b,c⟩ := t
      let T := indexedSignedDirections q
      let S := signedNeighborPlan ts T
      have hLength : ts.length ≤ m := by simpa using hLen
      have hNegT : ∀ z ∈ T, -z ∈ T := by
        rintro _ ⟨i,rfl | rfl⟩
        · exact ⟨i,Or.inr rfl⟩
        · exact ⟨i,Or.inl (neg_neg _)⟩
      obtain ⟨hB,hC,hD,hE,hTail,hRest⟩ := hValid
      change HasCover (directionStep (productPairing B D) (adjoinSigned c (adjoinSigned a (adjoinSigned b S))))
        (active (productPairing B D) (adjoinSigned c (adjoinSigned a (adjoinSigned b S))))
      apply cover_product_with_two_neighbors_preserving hp hpo hG hK B D hAltB hAltD a b c S
        (signedNeighborPlan_neg ts T hNegT) hB (fun z hz => (hTail z hz).1) hC hD hE
        (fun z hz => (hTail z hz).2)
      intro L K' _ _ hAnn D' hAltD' f hNeg hFirst hSecond
      let B' := pullPairing B L.subtype
      have Tsub : T ⊆ S := subset_signedNeighborPlan ts T
      have hCore : f '' T = indexedSignedDirections (f ∘ q) :=
        image_indexed_signed_of_neg q f (fun i => hNeg _ (Tsub ⟨i,Or.inl rfl⟩))
      have hImage := image_signedNeighborPlan f ts T hNeg
      have valid := map_validNeighborPlan B D B' D' f T ts hRest hNeg hFirst hSecond
      rw [hCore] at hImage valid
      rw [hImage]
      refine ih L K' (fun x => Subtype.ext (hG x.1)) hAnn B' D'
        (fun x => hAltB x.1) hAltD' (f ∘ q) (ts.map (mapNeighborTriple f))
        (by simpa using hLength) ?_ ?_ valid
      · intro i j
        exact (hFirst _ (Tsub ⟨i,Or.inl rfl⟩) _ (Tsub ⟨j,Or.inl rfl⟩)).trans (hCoreFirst i j)
      · intro i j
        exact (hSecond _ (Tsub ⟨i,Or.inl rfl⟩) _ (Tsub ⟨j,Or.inl rfl⟩)).trans (hCoreSecond i j)

/-- Successive removal can end at any core whose cover follows from its
two pairing matrices. The projections keep both matrices unchanged. -/
theorem cover_product_with_neighbor_plan_of_core {G : Type u} {K : Type v}
    [AddCommGroup G] [AddCommGroup K] [Finite G] [Finite K] {p r l : ℕ}
    (hp : p.Prime) (hpo : p % 2 = 1)
    (hG : ∀ x : G, p • x = 0) (hK : ∀ y : K, r • y = 0)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ x, B x x = 0) (hAltD : ∀ x, D x x = 0)
    (q : Fin l → G × K) (ts : List (NeighborTriple (G × K)))
    (valid : validNeighborPlan B D (indexedSignedDirections q) ts)
    (coreCover : ∀ (G' : Type u) (K' : Type v) [AddCommGroup G'] [AddCommGroup K'] [Finite G'] [Finite K'],
      (∀ x : G', p • x = 0) → (∀ y : K', r • y = 0) →
      ∀ (B' : Pairing G' (ZMod p)) (D' : Pairing K' (ZMod r)),
      (∀ x, B' x x = 0) → (∀ x, D' x x = 0) →
      ∀ q' : Fin l → G' × K', (∀ i j, B' (q' i).1 (q' j).1 = B (q i).1 (q j).1) →
      (∀ i j, D' (q' i).2 (q' j).2 = D (q i).2 (q j).2) →
      HasCover (directionStep (productPairing B' D') (indexedSignedDirections q'))
        (active (productPairing B' D') (indexedSignedDirections q'))) :
    HasCover (directionStep (productPairing B D) (signedNeighborPlan ts (indexedSignedDirections q)))
      (active (productPairing B D) (signedNeighborPlan ts (indexedSignedDirections q))) :=
  cover_neighbor_plan_of_length hp hpo (fun i j => B (q i).1 (q j).1)
    (fun i j => D (q i).2 (q j).2) coreCover ts.length G K hG hK B D hAltB hAltD q ts le_rfl
    (fun _ _ => rfl) (fun _ _ => rfl) valid

/-- Any number of triples can be removed if each passes the local
two-neighbor conditions. Four arbitrary directions may remain at the end. -/
theorem cover_product_with_neighbor_plan {G : Type u} {K : Type v}
    [AddCommGroup G] [AddCommGroup K] [Finite G] [Finite K] {p r l : ℕ}
    (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r) (hpo : p % 2 = 1) (hro : r % 2 = 1)
    (hG : ∀ x : G, p • x = 0) (hK : ∀ y : K, r • y = 0)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ x, B x x = 0) (hAltD : ∀ x, D x x = 0)
    (q : Fin l → G × K) (hl : l ≤ 4) (ts : List (NeighborTriple (G × K)))
    (valid : validNeighborPlan B D (indexedSignedDirections q) ts) :
    HasCover (directionStep (productPairing B D) (signedNeighborPlan ts (indexedSignedDirections q)))
      (active (productPairing B D) (signedNeighborPlan ts (indexedSignedDirections q))) :=
  cover_product_with_neighbor_plan_of_core hp hpo hG hK B D hAltB hAltD q ts valid
    (by
      intro G' K' _ _ _ _ _ _ B' D' hB' hD' q' _ _
      exact cover_product_at_most_four hp hr cop hpo hro B' D' hB' hD' q' hl)

def neighborPlanFinset {X : Type*} [DecidableEq X] :
    List (NeighborTriple X) → Finset X → Finset X
  | [], T => T
  | t :: ts, T => insert t.2.2 (insert t.1 (insert t.2.1 (neighborPlanFinset ts T)))

private theorem signedDirectionsOfFinset_neighborPlanFinset {X : Type*} [DecidableEq X] [AddCommGroup X]
    (ts : List (NeighborTriple X)) (T : Finset X) :
    signedDirectionsOfFinset (neighborPlanFinset ts T) = signedNeighborPlan ts (signedDirectionsOfFinset T) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change signedDirectionsOfFinset (insert t.2.2 (insert t.1 (insert t.2.1 (neighborPlanFinset ts T)))) =
      adjoinSigned t.2.2 (adjoinSigned t.1 (adjoinSigned t.2.1 (signedNeighborPlan ts (signedDirectionsOfFinset T))))
    rw [signedDirectionsOfFinset_insert,signedDirectionsOfFinset_insert,signedDirectionsOfFinset_insert,ih]

open OMA.S_mo_482432

set_option maxHeartbeats 1500000 in
theorem matrix_values_bound_of_neighbor_plan_cover {p r l n : ℕ}
    (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r)
    (P Q : Finset (Vec (p*r) n)) (q : Fin l → Vec (p*r) n)
    (ts : List (NeighborTriple (Vec (p*r) n))) (hQ : Q = neighborPlanFinset ts (Finset.univ.image q))
    (cover : let F := vectorsCRT cop n
             let S := signedNeighborPlan (ts.map (mapNeighborTriple F)) (indexedSignedDirections (F ∘ q))
             let B := productPairing (matrixPairing : Pairing (Vec p n) (ZMod p))
               (matrixPairing : Pairing (Vec r n) (ZMod r))
             HasCover (directionStep B S) (active B S))
    (detect : ∀ x ∈ P, ∃ z ∈ Q, pairing x z ≠ 0) :
    P.card ≤ (values P Q).ncard := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero r := ⟨hr.ne_zero⟩
  let : NeZero (p*r) := ⟨mul_ne_zero hp.ne_zero hr.ne_zero⟩
  let F := vectorsCRT cop n
  let e := F.symm
  let B : Pairing (Vec p n) (ZMod p) := matrixPairing
  let D : Pairing (Vec r n) (ZMod r) := matrixPairing
  let S := signedNeighborPlan ts (indexedSignedDirections q)
  have hSigned : signedDirectionsOfFinset Q = S := by
    rw [hQ,signedDirectionsOfFinset_neighborPlanFinset,signed_image_indexed]
  apply matrix_values_bound_of_cover P Q S (fun x => by rw [← hSigned]; exact Iff.rfl) ?_ detect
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
    change HasCover (directionStep (productPairing B D) (e ⁻¹' S))
      (active (productPairing B D) (e ⁻¹' S))
    rw [hPre]
    have hImage := image_signedNeighborPlan F ts (indexedSignedDirections q) (fun x _ => map_neg F x)
    have hCore := image_indexed_signed_of_neg q F (fun i => map_neg F (q i))
    rw [hCore] at hImage
    change HasCover (directionStep (productPairing B D) (F '' S))
      (active (productPairing B D) (F '' S))
    rw [show F '' S = _ from hImage]
    exact cover

/-- The original inequality holds with arbitrarily many directions whenever
successive two-neighbor removals leave at most four directions. The local
conditions are tested on the two pairing matrices in CRT coordinates. -/
theorem mo_482432_two_prime_with_neighbor_plan {p r l n : ℕ}
    (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r) (hpo : p % 2 = 1) (hro : r % 2 = 1)
    (P Q : Finset (Vec (p*r) n)) (q : Fin l → Vec (p*r) n) (hl : l ≤ 4)
    (ts : List (NeighborTriple (Vec (p*r) n))) (hQ : Q = neighborPlanFinset ts (Finset.univ.image q))
    (valid : validNeighborPlan (matrixPairing : Pairing (Vec p n) (ZMod p))
      (matrixPairing : Pairing (Vec r n) (ZMod r)) (indexedSignedDirections (vectorsCRT cop n ∘ q))
      (ts.map (mapNeighborTriple (vectorsCRT cop n))))
    (detect : ∀ x ∈ P, ∃ z ∈ Q, pairing x z ≠ 0) :
    P.card ≤ (values P Q).ncard := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero r := ⟨hr.ne_zero⟩
  let F := vectorsCRT cop n
  apply matrix_values_bound_of_neighbor_plan_cover hp hr cop P Q q ts hQ ?_ detect
  exact cover_product_with_neighbor_plan hp hr cop hpo hro
    (fun x => funext (fun j => ZModModule.char_nsmul_eq_zero p (x j)))
    (fun x => funext (fun j => ZModModule.char_nsmul_eq_zero r (x j)))
    matrixPairing matrixPairing matrixPairing_alt matrixPairing_alt (F ∘ q) hl
    (ts.map (mapNeighborTriple F)) valid
end NonorthogonalSums

#print axioms NonorthogonalSums.cover_product_with_neighbor_plan
#print axioms NonorthogonalSums.mo_482432_two_prime_with_neighbor_plan
#print axioms NonorthogonalSums.cover_product_with_neighbor_plan_of_core
