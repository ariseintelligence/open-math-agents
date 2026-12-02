import AdaptiveNeighborPlan
import NeighborPlanCrossRank
import NeighborPlanGroups

namespace NonorthogonalSums

universe u v

namespace ProjectedTailCover

variable {G : Type u} {K : Type v} [AddCommGroup G] [AddCommGroup K] {p r l : ℕ}

theorem of_indexed_pairing_matrices (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (q : Fin l → G × K)
    (core : ∀ (V : Type u) (W : Type v) [AddCommGroup V] [AddCommGroup W] [Finite V] [Finite W],
      (∀ x : V, p • x = 0) → (∀ y : W, r • y = 0) →
      ∀ (B' : Pairing V (ZMod p)) (D' : Pairing W (ZMod r)),
      (∀ x, B' x x = 0) → (∀ x, D' x x = 0) →
      ∀ q' : Fin l → V × W, (∀ i j, B' (q' i).1 (q' j).1 = B (q i).1 (q j).1) →
      (∀ i j, D' (q' i).2 (q' j).2 = D (q i).2 (q j).2) →
      HasCover (directionStep (productPairing B' D') (indexedSignedDirections q'))
        (active (productPairing B' D') (indexedSignedDirections q'))) :
    ProjectedTailCover B D (indexedSignedDirections q) := by
  intro V W _ _ _ _ hP hR B' D' hAltB hAltD f negF first second
  have hS (i : Fin l) : q i ∈ indexedSignedDirections q := ⟨i,Or.inl rfl⟩
  rw [image_indexed_signed_of_neg q f (fun i => negF _ (hS i))]
  exact core V W hP hR B' D' hAltB hAltD (f ∘ q)
    (fun i j => first _ (hS i) _ (hS j)) (fun i j => second _ (hS i) _ (hS j))

theorem small_indexed (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r)
    (hpo : p % 2 = 1) (hro : r % 2 = 1) (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (q : Fin l → G × K) (hl : l ≤ 4) :
    ProjectedTailCover B D (indexedSignedDirections q) := by
  apply of_indexed_pairing_matrices B D q
  intro V W _ _ _ _ _ _ B' D' hAltB hAltD q' _ _
  exact cover_product_at_most_four hp hr cop hpo hro B' D' hAltB hAltD q' hl

theorem single_second_pair (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r)
    (hpo : p % 2 = 1) (hro : r % 2 = 1) (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (q : Fin l → G × K) (a b : Fin l)
    (hSecond : ∀ i j, j ≠ a → j ≠ b → D (q i).2 (q j).2 = 0) :
    ProjectedTailCover B D (indexedSignedDirections q) := by
  apply of_indexed_pairing_matrices B D q
  intro V W _ _ _ _ _ _ B' D' hAltB hAltD q' _ second
  exact cover_product_with_single_second_pair hp hr cop hpo hro B' D' hAltB hAltD q' a b
    (fun i j ha hb => (second i j).trans (hSecond i j ha hb))

theorem single_first_pair (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r)
    (hpo : p % 2 = 1) (hro : r % 2 = 1) (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (q : Fin l → G × K) (a b : Fin l)
    (hFirst : ∀ i j, j ≠ a → j ≠ b → B (q i).1 (q j).1 = 0) :
    ProjectedTailCover B D (indexedSignedDirections q) := by
  apply of_indexed_pairing_matrices B D q
  intro V W _ _ _ _ _ _ B' D' hAltB hAltD q' first _
  let qs : Fin l → W × V := Prod.swap ∘ q'
  have cover := cover_product_with_single_second_pair hr hp cop.symm hro hpo D' B' hAltD hAltB qs a b
    (fun i j ha hb => (first i j).trans (hFirst i j ha hb))
  have hc := cover_product_swap D' B' _ cover
  have hs : Prod.swap '' indexedSignedDirections qs = indexedSignedDirections q' := by
    rw [image_indexed_signed_of_neg qs Prod.swap (fun _ => rfl)]
    rfl
  rwa [hs] at hc

theorem orthogonal_groups {I : Type*} (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r)
    (hpo : p % 2 = 1) (hro : r % 2 = 1) (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (q : Fin l → G × K) (group : Fin l → I) (hSize : ∀ g, Nat.card {i : Fin l // group i = g} ≤ 4)
    (orth : ∀ i j, group i ≠ group j → B (q i).1 (q j).1 = 0 ∧ D (q i).2 (q j).2 = 0) :
    ProjectedTailCover B D (indexedSignedDirections q) := by
  apply of_indexed_pairing_matrices B D q
  intro V W _ _ _ _ _ _ B' D' hAltB hAltD q' first second
  exact cover_product_small_orthogonal_groups hp hr cop hpo hro B' D' hAltB hAltD q' group hSize
    (fun i j hij => ⟨(first i j).trans (orth i j hij).1,(second i j).trans (orth i j hij).2⟩)

theorem small_support_and_cross_rank {t : ℕ} (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r)
    (hpo : p % 2 = 1) (hro : r % 2 = 1) (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (q : Fin l → G × K) (support : Finset (Fin l)) (hSize : support.card + t ≤ 4)
    (hSecond : ∀ i j, j ∉ support → D (q i).2 (q j).2 = 0)
    (f g : Fin l → Fin t → ZMod p)
    (hFactor : ∀ i ∈ support, ∀ j ∉ support, B (q i).1 (q j).1 = ∑ k, f i k * g j k) :
    ProjectedTailCover B D (indexedSignedDirections q) := by
  apply of_indexed_pairing_matrices B D q
  intro V W _ _ _ _ _ _ B' D' hAltB hAltD q' first second
  exact cover_product_with_small_core_and_cross_rank hp hr cop hpo hro B' D' hAltB hAltD q' support hSize
    (fun i j hj => (second i j).trans (hSecond i j hj)) f g
    (fun i hi j hj => (first i j).trans (hFactor i hi j hj))

end ProjectedTailCover

open OMA.S_mo_482432

theorem mo_482432_two_prime_with_removal_plan {p r l n : ℕ}
    (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r) (hpo : p % 2 = 1) (hro : r % 2 = 1)
    (P Q : Finset (Vec (p*r) n)) (q : Fin l → Vec (p*r) n)
    (steps : List (NeighborRemoval (Vec (p*r) n)))
    (hQ : Q = removalPlanFinset steps (Finset.univ.image q))
    (valid : let F := vectorsCRT cop n
             validRemovalPlan (fun x y : Vec p n × Vec r n => matrixPairing x.1 y.1)
               (fun x y => matrixPairing x.2 y.2)
               (indexedSignedDirections (F ∘ q)) (steps.map (NeighborRemoval.map F)))
    (hl : l ≤ 4) (detect : ∀ x ∈ P, ∃ z ∈ Q, pairing x z ≠ 0) :
    P.card ≤ (values P Q).ncard :=
  mo_482432_two_prime_with_removal_plan_of_core hp hr cop hpo hro P Q q steps hQ valid
    (ProjectedTailCover.small_indexed hp hr cop hpo hro matrixPairing matrixPairing
      (vectorsCRT cop n ∘ q) hl) detect

/-- The removal plan can end in a family of arbitrary size whose nonzero
pairings at either one of the primes are confined to one pair. -/
theorem mo_482432_two_prime_with_removal_plan_over_single_pair {p r l n : ℕ}
    (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r) (hpo : p % 2 = 1) (hro : r % 2 = 1)
    (P Q : Finset (Vec (p*r) n)) (q : Fin l → Vec (p*r) n)
    (steps : List (NeighborRemoval (Vec (p*r) n)))
    (hQ : Q = removalPlanFinset steps (Finset.univ.image q))
    (valid : let F := vectorsCRT cop n
             validRemovalPlan (fun x y : Vec p n × Vec r n => matrixPairing x.1 y.1)
               (fun x y => matrixPairing x.2 y.2)
               (indexedSignedDirections (F ∘ q)) (steps.map (NeighborRemoval.map F)))
    (a b : Fin l)
    (hPair : (∀ i j, j ≠ a → j ≠ b →
        (ZMod.chineseRemainder cop (pairing (q i) (q j))).1 = 0) ∨
      (∀ i j, j ≠ a → j ≠ b →
        (ZMod.chineseRemainder cop (pairing (q i) (q j))).2 = 0))
    (detect : ∀ x ∈ P, ∃ z ∈ Q, pairing x z ≠ 0) :
    P.card ≤ (values P Q).ncard := by
  let F := vectorsCRT cop n
  apply mo_482432_two_prime_with_removal_plan_of_core hp hr cop hpo hro P Q q steps hQ valid ?_ detect
  rcases hPair with first | second
  · exact ProjectedTailCover.single_first_pair hp hr cop hpo hro matrixPairing matrixPairing (F ∘ q) a b
      (fun i j ha hb => (congrArg Prod.fst (vectorsCRT_pairing cop (q i) (q j))).symm.trans (first i j ha hb))
  · exact ProjectedTailCover.single_second_pair hp hr cop hpo hro matrixPairing matrixPairing (F ∘ q) a b
      (fun i j ha hb => (congrArg Prod.snd (vectorsCRT_pairing cop (q i) (q j))).symm.trans (second i j ha hb))

end NonorthogonalSums

#print axioms NonorthogonalSums.ProjectedTailCover.orthogonal_groups
#print axioms NonorthogonalSums.ProjectedTailCover.small_support_and_cross_rank
#print axioms NonorthogonalSums.mo_482432_two_prime_with_removal_plan
#print axioms NonorthogonalSums.mo_482432_two_prime_with_removal_plan_over_single_pair
