import NeighborPlanSinglePair
import CrossRankCovers

namespace NonorthogonalSums

universe u v

set_option maxHeartbeats 1200000 in
/-- A remaining family can have arbitrarily many directions outside the
second-prime support. Only the core and the rank of the first-prime cross
pairings count toward the established four-direction bound. -/
theorem cover_product_with_small_core_and_cross_rank {G K I : Type*}
    [AddCommGroup G] [AddCommGroup K] [Finite G] [Finite K] [Fintype I] [DecidableEq I]
    {p r t : ℕ} (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r) (hpo : p % 2 = 1) (hro : r % 2 = 1)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ x, B x x = 0) (hAltD : ∀ x, D x x = 0)
    (q : I → G × K) (support : Finset I) (hSize : support.card + t ≤ 4)
    (hSecond : ∀ i j, j ∉ support → D (q i).2 (q j).2 = 0)
    (f g : I → Fin t → ZMod p)
    (hFactor : ∀ i ∈ support, ∀ j ∉ support, B (q i).1 (q j).1 = ∑ k, f i k * g j k) :
    HasCover (directionStep (productPairing B D) (indexedSignedDirections q))
      (active (productPairing B D) (indexedSignedDirections q)) := by
  classical
  let outside : Finset I := Finset.univ \ support
  let A := support.image q
  let T := outside.image q
  have hWhole : A ∪ T = Finset.univ.image q := by
    change support.image q ∪ outside.image q = Finset.univ.image q
    rw [← Finset.image_union]
    congr 1
    ext i
    by_cases hi : i ∈ support <;> simp [outside,hi]
  have takeA (x : G × K) (hx : x ∈ A) : ∃ i ∈ support, q i = x :=
    Finset.mem_image.mp hx
  have takeT (x : G × K) (hx : x ∈ T) : ∃ i ∉ support, q i = x := by
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hx
    exact ⟨i,(Finset.mem_sdiff.mp hi).2,he⟩
  choose fromA hMemA hFromA using takeA
  choose fromT hMemT hFromT using takeT
  let a (x : G × K) : Fin t → ZMod p := if hx : x ∈ A then f (fromA x hx) else 0
  let b (x : G × K) : Fin t → ZMod p := if hx : x ∈ T then g (fromT x hx) else 0
  apply cover_product_of_crtProductPairing cop B D
  rw [← signed_image_indexed,← hWhole]
  refine cover_two_prime_small_core_and_cross_rank hp hr cop hpo hro (crtProductPairing cop B D)
    (crtProductPairing_alt cop B D hAltB hAltD) A T ?_ ?_ a b ?_
  · exact (Nat.add_le_add_right Finset.card_image_le _).trans hSize
  · intro x hx y hy
    rw [hWhole] at hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    rw [crtProductPairing_values]
    exact hSecond i j (Finset.mem_sdiff.mp hj).2
  · intro x hx y hy
    rw [crtProductPairing_values]
    change B x.1 y.1 = _
    simpa only [a,b,dif_pos hx,dif_pos hy,hFromA x hx,hFromT y hy] using
      hFactor (fromA x hx) (hMemA x hx) (fromT y hy) (hMemT y hy)

theorem cover_product_with_neighbor_plan_over_cross_rank {G : Type u} {K : Type v}
    [AddCommGroup G] [AddCommGroup K] [Finite G] [Finite K] {p r l t : ℕ}
    (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r) (hpo : p % 2 = 1) (hro : r % 2 = 1)
    (hG : ∀ x : G, p • x = 0) (hK : ∀ y : K, r • y = 0)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ x, B x x = 0) (hAltD : ∀ x, D x x = 0)
    (q : Fin l → G × K) (ts : List (NeighborTriple (G × K)))
    (valid : validNeighborPlan B D (indexedSignedDirections q) ts)
    (support : Finset (Fin l)) (hSize : support.card + t ≤ 4)
    (hSecond : ∀ i j, j ∉ support → D (q i).2 (q j).2 = 0)
    (f g : Fin l → Fin t → ZMod p)
    (hFactor : ∀ i ∈ support, ∀ j ∉ support, B (q i).1 (q j).1 = ∑ k, f i k * g j k) :
    HasCover (directionStep (productPairing B D) (signedNeighborPlan ts (indexedSignedDirections q)))
      (active (productPairing B D) (signedNeighborPlan ts (indexedSignedDirections q))) := by
  apply cover_product_with_neighbor_plan_of_core hp hpo hG hK B D hAltB hAltD q ts valid
  intro G' K' _ _ _ _ _ _ B' D' hAltB' hAltD' q' first second
  exact cover_product_with_small_core_and_cross_rank hp hr cop hpo hro B' D' hAltB' hAltD'
    q' support hSize (fun i j hj => (second i j).trans (hSecond i j hj)) f g
    (fun i hi j hj => (first i j).trans (hFactor i hi j hj))

open OMA.S_mo_482432

theorem mo_482432_two_prime_with_neighbor_plan_over_cross_rank {p r l t n : ℕ}
    (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r) (hpo : p % 2 = 1) (hro : r % 2 = 1)
    (P Q : Finset (Vec (p*r) n)) (q : Fin l → Vec (p*r) n)
    (ts : List (NeighborTriple (Vec (p*r) n))) (hQ : Q = neighborPlanFinset ts (Finset.univ.image q))
    (valid : validNeighborPlan (matrixPairing : Pairing (Vec p n) (ZMod p))
      (matrixPairing : Pairing (Vec r n) (ZMod r)) (indexedSignedDirections (vectorsCRT cop n ∘ q))
      (ts.map (mapNeighborTriple (vectorsCRT cop n))))
    (support : Finset (Fin l)) (hSize : support.card + t ≤ 4)
    (hSecond : ∀ i j, j ∉ support → (ZMod.chineseRemainder cop (pairing (q i) (q j))).2 = 0)
    (f g : Fin l → Fin t → ZMod p)
    (hFactor : ∀ i ∈ support, ∀ j ∉ support,
      (ZMod.chineseRemainder cop (pairing (q i) (q j))).1 = ∑ k, f i k * g j k)
    (detect : ∀ x ∈ P, ∃ z ∈ Q, pairing x z ≠ 0) :
    P.card ≤ (values P Q).ncard := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero r := ⟨hr.ne_zero⟩
  let F := vectorsCRT cop n
  apply matrix_values_bound_of_neighbor_plan_cover hp hr cop P Q q ts hQ ?_ detect
  exact cover_product_with_neighbor_plan_over_cross_rank hp hr cop hpo hro
    (fun x => funext (fun j => ZModModule.char_nsmul_eq_zero p (x j)))
    (fun x => funext (fun j => ZModModule.char_nsmul_eq_zero r (x j)))
    matrixPairing matrixPairing matrixPairing_alt matrixPairing_alt
    (F ∘ q) (ts.map (mapNeighborTriple F)) valid support hSize
    (fun i j hj => (congrArg Prod.snd (vectorsCRT_pairing cop (q i) (q j))).symm.trans (hSecond i j hj)) f g
    (fun i hi j hj => (congrArg Prod.fst (vectorsCRT_pairing cop (q i) (q j))).symm.trans (hFactor i hi j hj))

end NonorthogonalSums

#print axioms NonorthogonalSums.cover_product_with_small_core_and_cross_rank
#print axioms NonorthogonalSums.cover_product_with_neighbor_plan_over_cross_rank
#print axioms NonorthogonalSums.mo_482432_two_prime_with_neighbor_plan_over_cross_rank
