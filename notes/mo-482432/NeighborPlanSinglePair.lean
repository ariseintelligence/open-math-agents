import NeighborPlan
import SinglePrimePairSupport

namespace NonorthogonalSums

universe u v

variable {G K : Type*} [AddCommGroup G] [AddCommGroup K] {p r : ℕ}

/-- Combine the two values of an alternating pairing by the Chinese
remainder equivalence. -/
noncomputable def crtProductPairing (cop : p.Coprime r)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r)) : Pairing (G × K) (ZMod (p*r)) :=
  revaluePairing (ZMod.chineseRemainder cop).symm.toAddEquiv.toAddMonoidHom (productPairing B D)

theorem crtProductPairing_values (cop : p.Coprime r)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r)) (x y : G × K) :
    ZMod.chineseRemainder cop (crtProductPairing cop B D x y) = productPairing B D x y :=
  (ZMod.chineseRemainder cop).apply_symm_apply _

theorem crtProductPairing_alt (cop : p.Coprime r)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ x, B x x = 0) (hAltD : ∀ x, D x x = 0) (x : G × K) :
    crtProductPairing cop B D x x = 0 := by
  apply (ZMod.chineseRemainder cop).injective
  rw [crtProductPairing_values,map_zero]
  exact Prod.ext (hAltB x.1) (hAltD x.2)

theorem cover_product_of_crtProductPairing (cop : p.Coprime r)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r)) (S : Set (G × K))
    (h : HasCover (directionStep (crtProductPairing cop B D) S)
      (active (crtProductPairing cop B D) S)) :
    HasCover (directionStep (productPairing B D) S) (active (productPairing B D) S) := by
  apply cover_via_zero_equiv (AddEquiv.refl (G × K)) (crtProductPairing cop B D) (productPairing B D) S ?_ h
  intro x y
  constructor
  · intro hz
    change productPairing B D x y = 0
    rw [← crtProductPairing_values cop B D,hz,map_zero]
  · intro hz
    apply (ZMod.chineseRemainder cop).injective
    rw [crtProductPairing_values,map_zero]
    exact hz

set_option maxHeartbeats 950000 in
theorem cover_product_with_single_second_pair [Finite G] [Finite K] {I : Type*} [Fintype I]
    (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r) (hpo : p % 2 = 1) (hro : r % 2 = 1)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ x, B x x = 0) (hAltD : ∀ x, D x x = 0)
    (q : I → G × K) (a b : I)
    (hSecond : ∀ i j, j ≠ a → j ≠ b → D (q i).2 (q j).2 = 0) :
    HasCover (directionStep (productPairing B D) (indexedSignedDirections q))
      (active (productPairing B D) (indexedSignedDirections q)) := by
  classical
  let outside := ((Finset.univ : Finset I).erase a).erase b
  let T := outside.image q
  have hWhole : insert (q a) (insert (q b) T) = Finset.univ.image q := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_image_of_mem q (Finset.mem_univ _)
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_image_of_mem q (Finset.mem_univ _)
      exact Finset.image_mono q (Finset.subset_univ _) hx
    · rintro hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      by_cases ha : i = a
      · exact Finset.mem_insert.mpr (Or.inl (congrArg q ha))
      by_cases hb : i = b
      · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl (congrArg q hb)))
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem q (Finset.mem_erase.mpr
          ⟨hb,Finset.mem_erase.mpr ⟨ha,Finset.mem_univ _⟩⟩)))
  apply cover_product_of_crtProductPairing cop B D
  rw [← signed_image_indexed,← hWhole]
  apply cover_single_second_pair_support hp hr cop hpo hro (crtProductPairing cop B D)
    (crtProductPairing_alt cop B D hAltB hAltD) (q a) (q b) T
  intro x hx y hy
  rw [hWhole] at hx
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
  rw [crtProductPairing_values]
  exact hSecond i j (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    (Finset.mem_erase.mp hj).1

theorem cover_product_with_neighbor_plan_over_single_pair {V : Type u} {W : Type v}
    [AddCommGroup V] [AddCommGroup W] [Finite V] [Finite W] {l : ℕ}
    (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r) (hpo : p % 2 = 1) (hro : r % 2 = 1)
    (hG : ∀ x : V, p • x = 0) (hK : ∀ y : W, r • y = 0)
    (B : Pairing V (ZMod p)) (D : Pairing W (ZMod r))
    (hAltB : ∀ x, B x x = 0) (hAltD : ∀ x, D x x = 0)
    (q : Fin l → V × W) (ts : List (NeighborTriple (V × W)))
    (valid : validNeighborPlan B D (indexedSignedDirections q) ts)
    (a b : Fin l) (hSecond : ∀ i j, j ≠ a → j ≠ b → D (q i).2 (q j).2 = 0) :
    HasCover (directionStep (productPairing B D) (signedNeighborPlan ts (indexedSignedDirections q)))
      (active (productPairing B D) (signedNeighborPlan ts (indexedSignedDirections q))) := by
  apply cover_product_with_neighbor_plan_of_core hp hpo hG hK B D hAltB hAltD q ts valid
  intro V' W' _ _ _ _ _ _ B' D' hAltB' hAltD' q' _ second
  apply cover_product_with_single_second_pair hp hr cop hpo hro B' D' hAltB' hAltD' q' a b
  intro i j ha hb
  exact (second i j).trans (hSecond i j ha hb)

open OMA.S_mo_482432

/-- An arbitrary number of eligible two-neighbor removals can end in a
family whose second-prime pairings are confined to one pair. -/
theorem mo_482432_two_prime_with_neighbor_plan_over_single_pair {l n : ℕ}
    (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r) (hpo : p % 2 = 1) (hro : r % 2 = 1)
    (P Q : Finset (Vec (p*r) n)) (q : Fin l → Vec (p*r) n)
    (ts : List (NeighborTriple (Vec (p*r) n))) (hQ : Q = neighborPlanFinset ts (Finset.univ.image q))
    (valid : validNeighborPlan (matrixPairing : Pairing (Vec p n) (ZMod p))
      (matrixPairing : Pairing (Vec r n) (ZMod r)) (indexedSignedDirections (vectorsCRT cop n ∘ q))
      (ts.map (mapNeighborTriple (vectorsCRT cop n))))
    (a b : Fin l)
    (hSecond : ∀ i j, j ≠ a → j ≠ b → (ZMod.chineseRemainder cop (pairing (q i) (q j))).2 = 0)
    (detect : ∀ x ∈ P, ∃ z ∈ Q, pairing x z ≠ 0) :
    P.card ≤ (values P Q).ncard := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero r := ⟨hr.ne_zero⟩
  let F := vectorsCRT cop n
  apply matrix_values_bound_of_neighbor_plan_cover hp hr cop P Q q ts hQ ?_ detect
  apply cover_product_with_neighbor_plan_over_single_pair hp hr cop hpo hro
    (fun x => funext (fun j => ZModModule.char_nsmul_eq_zero p (x j)))
    (fun x => funext (fun j => ZModModule.char_nsmul_eq_zero r (x j)))
    matrixPairing matrixPairing matrixPairing_alt matrixPairing_alt
    (F ∘ q) (ts.map (mapNeighborTriple F)) valid a b
  intro i j ha hb
  exact (congrArg Prod.snd (vectorsCRT_pairing cop (q i) (q j))).symm.trans (hSecond i j ha hb)

end NonorthogonalSums

#print axioms NonorthogonalSums.cover_product_with_single_second_pair
#print axioms NonorthogonalSums.cover_product_with_neighbor_plan_over_single_pair
#print axioms NonorthogonalSums.mo_482432_two_prime_with_neighbor_plan_over_single_pair
