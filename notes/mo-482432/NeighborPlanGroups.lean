import NeighborPlan
import OrthogonalCovers

namespace NonorthogonalSums

universe u v

set_option maxHeartbeats 1300000 in
theorem cover_product_small_orthogonal_groups {G K I : Type*}
    [AddCommGroup G] [AddCommGroup K] [Finite G] [Finite K] {p r l : ℕ}
    (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r) (hpo : p % 2 = 1) (hro : r % 2 = 1)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ x, B x x = 0) (hAltD : ∀ x, D x x = 0)
    (q : Fin l → G × K) (group : Fin l → I)
    (hSize : ∀ g, Nat.card {i : Fin l // group i = g} ≤ 4)
    (hOrth : ∀ i j, group i ≠ group j → B (q i).1 (q j).1 = 0 ∧ D (q i).2 (q j).2 = 0) :
    HasCover (directionStep (productPairing B D) (indexedSignedDirections q))
      (active (productPairing B D) (indexedSignedDirections q)) := by
  classical
  let part (g : I) : Set (G × K) := indexedSignedDirections (fun i : {i : Fin l // group i = g} => q i.1)
  have hUnion : (⋃ g, part g) = indexedSignedDirections q := by
    ext x
    constructor
    · intro hx
      obtain ⟨g,i,hi⟩ := Set.mem_iUnion.mp hx
      exact ⟨i.1,hi⟩
    · rintro ⟨i,hi⟩
      exact Set.mem_iUnion.mpr ⟨group i,⟨⟨i,rfl⟩,hi⟩⟩
  rw [← hUnion]
  apply cover_orthogonal_iUnion (productPairing B D) part
  · intro g h hg x hx y hy
    have hPair (a : {i : Fin l // group i = g}) (b : {i : Fin l // group i = h}) :
        productPairing B D (q a.1) (q b.1) = 0 := by
      have he := hOrth a.1 b.1 (by rw [a.2,b.2]; exact hg)
      exact Prod.ext he.1 he.2
    rcases hx with ⟨a,rfl | rfl⟩ <;> rcases hy with ⟨b,rfl | rfl⟩ <;>
      simpa only [map_neg,AddMonoidHom.neg_apply,neg_eq_zero] using hPair a b
  · intro g
    let J := {i : Fin l // group i = g}
    let : Fintype J := Fintype.ofFinite J
    let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
    have hCard : Fintype.card J ≤ 4 := by simpa only [Nat.card_eq_fintype_card] using hSize g
    have hEq : part g = indexedSignedDirections (fun i => q (e i).1) := by
      ext x
      constructor
      · rintro ⟨i,hi⟩
        exact ⟨e.symm i,by simpa only [e.apply_symm_apply] using hi⟩
      · rintro ⟨i,hi⟩
        exact ⟨e i,hi⟩
    rw [hEq]
    exact cover_product_at_most_four hp hr cop hpo hro B D hAltB hAltD (fun i => q (e i).1) hCard

/-- Successive two-neighbor removal can leave a core of any size, provided
the core is a union of mutually orthogonal groups of at most four directions. -/
theorem cover_product_with_neighbor_plan_over_groups {G : Type u} {K : Type v} {I : Type*}
    [AddCommGroup G] [AddCommGroup K] [Finite G] [Finite K] {p r l : ℕ}
    (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r) (hpo : p % 2 = 1) (hro : r % 2 = 1)
    (hG : ∀ x : G, p • x = 0) (hK : ∀ y : K, r • y = 0)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ x, B x x = 0) (hAltD : ∀ x, D x x = 0)
    (q : Fin l → G × K) (ts : List (NeighborTriple (G × K)))
    (valid : validNeighborPlan B D (indexedSignedDirections q) ts)
    (group : Fin l → I)
    (hSize : ∀ g, Nat.card {i : Fin l // group i = g} ≤ 4)
    (hOrth : ∀ i j, group i ≠ group j → B (q i).1 (q j).1 = 0 ∧ D (q i).2 (q j).2 = 0) :
    HasCover (directionStep (productPairing B D) (signedNeighborPlan ts (indexedSignedDirections q)))
      (active (productPairing B D) (signedNeighborPlan ts (indexedSignedDirections q))) := by
  apply cover_product_with_neighbor_plan_of_core hp hpo hG hK B D hAltB hAltD q ts valid
  intro G' K' _ _ _ _ _ _ B' D' hAltB' hAltD' q' first second
  apply cover_product_small_orthogonal_groups hp hr cop hpo hro B' D' hAltB' hAltD' q' group hSize
  intro i j he
  exact ⟨(first i j).trans (hOrth i j he).1,(second i j).trans (hOrth i j he).2⟩

open OMA.S_mo_482432

theorem mo_482432_two_prime_with_neighbor_plan_over_groups {p r l n : ℕ} {I : Type*}
    (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r) (hpo : p % 2 = 1) (hro : r % 2 = 1)
    (P Q : Finset (Vec (p*r) n)) (q : Fin l → Vec (p*r) n)
    (ts : List (NeighborTriple (Vec (p*r) n))) (hQ : Q = neighborPlanFinset ts (Finset.univ.image q))
    (valid : validNeighborPlan (matrixPairing : Pairing (Vec p n) (ZMod p))
      (matrixPairing : Pairing (Vec r n) (ZMod r)) (indexedSignedDirections (vectorsCRT cop n ∘ q))
      (ts.map (mapNeighborTriple (vectorsCRT cop n))))
    (group : Fin l → I) (hSize : ∀ g, Nat.card {i : Fin l // group i = g} ≤ 4)
    (hOrth : ∀ i j, group i ≠ group j → pairing (q i) (q j) = 0)
    (detect : ∀ x ∈ P, ∃ z ∈ Q, pairing x z ≠ 0) :
    P.card ≤ (values P Q).ncard := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero r := ⟨hr.ne_zero⟩
  let F := vectorsCRT cop n
  apply matrix_values_bound_of_neighbor_plan_cover hp hr cop P Q q ts hQ ?_ detect
  apply cover_product_with_neighbor_plan_over_groups hp hr cop hpo hro
    (fun x => funext (fun j => ZModModule.char_nsmul_eq_zero p (x j)))
    (fun x => funext (fun j => ZModModule.char_nsmul_eq_zero r (x j)))
    matrixPairing matrixPairing matrixPairing_alt matrixPairing_alt
    (F ∘ q) (ts.map (mapNeighborTriple F)) valid group hSize
  intro i j he
  have h := vectorsCRT_pairing cop (q i) (q j)
  change ZMod.chineseRemainder cop (pairing (q i) (q j)) =
    productPairing matrixPairing matrixPairing (F (q i)) (F (q j)) at h
  rw [hOrth i j he,map_zero] at h
  exact ⟨(congrArg Prod.fst h).symm,(congrArg Prod.snd h).symm⟩

end NonorthogonalSums

#print axioms NonorthogonalSums.cover_product_small_orthogonal_groups
#print axioms NonorthogonalSums.cover_product_with_neighbor_plan_over_groups
#print axioms NonorthogonalSums.mo_482432_two_prime_with_neighbor_plan_over_groups
