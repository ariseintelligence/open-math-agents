import CanonicalProfileRealization
import FourPrimeTheorem

namespace NonorthogonalSums

variable {G : Type*} [AddCommGroup G] {p r k : ℕ}

theorem cover_zmod_at_most_four
    (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r) (hpo : p % 2 = 1) (hro : r % 2 = 1)
    (B : Pairing G (ZMod (p*r))) (alt : ∀ x,B x x = 0) (q : Fin k → G) (hk : k ≤ 4) :
    HasCover (directionStep B (indexedSignedDirections q)) (active B (indexedSignedDirections q)) := by
  let : NeZero (p*r) := ⟨mul_ne_zero hp.ne_zero hr.ne_zero⟩
  apply cover_from_direction_matrix
  exact skew_profiles_of_bounded_original
    (fun X Y hY => mo_482432_two_prime_at_most_four hp hr cop hpo hro X Y (hY.trans hk))
    (fun i j => B (q i) (q j)) (fun i => alt (q i)) (fun i j => pairing_skew B alt (q i) (q j))

theorem cover_zmod_small_signed_family
    (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r) (hpo : p % 2 = 1) (hro : r % 2 = 1)
    (B : Pairing G (ZMod (p*r))) (alt : ∀ x,B x x = 0) (Q : Finset G) (hQ : Q.card ≤ 4) :
    HasCover (directionStep B {x | ∃ q ∈ Q,x = q ∨ x = -q})
      (active B {x | ∃ q ∈ Q,x = q ∨ x = -q}) := by
  classical
  let e := Fintype.equivFin {q // q ∈ Q}
  let q (i : Fin (Fintype.card {x // x ∈ Q})) : G := (e.symm i).1
  have hSize : Fintype.card {x // x ∈ Q} ≤ 4 := by simpa only [Fintype.card_coe] using hQ
  have hDir : indexedSignedDirections q = {x | ∃ z ∈ Q,x = z ∨ x = -z} := by
    ext x
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨q i,(e.symm i).2,hi⟩
    · rintro ⟨z,hz,he⟩
      exact ⟨e ⟨z,hz⟩,by simpa only [q,e.symm_apply_apply] using he⟩
  rw [← hDir]
  exact cover_zmod_at_most_four hp hr cop hpo hro B alt q hSize

open OMA.S_mo_482432

/-- The same bound holds for an arbitrary union of pairwise orthogonal
direction families when each family has at most four directions. -/
theorem mo_482432_two_prime_orthogonal_small_families {I : Type*} {n : ℕ}
    (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r) (hpo : p % 2 = 1) (hro : r % 2 = 1)
    (P Q : Finset (Vec (p*r) n)) (parts : I → Finset (Vec (p*r) n))
    (hQ : ∀ x,x ∈ Q ↔ ∃ i,x ∈ parts i) (hSmall : ∀ i,(parts i).card ≤ 4)
    (hOrth : ∀ i j,i ≠ j → ∀ x ∈ parts i,∀ y ∈ parts j,pairing x y = 0)
    (hDetect : ∀ x ∈ P,∃ z ∈ Q,pairing x z ≠ 0) :
    P.card ≤ (values P Q).ncard := by
  let : NeZero (p*r) := ⟨mul_ne_zero hp.ne_zero hr.ne_zero⟩
  let B : Pairing (Vec (p*r) n) (ZMod (p*r)) := matrixPairing
  let S (i : I) : Set (Vec (p*r) n) := {x | ∃ z ∈ parts i,x = z ∨ x = -z}
  apply matrix_values_bound_of_cover P Q (⋃ i,S i) ?_ ?_ hDetect
  · intro x
    constructor
    · intro hx
      obtain ⟨i,z,hz,h⟩ := Set.mem_iUnion.mp hx
      exact ⟨z,(hQ z).mpr ⟨i,hz⟩,h⟩
    · rintro ⟨z,hz,h⟩
      obtain ⟨i,hi⟩ := (hQ z).mp hz
      exact Set.mem_iUnion.mpr ⟨i,z,hi,h⟩
  · apply cover_orthogonal_iUnion B S
    · rintro i j hij x ⟨a,ha,he⟩ y ⟨b,hb,hf⟩
      have hz : B a b = 0 := hOrth i j hij a ha b hb
      rcases he with hx | hx <;> rcases hf with hy | hy <;> rw [hx,hy] <;>
        simpa only [map_neg,AddMonoidHom.neg_apply,neg_eq_zero] using hz
    · intro i
      exact cover_zmod_small_signed_family hp hr cop hpo hro B matrixPairing_alt (parts i) (hSmall i)

end NonorthogonalSums

#print axioms NonorthogonalSums.cover_zmod_at_most_four
#print axioms NonorthogonalSums.mo_482432_two_prime_orthogonal_small_families
