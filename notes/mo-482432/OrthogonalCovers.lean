import ThreeDirectionsMO

namespace NonorthogonalSums

variable {G C I : Type*} [AddCommGroup G] [AddCommGroup C]

/-- Cross-orthogonal direction groups can each choose their own cover.
A move from one group preserves activity in every other group, so choosing
a group as a function of the active groups gives an injective global map. -/
theorem cover_orthogonal_iUnion (B : Pairing G C) (Q : I → Set G)
    (hOrth : ∀ i j, i ≠ j → ∀ q ∈ Q i, ∀ r ∈ Q j, B q r = 0)
    (hCover : ∀ i, HasCover (directionStep B (Q i)) (active B (Q i))) :
    HasCover (directionStep B (⋃ i, Q i)) (active B (⋃ i, Q i)) := by
  classical
  choose f hf ht hm using hCover
  let A (x : G) : Set I := {i | x ∈ active B (Q i)}
  let pick (S : Set I) : Option I := if h : S.Nonempty then some (Classical.choose h) else none
  let F (x : G) : G := (pick (A x)).elim x (fun i => f i x)
  have hActive (x : G) : x ∈ active B (⋃ i, Q i) ↔ (A x).Nonempty := by
    constructor
    · rintro ⟨q,hq,hb⟩
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hq
      exact ⟨i,⟨q,hi,hb⟩⟩
    · rintro ⟨i,q,hq,hb⟩
      exact ⟨q,Set.mem_iUnion.mpr ⟨i,hq⟩,hb⟩
  have hInvariant (i : I) (x : G) (hx : x ∈ active B (Q i)) :
      A (f i x) = A x := by
    ext j
    change f i x ∈ active B (Q j) ↔ x ∈ active B (Q j)
    by_cases h : i = j
    · subst j
      exact iff_of_true (hf i hx) hx
    · obtain ⟨q,hq,_,he⟩ := hm i x hx
      have hSame (r : G) (hr : r ∈ Q j) : B (f i x) r = B x r := by
        rw [he,map_add,AddMonoidHom.add_apply,hOrth i j h q hq r hr,add_zero]
      constructor
      · rintro ⟨r,hr,hd⟩
        exact ⟨r,hr,by rwa [hSame r hr] at hd⟩
      · rintro ⟨r,hr,hd⟩
        exact ⟨r,hr,by rwa [hSame r hr]⟩
  have hSelect (x : G) (hx : x ∈ active B (⋃ i, Q i)) :
      ∃ i ∈ A x, pick (A x) = some i ∧ F x = f i x := by
    let h := (hActive x).mp hx
    let i := Classical.choose h
    have he : pick (A x) = some i := dif_pos h
    exact ⟨i,Classical.choose_spec h,he,by simp [F,he]⟩
  refine ⟨F,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,_,he⟩ := hSelect x hx
    exact (hActive _).mpr ⟨i,he ▸ hf i hi⟩
  · intro x hx y hy hxy
    obtain ⟨i,hi,hPickX,hxStep⟩ := hSelect x hx
    obtain ⟨j,hj,hPickY,hyStep⟩ := hSelect y hy
    rw [hxStep,hyStep] at hxy
    have hA : A x = A y :=
      (hInvariant i x hi).symm.trans ((congrArg A hxy).trans (hInvariant j y hj))
    have hSame : some i = some j := hPickX.symm.trans ((congrArg pick hA).trans hPickY)
    obtain rfl := Option.some.inj hSame
    exact ht i hi hj hxy
  · intro x hx
    obtain ⟨i,hi,_,he⟩ := hSelect x hx
    obtain ⟨q,hq,hb,hStep⟩ := hm i x hi
    exact ⟨q,Set.mem_iUnion.mpr ⟨i,hq⟩,hb,he.trans hStep⟩

open OMA.S_mo_482432

/-- The two-prime bound also covers arbitrary unions of mutually
orthogonal groups of signed triples. The number of direction groups and
the dimension are unrestricted. -/
theorem mo_482432_two_prime_orthogonal_triples {p r n : ℕ}
    (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r) (hpOdd : p % 2 = 1) (hrOdd : r % 2 = 1)
    (P Q : Finset (Vec (p*r) n)) (u v w : I → Vec (p*r) n)
    (hSigns : ∀ q, q ∈ (⋃ i, signedTriple (u i) (v i) (w i)) ↔
      ∃ z ∈ Q, q = z ∨ q = -z)
    (hOrth : ∀ i j, i ≠ j → ∀ q ∈ signedTriple (u i) (v i) (w i),
      ∀ z ∈ signedTriple (u j) (v j) (w j), pairing q z = 0)
    (detects : ∀ x ∈ P, ∃ q ∈ Q, pairing x q ≠ 0) :
    P.card ≤ (values P Q).ncard := by
  let : NeZero (p*r) := ⟨mul_ne_zero hp.ne_zero hr.ne_zero⟩
  exact matrix_values_bound_of_cover P Q _ hSigns
    (cover_orthogonal_iUnion matrixPairing _ hOrth
      (fun i => cover_matrix_signedTriple hp hr cop hpOdd hrOdd (u i) (v i) (w i))) detects

end NonorthogonalSums

#print axioms NonorthogonalSums.cover_orthogonal_iUnion
#print axioms NonorthogonalSums.mo_482432_two_prime_orthogonal_triples