import ProfileRealization

namespace NonorthogonalSums

open OMA.S_mo_482432

variable {m k : ℕ}

private abbrev ThreeBlock (k : ℕ) := Fin k × Fin 3
private abbrev blockIndex : ThreeBlock k ≃ Fin (k * 3) := finProdFinEquiv

private def blockCoordinates (x : (Fin k → ZMod m) × (Fin k → ZMod m))
    (i : Fin k) : Fin 3 → ZMod m := ![x.1 i,x.2 i,-(x.1 i + x.2 i)]

/-- A symplectic coordinate pair occupies one zero-sum triple. The terms
between disjoint triples cancel in the original upper-triangular pairing. -/
def canonicalProfileEmbed (m k : ℕ) : ((Fin k → ZMod m) × (Fin k → ZMod m)) →+ Vec m (k*3) where
  toFun x a := blockCoordinates x (blockIndex.symm a).1 (blockIndex.symm a).2
  map_zero' := by
    ext a
    cases (blockIndex.symm a).2 using Fin.cases with
    | zero => simp [blockCoordinates]
    | succ i =>
        fin_cases i <;> simp [blockCoordinates]
  map_add' x y := by
    funext a
    obtain ⟨b,rfl⟩ := (blockIndex : ThreeBlock k ≃ Fin (k*3)).surjective a
    let t : ThreeBlock k := blockIndex.symm (blockIndex b)
    have ht : t = b := Equiv.symm_apply_apply _ _
    change blockCoordinates (x+y) t.1 t.2 = blockCoordinates x t.1 t.2 + blockCoordinates y t.1 t.2
    rw [ht]
    obtain ⟨i,c⟩ := b
    fin_cases c
    · simp [blockCoordinates]
    · simp [blockCoordinates]
    · simp [blockCoordinates]
      ring

@[simp]
private theorem canonicalProfileEmbed_block (x : (Fin k → ZMod m) × (Fin k → ZMod m))
    (i : Fin k) (a : Fin 3) :
    canonicalProfileEmbed m k x (blockIndex (i,a)) = blockCoordinates x i a := by
  change blockCoordinates x ((blockIndex : ThreeBlock k ≃ Fin (k*3)).symm
    (blockIndex (i,a))).1 _ = _
  rw [Equiv.symm_apply_apply]

theorem canonicalProfileEmbed_injective : Function.Injective (canonicalProfileEmbed m k) := by
  intro x y h
  apply Prod.ext <;> funext i
  · simpa [blockCoordinates] using congrFun h (blockIndex (i,0))
  · simpa [blockCoordinates] using congrFun h (blockIndex (i,1))

private def upperSign (m : ℕ) {n : ℕ} (a b : Fin n) : ZMod m :=
  if a < b then 1 else if b < a then -1 else 0

private theorem blockIndex_lt_of_lt {i j : Fin k} (h : i < j) (a b : Fin 3) :
    blockIndex (i,a) < blockIndex (j,b) := by
  change a.val + 3*i.val < b.val + 3*j.val
  have h' : i.val < j.val := h
  have ha := a.isLt
  omega

private theorem blockIndex_same_lt (i : Fin k) (a b : Fin 3) :
    blockIndex (i,a) < blockIndex (i,b) ↔ a < b := by
  change a.val + 3*i.val < b.val + 3*i.val ↔ a.val < b.val
  omega

private theorem canonical_pair_block (x y : (Fin k → ZMod m) × (Fin k → ZMod m))
    (i j : Fin k) :
    (∑ a : Fin 3, ∑ b : Fin 3, blockCoordinates x i a *
        upperSign m (blockIndex (i,a)) (blockIndex (j,b)) * blockCoordinates y j b) =
      if i = j then x.1 i * y.2 i - x.2 i * y.1 i else 0 := by
  rcases lt_trichotomy i j with h | rfl | h
  · have hh (a b : Fin 3) : upperSign m (blockIndex (i,a)) (blockIndex (j,b)) = 1 := by
      simp [upperSign,blockIndex_lt_of_lt h]
    simp [hh,h.ne,Fin.sum_univ_three,blockCoordinates]
    ring
  · have hh (a b : Fin 3) : upperSign m (blockIndex (i,a)) (blockIndex (i,b)) =
        upperSign m a b := by
      simp [upperSign,blockIndex_same_lt]
    simp only [hh]
    have h01 : (0 : Fin 3) < 1 := by decide
    have h02 : (0 : Fin 3) < 2 := by decide
    have h12 : (1 : Fin 3) < 2 := by decide
    simp [Fin.sum_univ_three,blockCoordinates,upperSign,h01,h02,h12]
    ring
  · have hh (a b : Fin 3) : upperSign m (blockIndex (i,a)) (blockIndex (j,b)) = -1 := by
      have H := blockIndex_lt_of_lt h b a
      simp [upperSign,H,not_lt_of_ge H.le]
    simp [hh,h.ne.symm,Fin.sum_univ_three,blockCoordinates]
    ring

theorem canonicalProfileEmbed_pairing (x y : (Fin k → ZMod m) × (Fin k → ZMod m)) :
    pairing (canonicalProfileEmbed m k x) (canonicalProfileEmbed m k y) =
      standardProfilePairing x y := by
  classical
  let e : ThreeBlock k ≃ Fin (k*3) := blockIndex
  let f i j := canonicalProfileEmbed m k x i * upperSign m i j * canonicalProfileEmbed m k y j
  change (∑ i, ∑ j, f i j) = _
  calc
    (∑ i, ∑ j, f i j) = (∑ i : ThreeBlock k, ∑ j, f (e i) j) :=
      (Equiv.sum_comp e (fun i => ∑ j, f i j)).symm
    _ = (∑ i : ThreeBlock k, ∑ j : ThreeBlock k, f (e i) (e j)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact (Equiv.sum_comp e (f (e i))).symm
    _ = (∑ i : Fin k, ∑ j : Fin k, ∑ a : Fin 3, ∑ b : Fin 3,
        blockCoordinates x i a * upperSign m (blockIndex (i,a)) (blockIndex (j,b)) *
          blockCoordinates y j b) := by
      simp only [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      simp only [f,e,canonicalProfileEmbed_block]
    _ = standardProfilePairing x y := by
      simp [canonical_pair_block,standardProfilePairing_apply]

/-- It suffices for the original bound to hold for at most as many
directions as there are profile coordinates. -/
theorem skew_profiles_of_bounded_original [NeZero m]
    (hBound : ∀ P Q : Finset (Vec m (k*3)), Q.card ≤ k →
      (∀ x ∈ P, ∃ q ∈ Q, pairing x q ≠ 0) → P.card ≤ (values P Q).ncard)
    (M : Fin k → Fin k → ZMod m) (hDiag : ∀ i,M i i = 0)
    (hSkew : ∀ i j,M i j = -M j i) :
    HasCover (profileStep M) {x : Fin k → ZMod m | x ≠ 0} := by
  classical
  let e := canonicalProfileEmbed m k
  let q (i : Fin k) := e (skewMatrixDirections M i)
  let T := indexedSignedDirections q
  let Q := Finset.univ.image q
  have hCard : Q.card ≤ k := Finset.card_image_le.trans (by simp)
  let B : Pairing (Vec m (k*3)) (ZMod m) := matrixPairing
  have hM : (fun i j => B (q i) (q j)) = M := by
    funext i j
    change pairing (e _) (e _) = _
    rw [canonicalProfileEmbed_pairing,skewMatrixDirections_pairing M hDiag hSkew]
  have hFull : Function.Surjective (directionProfile B q) := by
    intro z
    obtain ⟨x,hx⟩ := skewMatrixDirections_full M z
    refine ⟨e x,?_⟩
    funext i
    change pairing (e x) (e (skewMatrixDirections M i)) = z i
    rw [canonicalProfileEmbed_pairing]
    exact congrFun hx i
  rw [← hM]
  apply cover_of_surjective_profiles B matrixPairing_alt q hFull
  apply HasCover.of_hall
  · rintro x _ y ⟨v,hv,hd,rfl⟩
    have hZero : B v v = 0 := matrixPairing_alt v
    exact ⟨v,hv,by simpa only [map_add,AddMonoidHom.add_apply,hZero,add_zero] using hd⟩
  · intro P hP
    have hDetect : ∀ x ∈ P, ∃ z ∈ Q,pairing x z ≠ 0 := by
      intro x hx
      obtain ⟨v,⟨i,h | h⟩,hv⟩ := hP hx
      · subst v
        exact ⟨q i,Finset.mem_image_of_mem q (Finset.mem_univ i),hv⟩
      · subst v
        refine ⟨q i,Finset.mem_image_of_mem q (Finset.mem_univ i),?_⟩
        change B x (q i) ≠ 0
        simpa only [map_neg,neg_ne_zero] using hv
    let N := HasCover.neighbors (directionStep B T) P
    have hSub : values P Q ⊆ (N : Set (Vec m (k*3))) := by
      rintro x ⟨y,hy,v,hv,hd,h | h⟩
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,y,hy,q i,⟨i,Or.inl rfl⟩,hd,h⟩
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
        change B y (q i) ≠ 0 at hd
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,y,hy,-q i,⟨i,Or.inr rfl⟩,
            by simpa only [map_neg,neg_ne_zero] using hd,h.trans (sub_eq_add_neg _ _)⟩
    exact (hBound P Q hCard hDetect).trans (by simpa only [Set.ncard_coe_finset] using Set.ncard_le_ncard hSub)

/-- At every positive modulus, the original bound in all dimensions is
equivalent to the cover problem for every finite skew matrix. -/
theorem mo_482432_iff_skew_profiles (m : ℕ) (hm : 0 < m) :
    (∀ n (P Q : Finset (Vec m n)),
      (∀ x ∈ P, ∃ q ∈ Q, pairing x q ≠ 0) → P.card ≤ (values P Q).ncard) ↔
    (∀ k (M : Fin k → Fin k → ZMod m), (∀ i,M i i = 0) →
      (∀ i j,M i j = -M j i) → HasCover (profileStep M) {x : Fin k → ZMod m | x ≠ 0}) := by
  classical
  let : NeZero m := ⟨hm.ne'⟩
  constructor
  · intro h k M hDiag hSkew
    exact skew_profiles_of_bounded_original (fun P Q _ => h (k*3) P Q) M hDiag hSkew
  · intro h n P Q hDetect
    apply mo_482432_from_direction_matrix hm P Q ?_ hDetect
    let I := {q : Vec m n // q ∈ Q}
    let e := Fintype.equivFin I
    let N (i j : Fin (Fintype.card I)) := pairing (e.symm i).1 (e.symm j).1
    apply cover_of_profile_transport e (AddEquiv.refl _) _ N (by simp [N])
    apply h _ N
    · intro i
      exact matrixPairing_alt _
    · intro i j
      exact pairing_skew matrixPairing matrixPairing_alt _ _

end NonorthogonalSums

#print axioms NonorthogonalSums.canonicalProfileEmbed_injective
#print axioms NonorthogonalSums.canonicalProfileEmbed_pairing
#print axioms NonorthogonalSums.mo_482432_iff_skew_profiles
