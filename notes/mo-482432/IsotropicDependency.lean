import SmallDirectionFamilies

namespace NonorthogonalSums

variable {G C : Type*} [AddCommGroup G] [AddCommGroup C]

/-- An orthogonal family supplies the moves on every nonzero residual
slice of a linear dependence among direction tests. On the zero slice,
only the retained directions are needed. -/
theorem cover_adjoin_of_isotropic_dependency
    (B : Pairing G C) (alt : ∀ x,B x x = 0)
    (S T : Set G) (hST : S ⊆ T) (u delta : G)
    (hOrth : ∀ v ∈ S,∀ w ∈ S,B v w = 0) (hu : ∀ w ∈ S,B u w = 0)
    (hDelta : ∀ w ∈ adjoinSigned u T,B w delta = 0)
    (hTests : ∀ x,(∀ w ∈ S,B x w = 0) → B x u = B x delta)
    (hCover : HasCover (directionStep B T) (active B T)) :
    HasCover (directionStep B (adjoinSigned u T)) (active B (adjoinSigned u T)) := by
  classical
  let Q := adjoinSigned u T
  let U := insert u S
  let A : Set G := {x | x ∈ active B T ∧ B x delta = 0}
  let D : Set G := {x | B x delta ≠ 0}
  have hTQ : T ⊆ Q := fun _ h => Or.inl h
  have hUQ : U ⊆ Q := by
    intro w hw
    rcases Set.mem_insert_iff.mp hw with rfl | hw
    · exact Or.inr (Or.inl rfl)
    · exact hTQ (hST hw)
  have hTestMove (x y : G) (h : directionStep B Q x y) : B y delta = B x delta := by
    obtain ⟨w,hw,_,rfl⟩ := h
    rw [map_add,AddMonoidHom.add_apply,hDelta w hw,add_zero]
  have transfer (V : Set G) (hV : V ⊆ Q) (x y : G)
      (h : directionStep B V x y) : directionStep B Q x y := by
    obtain ⟨w,hw,hb,he⟩ := h
    exact ⟨w,hV hw,hb,he⟩
  have hLeft : HasCover (directionStep B Q) A := by
    obtain ⟨f,hf,hi,hs⟩ := hCover
    let move (x : G) (hx : x ∈ A) := transfer T hTQ x (f x) (hs x hx.1)
    exact ⟨f,fun x hx => ⟨hf hx.1,(hTestMove x (f x) (move x hx)).trans hx.2⟩,
      fun _ hx _ hy he => hi hx.1 hy.1 he,move⟩
  have hAll (x : G) (hx : x ∈ D) : x ∈ active B U := by
    by_contra hInactive
    have hs (w : G) (hw : w ∈ U) : B x w = 0 := by
      by_contra hn
      exact hInactive ⟨w,hw,hn⟩
    exact hx ((hTests x (fun w hw => hs w (Set.mem_insert_of_mem u hw))).symm.trans
      (hs u (Set.mem_insert u S)))
  have hIsotropic : ∀ v ∈ U,∀ w ∈ U,B v w = 0 := by
    intro v hv w hw
    rcases Set.mem_insert_iff.mp hv with hvEq | hv' <;>
      rcases Set.mem_insert_iff.mp hw with hwEq | hw'
    · rw [hvEq,hwEq]
      exact alt u
    · rw [hvEq]
      exact hu w hw'
    · rw [hwEq,pairing_skew B alt v u,hu v hv',neg_zero]
    · exact hOrth v hv' w hw'
  have hRight : HasCover (directionStep B Q) D := by
    obtain ⟨f,_,hi,hs⟩ := isotropic_cover B U hIsotropic
    let move (x : G) (hx : x ∈ D) := transfer U hUQ x (f x) (hs x (hAll x hx))
    exact ⟨f,fun x hx he => hx ((hTestMove x (f x) (move x hx)).symm.trans he),
      fun x hx y hy he => hi (hAll x hx) (hAll y hy) he,move⟩
  have hActive (x : G) (hx0 : B x delta = 0) (hNonzero : B x u ≠ 0) : x ∈ active B T := by
    by_contra hInactive
    apply hNonzero
    refine (hTests x (fun w hw => ?_)).trans hx0
    by_contra hn
    exact hInactive ⟨w,hST hw,hn⟩
  have hUnion : active B Q = A ∪ D := by
    ext x
    constructor
    · intro hx
      by_cases h : B x delta = 0
      · apply Or.inl
        refine ⟨?_,h⟩
        obtain ⟨w,hw | rfl | rfl,hn⟩ := hx
        · exact ⟨w,hw,hn⟩
        · exact hActive x h hn
        · exact hActive x h (by simpa only [map_neg,neg_ne_zero] using hn)
      · exact Or.inr h
    · rintro (hx | hx)
      · obtain ⟨w,hw,hn⟩ := hx.1
        exact ⟨w,hTQ hw,hn⟩
      · obtain ⟨w,hw,hn⟩ := hAll x hx
        exact ⟨w,hUQ hw,hn⟩
  rw [hUnion]
  exact hLeft.union hRight (Set.disjoint_left.mpr (fun _ ha hb => hb ha.2))

open OMA.S_mo_482432

set_option maxHeartbeats 900000 in
/-- A row dependence supported on mutually orthogonal directions
reduces the original problem to the four retained directions. -/
theorem mo_482432_five_with_isotropic_dependency {p r n : ℕ}
    (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r) (hpo : p % 2 = 1) (hro : r % 2 = 1)
    (P Q T : Finset (Vec (p*r) n)) (u v w : Vec (p*r) n)
    (hQ : Q = insert u T) (hSize : T.card ≤ 4) (hv : v ∈ T) (hw : w ∈ T)
    (huv : pairing u v = 0) (huw : pairing u w = 0) (hvw : pairing v w = 0)
    (a b : ℤ) (hRows : ∀ x ∈ Q,pairing x u = a • pairing x v + b • pairing x w)
    (hDetect : ∀ x ∈ P,∃ q ∈ Q,pairing x q ≠ 0) :
    P.card ≤ (values P Q).ncard := by
  classical
  let : NeZero (p*r) := ⟨mul_ne_zero hp.ne_zero hr.ne_zero⟩
  let B : Pairing (Vec (p*r) n) (ZMod (p*r)) := matrixPairing
  let A : Set (Vec (p*r) n) := {x | ∃ y ∈ T,x = y ∨ x = -y}
  let S : Set (Vec (p*r) n) := {v,w}
  let d := u - (a • v + b • w)
  have huQ : u ∈ Q := by rw [hQ]; exact Finset.mem_insert_self _ _
  have hTQ : T ⊆ Q := fun x hx => hQ.symm ▸ Finset.mem_insert_of_mem hx
  have hDir (x : Vec (p*r) n) : x ∈ adjoinSigned u A ↔ ∃ y ∈ Q,x = y ∨ x = -y := by
    constructor
    · rintro (⟨y,hy,he⟩ | he | he)
      · exact ⟨y,hTQ hy,he⟩
      · exact ⟨u,huQ,Or.inl he⟩
      · exact ⟨u,huQ,Or.inr he⟩
    · rintro ⟨y,hy,he⟩
      rw [hQ] at hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact Or.inr he
      · exact Or.inl ⟨y,hy,he⟩
  have hZero (x : Vec (p*r) n) (hx : x ∈ Q) : B x d = 0 := by
    have h : B x u = a • B x v + b • B x w := hRows x hx
    simp only [d,map_sub,map_add,map_zsmul,h,sub_self]
  have hS : S ⊆ A := by
    intro x hx
    rcases hx with rfl | rfl
    · exact ⟨_,hv,Or.inl rfl⟩
    · exact ⟨_,hw,Or.inl rfl⟩
  apply matrix_values_bound_of_cover P Q (adjoinSigned u A) hDir ?_ hDetect
  apply cover_adjoin_of_isotropic_dependency B matrixPairing_alt S A hS u d
  · intro x hx y hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact matrixPairing_alt _
    · exact hvw
    · rw [pairing_skew B matrixPairing_alt]
      exact neg_eq_zero.mpr hvw
    · exact matrixPairing_alt _
  · intro y hy
    rcases hy with rfl | rfl
    · exact huv
    · exact huw
  · intro x hx
    obtain ⟨y,hy,h | h⟩ := (hDir x).mp hx
    · rw [h]
      exact hZero y hy
    · rw [h,map_neg,AddMonoidHom.neg_apply,hZero y hy,neg_zero]
  · intro x h
    have hV : B x v = 0 := h v (Or.inl rfl)
    have hW : B x w = 0 := h w (Or.inr rfl)
    simp only [d,map_sub,map_add,map_zsmul,hV,hW,zsmul_zero,add_zero,sub_zero]
  · exact cover_zmod_small_signed_family hp hr cop hpo hro B matrixPairing_alt T hSize

end NonorthogonalSums

#print axioms NonorthogonalSums.cover_adjoin_of_isotropic_dependency
#print axioms NonorthogonalSums.mo_482432_five_with_isotropic_dependency
