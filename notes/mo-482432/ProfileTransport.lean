import PairingProfileCovers

namespace NonorthogonalSums

variable {I J C D : Type*} [AddCommGroup C] [AddCommGroup D]

/-- Relabeling the directions and transporting the values by an additive
equivalence preserve the profile matching problem. -/
theorem cover_of_profile_transport (e : I ≃ J) (φ : C ≃+ D)
    (M : I → I → C) (N : J → J → D)
    (hMatrix : ∀ i j, N (e i) (e j) = φ (M i j))
    (hCover : HasCover (profileStep N) {x : J → D | x ≠ 0}) :
    HasCover (profileStep M) {x : I → C | x ≠ 0} := by
  let F (x : J → D) (i : I) := φ.symm (x (e i))
  have inject : Function.Injective F := by
    intro x y he
    funext j
    obtain ⟨i,rfl⟩ := e.surjective j
    exact φ.symm.injective (congrFun he i)
  have onto : Function.Surjective F := by
    intro x
    refine ⟨fun j => φ (x (e.symm j)),?_⟩
    funext i
    simp [F]
  have h0 : F 0 = 0 := by funext i; simp [F]
  have hImage : F '' {x : J → D | x ≠ 0} = {x : I → C | x ≠ 0} := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩ he
      exact hy (inject (he.trans h0.symm))
    · intro hx
      obtain ⟨y,rfl⟩ := onto x
      exact ⟨y,fun hz => hx (hz ▸ h0),rfl⟩
  rw [← hImage]
  apply hCover.image F inject
  rintro x y ⟨j,hNZ,hStep⟩
  let i := e.symm j
  have hj : e i = j := e.apply_symm_apply j
  have hi : F x i ≠ 0 := by
    intro hz
    apply hNZ
    apply φ.symm.injective
    simpa [F,hj] using hz
  refine ⟨i,hi,?_⟩
  have hRow (k : I) : φ.symm (N j (e k)) = M i k := by
    rw [← hj,hMatrix,φ.symm_apply_apply]
  rcases hStep with h | h
  · left
    funext k
    simp only [F,h,Pi.add_apply,map_add,hRow]
  · right
    funext k
    simp only [F,h,Pi.sub_apply,map_sub,hRow]

/-- A unit rescales both the entries of the matrix and the profile
coordinates, leaving the matching problem equivalent. -/
theorem cover_of_profile_unit_rescaling {m : ℕ}
    (M : I → I → ZMod m) (a : (ZMod m)ˣ)
    (hCover : HasCover (profileStep (fun i j => (a : ZMod m) * M i j))
      {x : I → ZMod m | x ≠ 0}) :
    HasCover (profileStep M) {x : I → ZMod m | x ≠ 0} := by
  let φ : ZMod m ≃+ ZMod m :=
    { toFun := fun x => (a : ZMod m) * x
      invFun := fun x => (↑(a⁻¹) : ZMod m) * x
      left_inv := by intro x; simp [← mul_assoc]
      right_inv := by intro x; simp [← mul_assoc]
      map_add' := by intro x y; exact mul_add _ _ _ }
  exact cover_of_profile_transport (Equiv.refl _) φ M _ (fun _ _ => rfl) hCover

/-- Modulo 15, one nonzero order-three entry and one nonzero order-five
entry can be normalized at once by multiplying by a single unit. -/
theorem mod15_normalize_primary_values (x y : ZMod 15)
    (hx : x ≠ 0) (hx3 : 3 • x = 0) (hy : y ≠ 0) (hy5 : 5 • y = 0) :
    ∃ a : (ZMod 15)ˣ, (a : ZMod 15) * x = 5 ∧ (a : ZMod 15) * y = 3 := by
  have tabX : ∀ a : ZMod 15, a ≠ 0 → 3 • a = 0 → a = 5 ∨ a = 10 := by decide
  have tabY : ∀ b : ZMod 15, b ≠ 0 → 5 • b = 0 → b = 3 ∨ b = 6 ∨ b = 9 ∨ b = 12 := by decide
  rcases tabX x hx hx3 with rfl | rfl <;> rcases tabY y hy hy5 with rfl | rfl | rfl | rfl
  · exact ⟨1,by decide,by decide⟩
  · exact ⟨⟨13,7,by decide,by decide⟩,by decide,by decide⟩
  · exact ⟨⟨7,13,by decide,by decide⟩,by decide,by decide⟩
  · exact ⟨⟨4,4,by decide,by decide⟩,by decide,by decide⟩
  · exact ⟨⟨11,11,by decide,by decide⟩,by decide,by decide⟩
  · exact ⟨⟨8,2,by decide,by decide⟩,by decide,by decide⟩
  · exact ⟨⟨2,8,by decide,by decide⟩,by decide,by decide⟩
  · exact ⟨⟨14,14,by decide,by decide⟩,by decide,by decide⟩

end NonorthogonalSums

#print axioms NonorthogonalSums.cover_of_profile_transport
#print axioms NonorthogonalSums.cover_of_profile_unit_rescaling
#print axioms NonorthogonalSums.mod15_normalize_primary_values