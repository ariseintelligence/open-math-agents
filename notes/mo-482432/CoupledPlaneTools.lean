import TwoAxisLane

namespace NonorthogonalSums

theorem HasCover.of_swap_images {G I : Type*} (R : G → G → Prop) (A : Set I)
    (f g : I → G) (hf : Function.Injective f) (hg : Set.InjOn g A)
    (hDis : Disjoint (f '' A) (g '' A))
    (hForward : ∀ z ∈ A,R (f z) (g z)) (hBack : ∀ z ∈ A,R (g z) (f z)) :
    HasCover R (f '' A ∪ g '' A) := by
  let block (z : A) : Set G := {f z.1,g z.1}
  have hSet : (⋃ z, block z) = f '' A ∪ g '' A := by
    ext x
    constructor
    · intro hx
      obtain ⟨z,hz⟩ := Set.mem_iUnion.mp hx
      rcases hz with h | h
      · exact Or.inl ⟨z.1,z.2,h.symm⟩
      · exact Or.inr ⟨z.1,z.2,(Set.mem_singleton_iff.mp h).symm⟩
    · rintro (⟨z,hz,rfl⟩ | ⟨z,hz,rfl⟩)
      · exact Set.mem_iUnion.mpr ⟨⟨z,hz⟩,Or.inl rfl⟩
      · exact Set.mem_iUnion.mpr ⟨⟨z,hz⟩,Or.inr rfl⟩
  rw [← hSet]
  apply HasCover.iUnion_of_disjoint (S := block) (fun z =>
    HasCover.swap (hForward z.1 z.2) (hBack z.1 z.2))
  intro i j h
  apply Set.disjoint_left.mpr
  intro x hx hy
  change x = f i.1 ∨ x = g i.1 at hx
  change x = f j.1 ∨ x = g j.1 at hy
  rcases hx with rfl | rfl
  · rcases hy with he | he
    · exact h (Subtype.ext (hf he))
    · exact Set.disjoint_left.mp hDis ⟨i.1,i.2,rfl⟩ ⟨j.1,j.2,he.symm⟩
  · rcases hy with he | he
    · exact Set.disjoint_left.mp hDis ⟨j.1,j.2,he.symm⟩ ⟨i.1,i.2,rfl⟩
    · exact h (Subtype.ext (hg i.2 j.2 he))

theorem cover_shift_with_left_fixed {S L Y : Type*}
    [AddCommGroup S] [AddCommGroup L] [AddCommGroup Y]
    (w : S) (v : Y) (keep : L → S × Y → Prop)
    (h : ∀ l, HasCover (signedShift (w,v)) {x | keep l x}) :
    HasCover (signedShift (w,(0,v))) {x : S × (L × Y) | keep x.2.1 (x.1,x.2.2)} := by
  let e (l : L) (x : S × Y) : S × (L × Y) := (x.1,(l,x.2))
  let A (l : L) := e l '' {x | keep l x}
  have hSet : (⋃ l, A l) = {x : S × (L × Y) | keep x.2.1 (x.1,x.2.2)} := by
    ext x
    constructor
    · intro hx
      obtain ⟨l,z,hz,rfl⟩ := Set.mem_iUnion.mp hx
      exact hz
    · intro hx
      exact Set.mem_iUnion.mpr ⟨x.2.1,(x.1,x.2.2),hx,rfl⟩
  rw [← hSet]
  apply HasCover.iUnion_of_disjoint (S := A)
  · intro l
    apply (h l).image (e l)
    · intro x y he
      exact Prod.ext (congrArg (fun z : S × (L × Y) => z.1) he)
        (congrArg (fun z : S × (L × Y) => z.2.2) he)
    · intro x y he
      rcases he with rfl | rfl
      · left
        simp [e]
      · right
        simp [e]
  · intro i j hne
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,_,rfl⟩ ⟨y,_,he⟩
    exact hne (congrArg (fun z : S × (L × Y) => z.2.1) he).symm

theorem cover_punctured_horizontal {r : ℕ} [NeZero r] (hro : r % 2 = 1) :
    HasCover (signedShift ((1,0) : Grid r)) {x | x ≠ 0} := by
  let e (x : ZMod r) : Grid r := (x,0)
  let A := e '' {x : ZMod r | x ≠ 0}
  let B : Set (Grid r) := {x | x.2 ≠ 0}
  have hA : HasCover (signedShift ((1,0) : Grid r)) A := by
    apply (unit_cycle_single_hole hro (0 : ZMod r)).image e
    · intro x y h
      exact congrArg Prod.fst h
    · intro x y he
      rcases he with rfl | rfl
      · left
        simp [e]
      · right
        simp [e]
  have hB : HasCover (signedShift ((1,0) : Grid r)) B :=
    ⟨fun x => x + (1,0),fun x hx => by simpa only [B,Set.mem_ofPred_eq,Prod.snd_add,add_zero] using hx,
      fun x _ y _ h => add_right_cancel h,fun _ _ => Or.inl rfl⟩
  have hSet : A ∪ B = {x : Grid r | x ≠ 0} := by
    ext x
    constructor
    · rintro (⟨a,ha,rfl⟩ | hb) h
      · exact ha (congrArg Prod.fst h)
      · exact hb (congrArg Prod.snd h)
    · intro h
      by_cases hs : x.2 = 0
      · exact Or.inl ⟨x.1,fun h₁ => h (Prod.ext h₁ hs),Prod.ext rfl hs.symm⟩
      · exact Or.inr hs
  rw [← hSet]
  apply hA.union hB
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,_,rfl⟩ h
  exact h rfl

end NonorthogonalSums

#print axioms NonorthogonalSums.HasCover.of_swap_images
#print axioms NonorthogonalSums.cover_shift_with_left_fixed
#print axioms NonorthogonalSums.cover_punctured_horizontal
