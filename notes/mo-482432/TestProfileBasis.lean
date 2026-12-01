import IsotropicTestFamily

namespace NonorthogonalSums

/-- A finite family of tests on finitely many coordinates has a spanning
subfamily drawn from the given directions, of size at most the number of
coordinates. -/
theorem exists_spanning_test_subfamily {G I : Type*} [Fintype I]
    {p : ℕ} (hp : p.Prime) (T : Finset G) (profile : G → I → ZMod p) :
    ∃ S : Finset G, S ⊆ T ∧ S.card ≤ Fintype.card I ∧ ∀ x ∈ T,
      profile x ∈ Submodule.span (ZMod p) (profile '' (S : Set G)) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let D := profile '' (T : Set G)
  obtain ⟨basis,hBasis,hSize,hSpan,_⟩ := Submodule.exists_finset_span_eq_linearIndepOn (ZMod p) D
  have hRepresent (b : basis) : ∃ q ∈ T, profile q = b.1 := hBasis b.2
  choose q hq he using hRepresent
  let S := Finset.univ.image q
  have hSub : S ⊆ T := by
    intro x hx
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hx
    exact hq b
  have hSmall : S.card ≤ Fintype.card I := by
    calc
      S.card ≤ Fintype.card basis := Finset.card_image_le.trans (by simp)
      _ = basis.card := Fintype.card_coe _
      _ = Module.finrank (ZMod p) (Submodule.span (ZMod p) D) := hSize
      _ ≤ Module.finrank (ZMod p) (I → ZMod p) := Submodule.finrank_le _
      _ = Fintype.card I := Module.finrank_fintype_fun_eq_card _
  have hImage : profile '' (S : Set G) = (basis : Set (I → ZMod p)) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hy
      rw [he b]
      exact b.2
    · intro hx
      let b : basis := ⟨x,hx⟩
      exact ⟨q b,Finset.mem_image_of_mem q (Finset.mem_univ b),he b⟩
  refine ⟨S,hSub,hSmall,?_⟩
  intro x hx
  rw [hImage,hSpan]
  exact Submodule.subset_span ⟨x,hx,rfl⟩

end NonorthogonalSums

#print axioms NonorthogonalSums.exists_spanning_test_subfamily
