import Mathlib

namespace CofinitePositiveSubmonoids

open Set

variable {G : Type*} [Group G] [LinearOrder G]

/-- Every factorization of a gap has a gap among its two factors. -/
theorem interval_encard_le (S : Submonoid G) [MulLeftMono G] {x : G}
    (hx : x ∉ S) :
    (Icc 1 x).encard ≤ 2 * (Ici 1 \ (S : Set G)).encard := by
  let gaps := Ici (1 : G) \ (S : Set G)
  let other (z : G) := x * z⁻¹
  have hcover : Icc 1 x ⊆ gaps ∪ other '' gaps := by
    intro y hy
    by_cases hyS : y ∈ S
    · right
      have hz : 1 ≤ y⁻¹ * x := by
        simpa using mul_le_mul_right hy.2 y⁻¹
      have hgap : y⁻¹ * x ∉ S := by
        intro hzS
        apply hx
        simpa using S.mul_mem hyS hzS
      exact ⟨y⁻¹ * x, ⟨hz, hgap⟩, by simp [other]⟩
    · exact Or.inl ⟨hy.1, hyS⟩
  calc
    (Icc 1 x).encard ≤ (gaps ∪ other '' gaps).encard := encard_le_encard hcover
    _ ≤ gaps.encard + (other '' gaps).encard := encard_union_le _ _
    _ ≤ gaps.encard + gaps.encard := add_le_add_right (encard_image_le _ _) _
    _ = _ := (two_mul _).symm

/-- The possible gaps lie among the first k-1 strictly positive elements. -/
theorem bounded_initial_intervals (k : ℕ) :
    let allowed : Set G := {x | 1 < x ∧ (Icc 1 x).encard ≤ k}
    allowed.Finite ∧ allowed.ncard ≤ k - 1 := by
  let allowed : Set G := {x | 1 < x ∧ (Icc 1 x).encard ≤ k}
  let rank (x : G) := (Icc 1 x).ncard
  have hmono : StrictMonoOn rank allowed := by
    intro x hx y hy hxy
    apply ncard_lt_ncard _ (finite_of_encard_le_coe hy.2)
    apply lt_of_le_not_ge
    · exact Icc_subset_Icc_right hxy.le
    · intro hsub
      exact (not_le_of_gt hxy) (hsub ⟨hy.1.le, le_rfl⟩).2
  have hrank : ∀ x ∈ allowed, rank x ∈ Icc (2 : ℕ) k := by
    intro x hx
    obtain ⟨hf, hc⟩ := encard_le_coe_iff_finite_ncard_le.mp hx.2
    refine ⟨?_, hc⟩
    have hpair : ({1, x} : Set G) ⊆ Icc 1 x := by
      intro y hy
      rcases mem_insert_iff.mp hy with rfl | hy
      · exact ⟨le_rfl, hx.1.le⟩
      · rw [mem_singleton_iff.mp hy]
        exact ⟨hx.1.le, le_rfl⟩
    have hcard := ncard_le_ncard hpair hf
    simpa [rank, ne_of_lt hx.1] using hcard
  have hf : (Icc (2 : ℕ) k).Finite := finite_Icc _ _
  refine ⟨(hf.subset (image_subset_iff.mpr hrank)).of_finite_image hmono.injOn, ?_⟩
  calc
    allowed.ncard ≤ (Icc 2 k).ncard := ncard_le_ncard_of_injOn rank hrank hmono.injOn hf
    _ = k - 1 := by rw [ncard_Icc_nat]; omega

/-- Any left-ordered group has at most (2g-1 choose g) submonoids of the
nonnegative cone with exactly g omissions. -/
theorem finite_submonoids_with_gaps [MulLeftMono G] (g : ℕ) :
    let family : Set (Submonoid G) := {S | (S : Set G) ⊆ Ici 1 ∧
      (Ici 1 \ (S : Set G)).encard = g}
    family.Finite ∧ family.ncard ≤ (2 * g - 1).choose g := by
  let family : Set (Submonoid G) := {S | (S : Set G) ⊆ Ici 1 ∧
    (Ici 1 \ (S : Set G)).encard = g}
  let gaps (S : Submonoid G) := Ici (1 : G) \ (S : Set G)
  let allowed : Set G := {x | 1 < x ∧ (Icc 1 x).encard ≤ (2 * g : ℕ)}
  let possible : Set (Set G) := {t ⊆ allowed | t.ncard = g}
  obtain ⟨ha, hca⟩ := bounded_initial_intervals (G := G) (2 * g)
  have hp : possible.Finite := ha.powerset.subset fun _ ht => ht.1
  have hmap : ∀ S ∈ family, gaps S ∈ possible := by
    intro S hS
    have hg : (gaps S).encard = g := hS.2
    refine ⟨?_, by rw [ncard_def, hg, ENat.toNat_natCast]⟩
    intro x hx
    have h := interval_encard_le S hx.2
    rw [hS.2] at h
    exact ⟨lt_of_le_of_ne hx.1 (fun heq => hx.2 (heq ▸ S.one_mem)),
      by exact_mod_cast h⟩
  have hinj : Set.InjOn gaps family := by
    intro S hS T hT heq
    ext x
    by_cases hx : 1 ≤ x
    · have hg : x ∈ gaps S ↔ x ∈ gaps T := by rw [heq]
      have hnot : x ∉ S ↔ x ∉ T := by simpa [gaps, hx] using hg
      exact not_iff_not.mp hnot
    · exact iff_of_false (fun h => hx (hS.1 h)) (fun h => hx (hT.1 h))
  refine ⟨(hp.subset (image_subset_iff.mpr hmap)).of_finite_image hinj, ?_⟩
  calc
    family.ncard ≤ possible.ncard := ncard_le_ncard_of_injOn gaps hmap hinj hp
    _ = allowed.ncard.choose g := ncard_powerset_ncard ha g
    _ ≤ (2 * g - 1).choose g := Nat.choose_le_choose g hca

end CofinitePositiveSubmonoids

#print axioms CofinitePositiveSubmonoids.finite_submonoids_with_gaps