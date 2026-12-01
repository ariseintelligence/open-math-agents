import FourDirectionCovers

namespace NonorthogonalSums

variable {G C : Type*} [AddCommGroup G] [AddCommGroup C] [Finite C] [IsAddCyclic C]

private theorem cover_quad_split_plane [Finite G] {d : ℕ} [NeZero d]
    (hd : 2 < d) (hdo : d % 2 = 1) (hOdd : ∀ x : C,addOrderOf x % 2 = 1)
    (B : Pairing G C) (hAlt : ∀ x,B x x = 0) (u v w z : G)
    (φ : ZMod d →+ C) (hφ : Function.Injective φ) (H : AddSubgroup G)
    (e : (Grid d × H) ≃+ G) (e₁ : e ((1,0),0) = u) (e₂ : e ((0,1),0) = v)
    (hCoord : ∀ x y,splitPairing φ (pullPairing B H.subtype) x y = B (e x) (e y)) :
    HasCover (directionStep B (signedQuad u v w z)) (active B (signedQuad u v w z)) := by
  let : Fintype H := Fintype.ofFinite H
  let A : Pairing H C := pullPairing B H.subtype
  let S := signedQuad u v w z
  let T := e ⁻¹' S
  let w' := e.symm w
  let z' := e.symm z
  have hT : T = signedQuad ((1,0),0) ((0,1),0) w' z' := by
    change e ⁻¹' adjoinSigned u (signedTriple v w z) = _
    rw [preimage_adjoinSigned_equiv,preimage_signedTriple,← e₁,← e₂,e.symm_apply_apply,e.symm_apply_apply]
    rfl
  have hNeg : ∀ x ∈ T,-x ∈ T := by
    rw [hT]
    exact adjoinSigned_neg _ _ (signedTriple_neg _ _ _)
  have h₁ : ((1,0),0) ∈ T := by rw [hT]; exact Or.inr (Or.inl rfl)
  have h₂ : ((0,1),0) ∈ T := by rw [hT]; exact Or.inl (Or.inr (Or.inl rfl))
  have hProj : Prod.snd '' T = signedTriple 0 w'.2 z'.2 := by
    rw [hT]
    change AddMonoidHom.snd (Grid d) H '' adjoinSigned _ (signedTriple _ w' z') = _
    rw [image_adjoinSigned,image_signedTriple]
    change adjoinSigned 0 (signedTriple 0 w'.2 z'.2) = _
    ext q
    simp only [signedTriple,adjoinSigned,Set.mem_ofPred_eq,neg_zero]
    tauto
  have hA (x : H) : A x x = 0 := hAlt x.1
  have hCover : HasCover (directionStep A (Prod.snd '' T)) (active A (Prod.snd '' T)) := by
    rw [hProj,signedTriple_rotate 0 w'.2 z'.2]
    by_cases h : A w'.2 z'.2 = 0
    · exact isotropic_cover A _ (signedTriple_isotropic A hA _ _ _ h (by simp) (by simp))
    · exact cover_signedTriple_dominating_pair hOdd A hA w'.2 z'.2 (0 : H) h (by simp) (by simp)
  exact cover_via_addEquiv e B (splitPairing φ A) S hCoord
    (split_pairing_cover hd hdo φ hφ A hA T hNeg h₁ h₂ hCover)

set_option maxHeartbeats 600000 in
/-- A splittable pair leaves only two nonzero directions after splitting
the plane. Its order need not be the whole order of the value group. -/
theorem cover_signedQuad_splittable_pair [Finite G]
    (hOdd : ∀ c : C,addOrderOf c % 2 = 1)
    (B : Pairing G C) (hAlt : ∀ x,B x x = 0) (u v w z : G)
    (huv : B u v ≠ 0)
    (hwu : addOrderOf (B u v) • B w u = 0) (hwv : addOrderOf (B u v) • B w v = 0)
    (hzu : addOrderOf (B u v) • B z u = 0) (hzv : addOrderOf (B u v) • B z v = 0) :
    HasCover (directionStep B (signedQuad u v w z)) (active B (signedQuad u v w z)) := by
  classical
  let c := B u v
  let d := addOrderOf c
  have hd0 : 0 < d := addOrderOf_pos c
  have hdo : d % 2 = 1 := hOdd c
  have hd1 : d ≠ 1 := fun h => huv (AddMonoid.addOrderOf_eq_one_iff.mp h)
  have hd : 2 < d := by omega
  let : NeZero d := ⟨hd0.ne'⟩
  obtain ⟨φ,hφ,hφ1,hRange⟩ := cyclic_axis_range c hd0
  let D := φ.range
  let W := axisDomain B D u v
  let Q := signedQuad u v w z
  have hc : c ∈ D := (hRange c).mpr (addOrderOf_nsmul_eq_zero c)
  have hu : u ∈ W := (axisDomain_mem B D u v u).mpr ⟨by rw [hAlt]; exact D.zero_mem,hc⟩
  have hv : v ∈ W := (axisDomain_mem B D u v v).mpr ⟨
    by rw [pairing_skew B hAlt v u]; exact D.neg_mem hc,by rw [hAlt]; exact D.zero_mem⟩
  have hw : w ∈ W := ⟨(hRange _).mpr hwu,(hRange _).mpr hwv⟩
  have hz : z ∈ W := ⟨(hRange _).mpr hzu,(hRange _).mpr hzv⟩
  have hQ : Q ⊆ W := by
    rintro q ((((h | rfl | rfl) | rfl | rfl) | rfl | rfl) | rfl | rfl)
    · exact h.elim
    · exact hz
    · exact W.neg_mem hz
    · exact hw
    · exact W.neg_mem hw
    · exact hv
    · exact W.neg_mem hv
    · exact hu
    · exact W.neg_mem hu
  apply axisDomain_extend B D u v Q (Or.inr (Or.inl rfl)) (Or.inl (Or.inr (Or.inl rfl))) hQ
  let U : W := ⟨u,hu⟩
  let V : W := ⟨v,hv⟩
  let K : W := ⟨w,hw⟩
  let L : W := ⟨z,hz⟩
  let P := pullPairing B W.subtype
  have hPre : Subtype.val ⁻¹' Q = signedQuad U V K L := by
    change W.subtype ⁻¹' signedQuad (W.subtype U) (W.subtype V) (W.subtype K) (W.subtype L) = _
    simp only [signedQuad,signedTriple,preimage_adjoinSigned W.subtype Subtype.val_injective,Set.preimage_empty]
  change HasCover (directionStep P (Subtype.val ⁻¹' Q)) (active P (Subtype.val ⁻¹' Q))
  rw [hPre]
  have hPAlt (x : W) : P x x = 0 := hAlt x.1
  let π := QuotientAddGroup.mk' P.ker
  let A := radicalPairing P hPAlt
  have hAAlt : ∀ x,A x x = 0 := radicalPairing_alt P hPAlt
  have hR₁ (x : W) : P x U ∈ D := x.2.1
  have hR₂ (x : W) : P x V ∈ D := x.2.2
  have kill (q : W) (hq : ∀ x,P x q ∈ D) : d • π q = 0 := by
    rw [← map_nsmul]
    apply AddMonoidHom.mem_ker.mp
    rw [QuotientAddGroup.ker_mk']
    apply AddMonoidHom.mem_ker.mpr
    ext x
    change (P.flip x) (d • q) = 0
    rw [map_nsmul,AddMonoidHom.flip_apply,pairing_skew P hPAlt q x,smul_neg,
      (hRange _).mp (hq x),neg_zero]
  have hAxis₁ (x : W ⧸ P.ker) : A x (π U) ∈ D := by
    obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective P.ker x
    exact hR₁ y
  have hAxis₂ (x : W ⧸ P.ker) : A x (π V) ∈ D := by
    obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective P.ker x
    exact hR₂ y
  apply cover_lift_pairing π P A (signedQuad U V K L) (fun _ _ => rfl)
  change HasCover (directionStep A (π '' adjoinSigned U (signedTriple V K L)))
    (active A (π '' adjoinSigned U (signedTriple V K L)))
  rw [image_adjoinSigned,image_signedTriple]
  obtain ⟨H,e,e₁,e₂,hCoord⟩ := plane_split A hAAlt φ hφ _ _
    (kill U hR₁) (kill V hR₂) hφ1.symm hAxis₁ hAxis₂
  exact cover_quad_split_plane hd hdo hOdd A hAAlt (π U) (π V) (π K) (π L) φ hφ H e e₁ e₂ hCoord

end NonorthogonalSums

#print axioms NonorthogonalSums.cover_signedQuad_splittable_pair
