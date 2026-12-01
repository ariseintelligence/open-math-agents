import CRTLaneProof

namespace NonorthogonalSums

variable {G K : Type*} [AddCommGroup G] [AddCommGroup K]

/-- Adjoin the two signed moves belonging to a single direction. -/
def adjoinSigned (u : G) (T : Set G) : Set G :=
  {x | x ∈ T ∨ x = u ∨ x = -u}

theorem adjoinSigned_neg (u : G) (T : Set G) (hT : ∀ q ∈ T, -q ∈ T) :
    ∀ q ∈ adjoinSigned u T, -q ∈ adjoinSigned u T := by
  rintro q (hq | rfl | rfl)
  · exact Or.inl (hT q hq)
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl (neg_neg u))

theorem image_adjoinSigned (f : G →+ K) (u : G) (T : Set G) :
    f '' adjoinSigned u T = adjoinSigned (f u) (f '' T) := by
  ext q
  constructor
  · rintro ⟨x,(hx | rfl | rfl),rfl⟩
    · exact Or.inl ⟨x,hx,rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (map_neg f u))
  · rintro (⟨x,hx,rfl⟩ | rfl | rfl)
    · exact ⟨x,Or.inl hx,rfl⟩
    · exact ⟨u,Or.inr (Or.inl rfl),rfl⟩
    · exact ⟨-u,Or.inr (Or.inr rfl),map_neg f u⟩

theorem preimage_adjoinSigned (f : G →+ K) (hi : Function.Injective f) (u : G) (T : Set K) :
    f ⁻¹' adjoinSigned (f u) T = adjoinSigned u (f ⁻¹' T) := by
  ext q
  constructor
  · rintro (hq | hq | hq)
    · exact Or.inl hq
    · exact Or.inr (Or.inl (hi hq))
    · exact Or.inr (Or.inr (hi (hq.trans (map_neg f u).symm)))
  · rintro (hq | rfl | rfl)
    · exact Or.inl hq
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (map_neg f u))

theorem plane_split_full_order {d : ℕ} [NeZero d] (B : Pairing G (ZMod d))
    (hAlt : ∀ x, B x x = 0) (u v : G)
    (hu : d • u = 0) (hv : d • v = 0) (hOrder : addOrderOf (B u v) = d) :
    ∃ φ : ZMod d →+ ZMod d, Function.Injective φ ∧
      ∃ H : AddSubgroup G, ∃ e : (Grid d × H) ≃+ G,
        e ((1,0),0) = u ∧ e ((0,1),0) = v ∧
        ∀ x y, splitPairing φ (pullPairing B H.subtype) x y = B (e x) (e y) := by
  have h := cyclic_axis_range (B u v) (addOrderOf_pos (B u v))
  rw [hOrder] at h
  obtain ⟨φ,hi,hφ,hRange⟩ := h
  have hAll (x : ZMod d) : x ∈ φ.range :=
    (hRange x).mpr (ZModModule.char_nsmul_eq_zero d x)
  exact ⟨φ,hi,plane_split B hAlt φ hi u v hu hv hφ.symm (fun _ => hAll _) (fun _ => hAll _)⟩

/-- If all directions except a pure first-factor axis are isotropic in the
first factor, a direction that pairs nontrivially with that axis determines
an orthogonal plane split. The remaining directions all lie on its lane. -/
theorem cover_product_pure_axis [Finite G] [Finite K] {p r : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hpOdd : p % 2 = 1) (hrOdd : r % 2 = 1) (cop : p.Coprime r)
    (hG : ∀ x : G, p • x = 0) (hK : ∀ x : K, r • x = 0)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ x, B x x = 0) (hAltD : ∀ x, D x x = 0)
    (u : G) (T : Set (G × K)) (hNeg : ∀ q ∈ T, -q ∈ T)
    (hIso : ∀ q ∈ T, ∀ w ∈ T, B q.1 w.1 = 0)
    (v : G × K) (hv : v ∈ T) (hNonzero : B u v.1 ≠ 0) :
    HasCover (directionStep (productPairing B D) (adjoinSigned (u,0) T))
      (active (productPairing B D) (adjoinSigned (u,0) T)) := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero r := ⟨hr.ne_zero⟩
  let : Fact p.Prime := ⟨hp⟩
  let : IsAddCyclic (ZMod p × ZMod r) := AddGroup.isAddCyclic_prod_iff.mpr
    ⟨inferInstance,inferInstance,by simpa only [Nat.card_zmod] using cop⟩
  have hp3 : 2 < p := by have h := hp.two_le; omega
  have hOrd : addOrderOf (B u v.1) = p := by
    have hd := addOrderOf_dvd_of_nsmul_eq_zero (ZModModule.char_nsmul_eq_zero p (B u v.1))
    exact ((Nat.dvd_prime hp).mp hd).resolve_left
      (fun h => hNonzero (AddMonoid.addOrderOf_eq_one_iff.mp h))
  obtain ⟨φ,hφ,H,e,e₁,e₂,hCoords⟩ := plane_split_full_order B hAltB u v.1 (hG u) (hG v.1) hOrd
  let E : (Grid p × (H × K)) ≃+ (G × K) :=
    (AddEquiv.prodAssoc : (Grid p × H) × K ≃+ Grid p × (H × K)).symm.trans (e.prodCongr (AddEquiv.refl K))
  let B₀ := productPairing B D
  let P := pullPairing B₀ E.toAddMonoidHom
  let HB := pullPairing B H.subtype
  let R := productPairing HB D
  let Q := adjoinSigned (u,0) T
  let L := E ⁻¹' Q
  let U : Grid p × (H × K) := ((1,0),0)
  let k : H × K := (0,v.2)
  let V : Grid p × (H × K) := ((0,1),k)
  have hE₁ : E U = (u,0) := Prod.ext e₁ rfl
  have hE₂ : E V = v := Prod.ext e₂ rfl
  have hP (x q : Grid p × (H × K)) :
      P x q = (φ (detPairing p x.1 q.1) + HB x.2.1 q.2.1, D x.2.2 q.2.2) :=
    Prod.ext (hCoords (x.1,x.2.1) (q.1,q.2.1)).symm rfl
  have hPure : U ∈ L := by
    change E U ∈ Q
    rw [hE₁]
    exact Or.inr (Or.inl rfl)
  have hCoupled : V ∈ L := by
    change E V ∈ Q
    rw [hE₂]
    exact Or.inl hv
  have sign (q : Grid p × (H × K)) (hq : q ∈ L) : -q ∈ L := by
    change E (-q) ∈ Q
    rw [map_neg]
    exact adjoinSigned_neg _ T hNeg _ hq
  have onLane (q : Grid p × (H × K)) (hq : E q ∈ T) : q.1.1 = 0 := by
    have h := congrArg Prod.fst (hP q V)
    change B (E q).1 (E V).1 = φ (detPairing p q.1 V.1) + HB q.2.1 V.2.1 at h
    rw [hE₂,hIso (E q) hq v hv] at h
    have he : φ q.1.1 = 0 := by simpa [V,k] using h.symm
    exact hφ (by simpa only [map_zero] using he)
  have axis_cases (q : Grid p × (H × K)) (hq : q ∈ L) : E q ∈ T ∨ q = U ∨ q = -U := by
    rcases hq with hq | hq | hq
    · exact Or.inl hq
    · exact Or.inr (Or.inl (E.injective (hq.trans hE₁.symm)))
    · exact Or.inr (Or.inr (E.injective (hq.trans (by rw [map_neg,hE₁]))))
  have toT (q : Grid p × (H × K)) (hq : q ∈ L) (hLane : q.1.1 = 0) : E q ∈ T := by
    rcases axis_cases q hq with h | rfl | rfl
    · exact h
    · simp [U] at hLane
    · simp [U] at hLane
  have hDetect : active R (Prod.snd '' L) ⊆ active R (laneDirections L) := by
    rintro x ⟨_,⟨q,hq,rfl⟩,hn⟩
    rcases axis_cases q hq with hT | rfl | rfl
    · exact ⟨q.2,⟨q,⟨hq,onLane q hT⟩,rfl⟩,hn⟩
    · exact (hn (by simp [U])).elim
    · exact (hn (by simp [U])).elim
  have hRAlt (x : H × K) : R x x = 0 := Prod.ext (hAltB x.1.1) (hAltD x.2)
  have hAnn : ∀ q ∈ laneDirections L, ∀ w ∈ laneDirections L, r ^ 1 • R q w = 0 := by
    rintro _ ⟨q,⟨hq,hq0⟩,rfl⟩ _ ⟨w,⟨hw,hw0⟩,rfl⟩
    have h := congrArg Prod.fst (hP q w)
    change B (E q).1 (E w).1 = φ (detPairing p q.1 w.1) + HB q.2.1 w.2.1 at h
    rw [hIso _ (toT q hq hq0) _ (toT w hw hw0)] at h
    have hHB : HB q.2.1 w.2.1 = 0 := by simpa [hq0,hw0] using h.symm
    apply Prod.ext
    · change r ^ 1 • HB q.2.1 w.2.1 = 0
      simp [hHB]
    · change r ^ 1 • D q.2.2 w.2.2 = 0
      simpa only [pow_one] using ZModModule.char_nsmul_eq_zero r (D q.2.2 w.2.2)
  have hKAnn : r • k = 0 := Prod.ext (by simp [k]) (hK v.2)
  have hKOrder : p.Coprime (addOrderOf k) :=
    Nat.Coprime.of_dvd_right (addOrderOf_dvd_of_nsmul_eq_zero hKAnn) cop
  have hKOdd : addOrderOf k % 2 = 1 :=
    primary_order_odd (k := 1) hr hrOdd k (by simpa only [pow_one] using hKAnn)
  have hPAlt (x : Grid p × (H × K)) : P x x = 0 := Prod.ext (hAltB _) (hAltD _)
  apply cover_via_addEquiv E B₀ P Q (fun _ _ => rfl)
  apply cover_with_detecting_lane P hPAlt R hp3 hpOdd k hKOrder hKOdd L hPure hCoupled
    sign ?_ ?_ ?_ ?_ hDetect
    (primary_direction_cover hr hrOdd R hRAlt (laneDirections L) (laneDirections_neg L sign) hAnn)
  · intro x q hx hq h
    rw [hP] at h
    simpa [R,hx,hq] using h
  · intro x q hx h
    rw [hP]
    simpa [R,hx] using h
  · intro s y hs h
    rw [hP] at h
    have he : φ (-s) = 0 := by simpa using congrArg Prod.fst h
    have he' : -s = 0 := hφ (by simpa only [map_zero] using he)
    exact hs (neg_eq_zero.mp he')
  · intro t s y ht h
    rw [hP] at h
    have he : φ t = 0 := by simpa [k] using congrArg Prod.fst h
    exact ht (hφ (by simpa only [map_zero] using he))

end NonorthogonalSums

#print axioms NonorthogonalSums.cover_product_pure_axis