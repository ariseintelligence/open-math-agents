import StarRestriction
import TwoPrimeCore

namespace NonorthogonalSums

variable {G K C D : Type*} [AddCommGroup G] [AddCommGroup K]
  [AddCommGroup C] [AddCommGroup D]

def signedTriple (u v w : G) : Set G :=
  adjoinSigned u (adjoinSigned v (adjoinSigned w ∅))

theorem signedTriple_neg (u v w : G) : ∀ q ∈ signedTriple u v w, -q ∈ signedTriple u v w :=
  adjoinSigned_neg _ _ (adjoinSigned_neg _ _ (adjoinSigned_neg _ _ (by simp)))

theorem image_signedTriple (f : G →+ K) (u v w : G) :
    f '' signedTriple u v w = signedTriple (f u) (f v) (f w) := by
  simp only [signedTriple,image_adjoinSigned,Set.image_empty]

theorem preimage_signedTriple (e : G ≃+ K) (u v w : K) :
    e ⁻¹' signedTriple u v w = signedTriple (e.symm u) (e.symm v) (e.symm w) := by
  calc
    e ⁻¹' signedTriple u v w = e.symm.toAddMonoidHom '' signedTriple u v w :=
      (e.toEquiv.image_symm_eq_preimage _).symm
    _ = _ := image_signedTriple e.symm.toAddMonoidHom u v w

theorem signedTriple_rotate (u v w : G) : signedTriple u v w = signedTriple v w u := by
  ext q
  simp only [signedTriple,adjoinSigned,Set.mem_ofPred_eq,Set.mem_empty_iff_false,false_or]
  tauto

theorem adjoinSigned_isotropic (B : Pairing G C) (hAlt : ∀ x, B x x = 0)
    (u : G) (T : Set G) (hIso : ∀ q ∈ T, ∀ r ∈ T, B q r = 0)
    (hU : ∀ q ∈ T, B u q = 0) :
    ∀ q ∈ adjoinSigned u T, ∀ r ∈ adjoinSigned u T, B q r = 0 := by
  have hRev (q : G) (hq : q ∈ T) : B q u = 0 := by
    rw [pairing_skew B hAlt q u,hU q hq,neg_zero]
  rintro q (hq | rfl | rfl) r (hr | rfl | rfl)
  · exact hIso q hq r hr
  · exact hRev q hq
  · simp [hRev q hq]
  · exact hU r hr
  · exact hAlt _
  · simp [hAlt]
  · simp [hU r hr]
  · simp [hAlt]
  · exact hAlt _

theorem signedPair_isotropic (B : Pairing G C) (hAlt : ∀ x, B x x = 0)
    (u v : G) (h : B u v = 0) :
    ∀ q ∈ adjoinSigned u (adjoinSigned v ∅),
      ∀ r ∈ adjoinSigned u (adjoinSigned v ∅), B q r = 0 := by
  apply adjoinSigned_isotropic B hAlt u _
    (adjoinSigned_isotropic B hAlt v _ (by simp) (by simp))
  rintro q (hq | rfl | rfl)
  · exact False.elim hq
  · exact h
  · simp [h]

theorem signedTriple_isotropic (B : Pairing G C) (hAlt : ∀ x, B x x = 0)
    (u v w : G) (h₁ : B u v = 0) (h₂ : B v w = 0) (h₃ : B w u = 0) :
    ∀ q ∈ signedTriple u v w, ∀ r ∈ signedTriple u v w, B q r = 0 := by
  apply adjoinSigned_isotropic B hAlt u _ (signedPair_isotropic B hAlt v w h₂)
  have h₄ : B u w = 0 := by rw [pairing_skew B hAlt u w,h₃,neg_zero]
  rintro q ((hq | rfl | rfl) | rfl | rfl)
  · exact False.elim hq
  · exact h₄
  · simp [h₄]
  · exact h₁
  · simp [h₁]

def pairingMapValue (f : C →+ D) (B : Pairing G C) : Pairing G D where
  toFun x := f.comp (B x)
  map_zero' := by
    ext x
    change f ((B 0) x) = 0
    simp
  map_add' x y := by
    ext z
    change f ((B (x+y)) z) = f (B x z) + f (B y z)
    simp only [map_add,AddMonoidHom.add_apply]

@[simp]
theorem pairingMapValue_apply (f : C →+ D) (B : Pairing G C) (x y : G) :
    pairingMapValue f B x y = f (B x y) := rfl

/-- When a plane split uses two of the three signed directions as its axes,
the directions in the complement are isotropic. -/
theorem cover_signedTriple_from_plane [Finite G] {d : ℕ} [NeZero d]
    (hd : 2 < d) (hdOdd : d % 2 = 1) (B : Pairing G C) (hAlt : ∀ x, B x x = 0)
    (u v w : G) (φ : ZMod d →+ C) (hφ : Function.Injective φ)
    (H : AddSubgroup G) (e : (Grid d × H) ≃+ G)
    (e₁ : e ((1,0),0) = u) (e₂ : e ((0,1),0) = v)
    (hCoord : ∀ x y, splitPairing φ (pullPairing B H.subtype) x y = B (e x) (e y)) :
    HasCover (directionStep B (signedTriple u v w)) (active B (signedTriple u v w)) := by
  let : Fintype H := Fintype.ofFinite H
  let A : Pairing H C := pullPairing B H.subtype
  let Q := signedTriple u v w
  let T := e ⁻¹' Q
  let q := e.symm w
  have hT : T = signedTriple ((1,0),0) ((0,1),0) q := by
    change e ⁻¹' signedTriple u v w = _
    rw [preimage_signedTriple, ← e₁, ← e₂, e.symm_apply_apply, e.symm_apply_apply]
  have hSign : ∀ x ∈ T, -x ∈ T := by
    rw [hT]
    exact signedTriple_neg _ _ _
  have hp : ((1,0),0) ∈ T := by
    rw [hT]
    exact Or.inr (Or.inl rfl)
  have hq : ((0,1),0) ∈ T := by
    rw [hT]
    exact Or.inl (Or.inr (Or.inl rfl))
  have hH : HasCover (directionStep A (Prod.snd '' T)) (active A (Prod.snd '' T)) := by
    have hSnd : Prod.snd '' T = signedTriple 0 0 q.2 := by
      rw [hT]
      exact image_signedTriple (AddMonoidHom.snd (Grid d) H) _ _ _
    rw [hSnd]
    exact isotropic_cover A _ (signedTriple_isotropic A (fun x => hAlt x.1) _ _ _
      (by simp) (by simp) (by simp))
  exact cover_via_addEquiv e B (splitPairing φ A) Q hCoord
    (split_pairing_cover hd hdOdd φ hφ A (fun x => hAlt x.1) T hSign hp hq hH)

private theorem cover_triple_full_order [Finite G] {m : ℕ} [NeZero m]
    (hm : 2 < m) (hmOdd : m % 2 = 1) (hAnn : ∀ x : G, m • x = 0)
    (B : Pairing G (ZMod m)) (hAlt : ∀ x, B x x = 0)
    (u v w : G) (hOrd : addOrderOf (B u v) = m) :
    HasCover (directionStep B (signedTriple u v w)) (active B (signedTriple u v w)) := by
  obtain ⟨φ,hφ,H,e,e₁,e₂,hCoord⟩ := plane_split_full_order B hAlt u v (hAnn u) (hAnn v) hOrd
  exact cover_signedTriple_from_plane hm hmOdd B hAlt u v w φ hφ H e e₁ e₂ hCoord

private theorem cover_centered_triple [Finite G] [Finite K] {p r : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hpOdd : p % 2 = 1) (hrOdd : r % 2 = 1) (cop : p.Coprime r)
    (hG : ∀ x : G, p • x = 0) (hK : ∀ x : K, r • x = 0)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ x, B x x = 0) (hAltD : ∀ x, D x x = 0)
    (u v w : G × K)
    (hPair : B v.1 w.1 = 0) (hv : D u.2 v.2 = 0) (hw : D w.2 u.2 = 0)
    (hFirst : B u.1 v.1 ≠ 0 ∨ B v.1 w.1 ≠ 0 ∨ B w.1 u.1 ≠ 0) :
    HasCover (directionStep (productPairing B D) (signedTriple u v w))
      (active (productPairing B D) (signedTriple u v w)) := by
  let T := adjoinSigned v (adjoinSigned w ∅)
  have hNeg : ∀ x ∈ T, -x ∈ T := adjoinSigned_neg _ _ (adjoinSigned_neg _ _ (by simp))
  have hIso : ∀ q ∈ T, ∀ z ∈ T, B q.1 z.1 = 0 :=
    signedPair_isotropic (pullPairing B (AddMonoidHom.fst G K)) (fun x => hAltB x.1) v w hPair
  have hw' : D u.2 w.2 = 0 := by rw [pairing_skew D hAltD u.2 w.2,hw,neg_zero]
  have hOrth : ∀ q ∈ T, D u.2 q.2 = 0 := by
    rintro q ((hq | rfl | rfl) | rfl | rfl)
    · exact False.elim hq
    · exact hw'
    · simp [hw']
    · exact hv
    · simp [hv]
  rcases hFirst with h | h | h
  · exact cover_product_star hp hr hpOdd hrOdd cop hG hK B D hAltB hAltD
      u T hNeg hIso hOrth v (Or.inr (Or.inl rfl)) h
  · exact (h hPair).elim
  · have h' : B u.1 w.1 ≠ 0 := by
      intro hz
      exact h (by rw [pairing_skew B hAltB w.1 u.1,hz,neg_zero])
    exact cover_product_star hp hr hpOdd hrOdd cop hG hK B D hAltB hAltD
      u T hNeg hIso hOrth w (Or.inl (Or.inr (Or.inl rfl))) h'

private theorem one_color_singleton {a b c d e f : Prop}
    (h₁ : ¬ (a ∧ d)) (h₂ : ¬ (b ∧ e)) (h₃ : ¬ (c ∧ f))
    (hA : a ∨ b ∨ c) (hD : d ∨ e ∨ f) :
    ((a ∧ ¬ b ∧ ¬ c) ∨ (¬ a ∧ b ∧ ¬ c) ∨ (¬ a ∧ ¬ b ∧ c)) ∨
      ((d ∧ ¬ e ∧ ¬ f) ∨ (¬ d ∧ e ∧ ¬ f) ∨ (¬ d ∧ ¬ e ∧ f)) := by
  tauto

private theorem cover_triple_single_second [Finite G] [Finite K] {p r : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hpOdd : p % 2 = 1) (hrOdd : r % 2 = 1) (cop : p.Coprime r)
    (hG : ∀ x : G, p • x = 0) (hK : ∀ x : K, r • x = 0)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ x, B x x = 0) (hAltD : ∀ x, D x x = 0)
    (u v w : G × K)
    (h₁ : ¬ (B u.1 v.1 ≠ 0 ∧ D u.2 v.2 ≠ 0))
    (h₂ : ¬ (B v.1 w.1 ≠ 0 ∧ D v.2 w.2 ≠ 0))
    (h₃ : ¬ (B w.1 u.1 ≠ 0 ∧ D w.2 u.2 ≠ 0))
    (hFirst : B u.1 v.1 ≠ 0 ∨ B v.1 w.1 ≠ 0 ∨ B w.1 u.1 ≠ 0)
    (hSecond : (D u.2 v.2 ≠ 0 ∧ D v.2 w.2 = 0 ∧ D w.2 u.2 = 0) ∨
      (D u.2 v.2 = 0 ∧ D v.2 w.2 ≠ 0 ∧ D w.2 u.2 = 0) ∨
      (D u.2 v.2 = 0 ∧ D v.2 w.2 = 0 ∧ D w.2 u.2 ≠ 0)) :
    HasCover (directionStep (productPairing B D) (signedTriple u v w))
      (active (productPairing B D) (signedTriple u v w)) := by
  classical
  rcases hSecond with ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩
  · rw [← signedTriple_rotate w u v]
    exact cover_centered_triple hp hr hpOdd hrOdd cop hG hK B D hAltB hAltD w u v
      (by by_contra h; exact h₁ ⟨h,ha⟩) hc hb (by tauto)
  · exact cover_centered_triple hp hr hpOdd hrOdd cop hG hK B D hAltB hAltD u v w
      (by by_contra h; exact h₂ ⟨h,hb⟩) ha hc hFirst
  · rw [signedTriple_rotate u v w]
    exact cover_centered_triple hp hr hpOdd hrOdd cop hG hK B D hAltB hAltD v w u
      (by by_contra h; exact h₃ ⟨h,hc⟩) hb ha (by tauto)

/-- Every sign-closed set generated by three directions has a cover at a
squarefree two-prime modulus, in arbitrary dimension. -/
theorem cover_product_signedTriple [Finite G] [Finite K] {p r : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hpOdd : p % 2 = 1) (hrOdd : r % 2 = 1) (cop : p.Coprime r)
    (hG : ∀ x : G, p • x = 0) (hK : ∀ x : K, r • x = 0)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ x, B x x = 0) (hAltD : ∀ x, D x x = 0)
    (u v w : G × K) :
    HasCover (directionStep (productPairing B D) (signedTriple u v w))
      (active (productPairing B D) (signedTriple u v w)) := by
  classical
  let : NeZero (p*r) := ⟨mul_ne_zero hp.ne_zero hr.ne_zero⟩
  let J := (ZMod.chineseRemainder cop).symm.toAddMonoidHom
  let P := productPairing B D
  let A := pairingMapValue J P
  let Q := signedTriple u v w
  have alt (x : G × K) : A x x = 0 := by
    change J (B x.1 x.1,D x.2 x.2) = 0
    rw [hAltB,hAltD]
    exact map_zero J
  have transfer (T : Set (G × K)) (h : HasCover (directionStep A T) (active A T)) :
      HasCover (directionStep P T) (active P T) := by
    apply cover_via_zero_equiv (AddEquiv.refl (G × K)) A P T ?_ h
    intro x y
    change J (P x y) = 0 ↔ P x y = 0
    exact ⟨fun he => (ZMod.chineseRemainder cop).symm.injective (he.trans (map_zero J).symm),
      fun he => by rw [he,map_zero]⟩
  have hOrder (x y : G × K) (hx : B x.1 y.1 ≠ 0) (hy : D x.2 y.2 ≠ 0) :
      addOrderOf (A x y) = p*r := by
    rw [crt_two_prime_addOrder hp hr cop]
    have h : ZMod.chineseRemainder cop (A x y) = P x y :=
      (ZMod.chineseRemainder cop).apply_symm_apply _
    rw [h]
    change (if B x.1 y.1 = 0 then 1 else p) * (if D x.2 y.2 = 0 then 1 else r) = _
    simp [hx,hy]
  have hKill (x : G × K) : (p*r) • x = 0 := by
    apply Prod.ext
    · change (p*r) • x.1 = 0
      rw [mul_comm p r,← smul_smul,hG,smul_zero]
    · change (p*r) • x.2 = 0
      rw [← smul_smul,hK,smul_zero]
  have hm : 2 < p*r := by
    have hp3 : 2 < p := by have h := hp.two_le; omega
    have hpr : p ≤ p*r := by
      simpa only [mul_one] using Nat.mul_le_mul_left p (Nat.one_le_iff_ne_zero.mpr hr.ne_zero)
    exact lt_of_lt_of_le hp3 hpr
  have hmOdd : (p*r) % 2 = 1 := by simp [Nat.mul_mod p r,hpOdd,hrOdd]
  by_cases hBoth : (B u.1 v.1 ≠ 0 ∧ D u.2 v.2 ≠ 0) ∨
      (B v.1 w.1 ≠ 0 ∧ D v.2 w.2 ≠ 0) ∨ (B w.1 u.1 ≠ 0 ∧ D w.2 u.2 ≠ 0)
  · rcases hBoth with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact transfer _ (cover_triple_full_order hm hmOdd hKill A alt u v w (hOrder u v h₁ h₂))
    · rw [signedTriple_rotate u v w]
      exact transfer _ (cover_triple_full_order hm hmOdd hKill A alt v w u (hOrder v w h₁ h₂))
    · rw [← signedTriple_rotate w u v]
      exact transfer _ (cover_triple_full_order hm hmOdd hKill A alt w u v (hOrder w u h₁ h₂))
  have h₁ : ¬ (B u.1 v.1 ≠ 0 ∧ D u.2 v.2 ≠ 0) := by tauto
  have h₂ : ¬ (B v.1 w.1 ≠ 0 ∧ D v.2 w.2 ≠ 0) := by tauto
  have h₃ : ¬ (B w.1 u.1 ≠ 0 ∧ D w.2 u.2 ≠ 0) := by tauto
  by_cases hB : B u.1 v.1 ≠ 0 ∨ B v.1 w.1 ≠ 0 ∨ B w.1 u.1 ≠ 0
  swap
  · have hB0 (x : G × K) (hx : x ∈ Q) (y : G × K) (hy : y ∈ Q) : B x.1 y.1 = 0 :=
      signedTriple_isotropic (pullPairing B (AddMonoidHom.fst G K)) (fun z => hAltB z.1) u v w
        (by by_contra h; exact hB (Or.inl h))
        (by by_contra h; exact hB (Or.inr (Or.inl h)))
        (by by_contra h; exact hB (Or.inr (Or.inr h))) x hx y hy
    apply transfer Q (primary_direction_cover (k := 1) hr hrOdd A alt Q (signedTriple_neg u v w) ?_)
    intro x hx y hy
    change r ^ 1 • J (P x y) = 0
    rw [← map_nsmul]
    have he : r ^ 1 • P x y = 0 := by
      apply Prod.ext
      · change r ^ 1 • B x.1 y.1 = 0
        simp [hB0 x hx y hy]
      · change r ^ 1 • D x.2 y.2 = 0
        simpa only [pow_one] using ZModModule.char_nsmul_eq_zero r (D x.2 y.2)
    rw [he,map_zero]
  by_cases hD : D u.2 v.2 ≠ 0 ∨ D v.2 w.2 ≠ 0 ∨ D w.2 u.2 ≠ 0
  swap
  · have hD0 (x : G × K) (hx : x ∈ Q) (y : G × K) (hy : y ∈ Q) : D x.2 y.2 = 0 :=
      signedTriple_isotropic (pullPairing D (AddMonoidHom.snd G K)) (fun z => hAltD z.2) u v w
        (by by_contra h; exact hD (Or.inl h))
        (by by_contra h; exact hD (Or.inr (Or.inl h)))
        (by by_contra h; exact hD (Or.inr (Or.inr h))) x hx y hy
    apply transfer Q (primary_direction_cover (k := 1) hp hpOdd A alt Q (signedTriple_neg u v w) ?_)
    intro x hx y hy
    change p ^ 1 • J (P x y) = 0
    rw [← map_nsmul]
    have he : p ^ 1 • P x y = 0 := by
      apply Prod.ext
      · change p ^ 1 • B x.1 y.1 = 0
        simpa only [pow_one] using ZModModule.char_nsmul_eq_zero p (B x.1 y.1)
      · change p ^ 1 • D x.2 y.2 = 0
        simp [hD0 x hx y hy]
    rw [he,map_zero]
  rcases one_color_singleton h₁ h₂ h₃ hB hD with hFirst | hSecond
  · let E : (K × G) ≃+ (G × K) := AddEquiv.prodComm
    refine cover_via_zero_equiv E (productPairing D B) P Q ?_ ?_
    · intro x y
      exact ⟨fun h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h),
        fun h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)⟩
    · change HasCover _ (active _ (E ⁻¹' signedTriple u v w))
      rw [preimage_signedTriple]
      exact cover_triple_single_second hr hp hrOdd hpOdd cop.symm hK hG D B hAltD hAltB
        (E.symm u) (E.symm v) (E.symm w)
        (fun h => h₁ ⟨h.2,h.1⟩) (fun h => h₂ ⟨h.2,h.1⟩) (fun h => h₃ ⟨h.2,h.1⟩) hD
        (by push Not at hFirst; exact hFirst)
  · exact cover_triple_single_second hp hr hpOdd hrOdd cop hG hK B D hAltB hAltD u v w
      h₁ h₂ h₃ hB (by push Not at hSecond; exact hSecond)

end NonorthogonalSums

#print axioms NonorthogonalSums.cover_product_signedTriple