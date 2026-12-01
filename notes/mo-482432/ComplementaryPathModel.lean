import ComplementaryPathCover
import ProfileRealization

namespace NonorthogonalSums

variable {p r : ℕ}

private def firstPathShear (a b δ : ZMod p) : CrossedGrid p r →+ Grid p × Grid p where
  toFun x := ((a*(pathP x.1).1,b*(pathP x.1).2+δ*(pathP x.2).1),pathP x.2)
  map_zero' := by simp
  map_add' x y := by
    apply Prod.ext
    · apply Prod.ext
      · change a * (x.1.1.1+y.1.1.1) = a*x.1.1.1 + a*y.1.1.1
        ring
      · change b * (x.1.2.1+y.1.2.1) + δ * (x.2.1.1+y.2.1.1) =
          b*x.1.2.1+δ*x.2.1.1+(b*y.1.2.1+δ*y.2.1.1)
        ring
    · rfl

private def secondPathShear (c d ε : ZMod r) : CrossedGrid p r →+ Grid r × Grid r where
  toFun x := (pathR x.1,(c*(pathR x.2).2+ε*(pathR x.1).2,d*(pathR x.2).1))
  map_zero' := by simp
  map_add' x y := by
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · change c * (x.2.2.2+y.2.2.2) + ε * (x.1.2.2+y.1.2.2) =
          c*x.2.2.2+ε*x.1.2.2+(c*y.2.2.2+ε*y.1.2.2)
        ring
      · change d * (x.2.1.2+y.2.1.2) = d*x.2.1.2 + d*y.2.1.2
        ring

def pathModelPairing (a b δ : ZMod p) (c d ε : ZMod r) :
    Pairing (CrossedGrid p r) (ZMod p × ZMod r) :=
  pullPairing (productPairing (axisPairing p) (axisPairing r))
    ((firstPathShear a b δ).prod (secondPathShear c d ε))

private theorem pathModel_alt (a b δ : ZMod p) (c d ε : ZMod r) (x : CrossedGrid p r) :
    pathModelPairing a b δ c d ε x x = 0 := by
  apply Prod.ext
  · change axisPairing p (firstPathShear a b δ x) (firstPathShear a b δ x) = 0
    rw [axisPairing_apply]
    unfold gridDot
    ring
  · change axisPairing r (secondPathShear c d ε x) (secondPathShear c d ε x) = 0
    rw [axisPairing_apply]
    unfold gridDot
    ring

theorem pathModel_u (a b δ : ZMod p) (c d ε : ZMod r) (x : CrossedGrid p r) :
    pathModelPairing a b δ c d ε x (pathAxisU p r) =
      (-(a*x.2.1.1),-(c*x.2.2.2+ε*x.1.2.2)) := by
  apply Prod.ext
  · change axisPairing p (firstPathShear a b δ x) (firstPathShear a b δ (pathAxisU p r)) = _
    simp [axisPairing_apply,firstPathShear,pathAxisU,gridDot,crossAxis₁,firstPrimeCoords,mul_comm]
  · change axisPairing r (secondPathShear c d ε x) (secondPathShear c d ε (pathAxisU p r)) = _
    simp [axisPairing_apply,secondPathShear,pathAxisU,gridDot,crossAxis₁,secondPrimeCoords]

theorem pathModel_v (a b δ : ZMod p) (c d ε : ZMod r) (x : CrossedGrid p r) :
    pathModelPairing a b δ c d ε x (pathAxisV p r) =
      (-(b*x.2.2.1),ε*x.1.1.2-d*x.2.1.2) := by
  apply Prod.ext
  · change axisPairing p (firstPathShear a b δ x) (firstPathShear a b δ (pathAxisV p r)) = _
    simp [axisPairing_apply,firstPathShear,pathAxisV,gridDot,crossAxis₂,firstPrimeCoords,mul_comm]
  · change axisPairing r (secondPathShear c d ε x) (secondPathShear c d ε (pathAxisV p r)) = _
    simp [axisPairing_apply,secondPathShear,pathAxisV,gridDot,crossAxis₂,secondPrimeCoords,mul_comm]

theorem pathModel_w (a b δ : ZMod p) (c d ε : ZMod r) (x : CrossedGrid p r) :
    pathModelPairing a b δ c d ε x (pathAxisW p r) =
      (a*x.1.1.1-δ*x.2.2.1,d*x.1.2.2) := by
  apply Prod.ext
  · change axisPairing p (firstPathShear a b δ x) (firstPathShear a b δ (pathAxisW p r)) = _
    simp [axisPairing_apply,firstPathShear,pathAxisW,gridDot,crossAxis₁,firstPrimeCoords,mul_comm]
  · change axisPairing r (secondPathShear c d ε x) (secondPathShear c d ε (pathAxisW p r)) = _
    simp [axisPairing_apply,secondPathShear,pathAxisW,gridDot,crossAxis₁,secondPrimeCoords,mul_comm]

theorem pathModel_z (a b δ : ZMod p) (c d ε : ZMod r) (x : CrossedGrid p r) :
    pathModelPairing a b δ c d ε x (pathAxisZ p r) =
      (b*x.1.2.1+δ*x.2.1.1,c*x.1.1.2) := by
  apply Prod.ext
  · change axisPairing p (firstPathShear a b δ x) (firstPathShear a b δ (pathAxisZ p r)) = _
    simp [axisPairing_apply,firstPathShear,pathAxisZ,gridDot,crossAxis₂,firstPrimeCoords]
  · change axisPairing r (secondPathShear c d ε x) (secondPathShear c d ε (pathAxisZ p r)) = _
    simp [axisPairing_apply,secondPathShear,pathAxisZ,gridDot,crossAxis₂,secondPrimeCoords,mul_comm]

def pathCommonZero {p : ℕ} [Fact p.Prime] (a b δ : ZMod p) (t : Grid p) : Grid p :=
  (-(b*t.2)/δ,a*t.1/δ)

private theorem path_common_zero_iff [Fact p.Prime] {a b δ : ZMod p}
    (ha : a ≠ 0) (hb : b ≠ 0) (hδ : δ ≠ 0) (t : Grid p) :
    pathCommonZero a b δ t = 0 ↔ t = 0 := by
  simp [pathCommonZero,Prod.ext_iff,div_eq_zero_iff,mul_eq_zero,ha,hb,hδ,and_comm]

private theorem pathModel_step [Fact p.Prime] [Fact r.Prime]
    {a b δ : ZMod p} {c d ε : ZMod r} (ha : a ≠ 0) (hb : b ≠ 0) (hδ : δ ≠ 0)
    (hc : c ≠ 0) (hd : d ≠ 0) {x y : CrossedGrid p r}
    (h : pathStep (pathCommonZero a b δ) x y) :
    directionStep (pathModelPairing a b δ c d ε)
      (signedQuad (pathAxisU p r) (pathAxisV p r) (pathAxisW p r) (pathAxisZ p r)) x y := by
  let P := pathModelPairing a b δ c d ε
  let Q := signedQuad (pathAxisU p r) (pathAxisV p r) (pathAxisW p r) (pathAxisZ p r)
  have hNeg : ∀ q ∈ Q,-q ∈ Q := adjoinSigned_neg _ _ (signedTriple_neg _ _ _)
  have step (u : CrossedGrid p r) (hu : u ∈ Q) (hn : P x u ≠ 0) (h : signedShift u x y) :
      directionStep P Q x y := by
    rcases h with he | he
    · exact ⟨u,hu,hn,he⟩
    · exact ⟨-u,hNeg _ hu,by simpa only [map_neg,neg_ne_zero] using hn,he.trans (sub_eq_add_neg _ _)⟩
  rcases h with ⟨h0,ht,hs⟩ | ⟨h0,ht,hs⟩ | ⟨ht,hs⟩ | ⟨ht,hs⟩
  · refine step _ (Or.inr (Or.inl rfl)) ?_ hs
    dsimp only [P]
    rw [pathModel_u]
    change x.1.2.2 = 0 at h0
    intro he
    have hP : -(a*x.2.1.1) = 0 := congrArg Prod.fst he
    have hR : -(c*x.2.2.2+ε*x.1.2.2) = 0 := congrArg Prod.snd he
    rw [neg_eq_zero] at hP
    rw [h0,mul_zero,add_zero,neg_eq_zero] at hR
    exact ht.elim (fun h => mul_ne_zero ha h hP) (fun h => mul_ne_zero hc h hR)
  · refine step _ (Or.inl (Or.inr (Or.inl rfl))) ?_ hs
    dsimp only [P]
    rw [pathModel_v]
    change x.1.1.2 = 0 at h0
    intro he
    have hP : -(b*x.2.2.1) = 0 := congrArg Prod.fst he
    have hR : ε*x.1.1.2-d*x.2.1.2 = 0 := congrArg Prod.snd he
    rw [neg_eq_zero] at hP
    rw [h0,mul_zero,zero_sub,neg_eq_zero] at hR
    exact ht.elim (fun h => mul_ne_zero hb h hP) (fun h => mul_ne_zero hd h hR)
  · refine step _ (Or.inl (Or.inl (Or.inr (Or.inl rfl)))) ?_ hs
    intro hh
    dsimp only [P] at hh
    rw [pathModel_w] at hh
    have hP : a*x.1.1.1-δ*x.2.2.1 = 0 := congrArg Prod.fst hh
    have hR : d*x.1.2.2 = 0 := congrArg Prod.snd hh
    have he : x.2.2.1 = a*x.1.1.1/δ :=
      (eq_div_iff hδ).mpr (by rw [mul_comm x.2.2.1]; exact (sub_eq_zero.mp hP).symm)
    exact ht.elim (fun h => h (sub_eq_zero.mpr he)) (fun h => mul_ne_zero hd h hR)
  · refine step _ (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl rfl))))) ?_ hs
    intro hh
    dsimp only [P] at hh
    rw [pathModel_z] at hh
    have hP : b*x.1.2.1+δ*x.2.1.1 = 0 := congrArg Prod.fst hh
    have hR : c*x.1.1.2 = 0 := congrArg Prod.snd hh
    have he : x.2.1.1 = -(b*x.1.2.1)/δ :=
      (eq_div_iff hδ).mpr (by rw [mul_comm x.2.1.1]; exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hP))
    exact ht.elim (fun h => h (sub_eq_zero.mpr he)) (fun h => mul_ne_zero hc h hR)

theorem cover_path_model [Fact p.Prime] [Fact r.Prime]
    (cop : p.Coprime r) (hpo : p % 2 = 1) (hro : r % 2 = 1)
    {a b δ : ZMod p} {c d ε : ZMod r} (ha : a ≠ 0) (hb : b ≠ 0) (hδ : δ ≠ 0)
    (hc : c ≠ 0) (hd : d ≠ 0) :
    let P := pathModelPairing a b δ c d ε
    let Q := signedQuad (pathAxisU p r) (pathAxisV p r) (pathAxisW p r) (pathAxisZ p r)
    HasCover (directionStep P Q) (active P Q) := by
  let : NeZero (r*p) := ⟨mul_ne_zero (Fact.out : r.Prime).ne_zero (Fact.out : p.Prime).ne_zero⟩
  have hp : 2 < p := by have := (Fact.out : p.Prime).two_le; omega
  have hr : 2 < r := by have := (Fact.out : r.Prime).two_le; omega
  have hCast : (p : ZMod r) ≠ 0 := ((ZMod.isUnit_iff_coprime p r).mpr cop).ne_zero
  let P := pathModelPairing a b δ c d ε
  let Q := signedQuad (pathAxisU p r) (pathAxisV p r) (pathAxisW p r) (pathAxisZ p r)
  have h := (cover_complementary_paths cop.symm hp hr hpo hro hCast
    (pathCommonZero a b δ) (path_common_zero_iff ha hb hδ)).mono_rel
      (fun _ _ h => pathModel_step (ε := ε) ha hb hδ hc hd h)
  have hActive : active P Q = {x | x ≠ 0} := by
    ext x
    constructor
    · rintro ⟨q,_,hn⟩ rfl
      exact hn (by rw [map_zero,AddMonoidHom.zero_apply])
    · intro hx
      obtain ⟨f,_,_,hF⟩ := h
      obtain ⟨q,hq,hn,_⟩ := hF x hx
      exact ⟨q,hq,hn⟩
  change HasCover (directionStep P Q) (active P Q)
  rw [hActive]
  exact h

private theorem indexed_signed_quad {G : Type*} [AddCommGroup G] (u v w z : G) :
    indexedSignedDirections (![u,v,w,z] : Fin 4 → G) = signedQuad u v w z := by
  ext x
  constructor
  · rintro ⟨i,hi⟩
    fin_cases i <;>
      simp only [signedQuad,signedTriple,adjoinSigned,Set.mem_ofPred_eq,Set.mem_empty_iff_false,false_or] <;>
      simp at hi <;> tauto
  · rintro ((((h | he | he) | he | he) | he | he) | he | he)
    · exact h.elim
    · exact ⟨3,Or.inl he⟩
    · exact ⟨3,Or.inr he⟩
    · exact ⟨2,Or.inl he⟩
    · exact ⟨2,Or.inr he⟩
    · exact ⟨1,Or.inl he⟩
    · exact ⟨1,Or.inr he⟩
    · exact ⟨0,Or.inl he⟩
    · exact ⟨0,Or.inr he⟩

private theorem path_model_surjective [Fact p.Prime] [Fact r.Prime]
    {a b δ : ZMod p} {c d ε : ZMod r}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    Function.Surjective (directionProfile (pathModelPairing a b δ c d ε)
      (![pathAxisU p r,pathAxisV p r,pathAxisW p r,pathAxisZ p r] : Fin 4 → CrossedGrid p r)) := by
  intro f
  let s₁ := -(f 0).1/a
  let s₂ := -(f 1).1/b
  let t₁ := ((f 2).1+δ*s₂)/a
  let t₂ := ((f 3).1-δ*s₁)/b
  let u₁ := (f 3).2/c
  let u₂ := (f 2).2/d
  let v₁ := (ε*u₁-(f 1).2)/d
  let v₂ := (-(f 0).2-ε*u₂)/c
  let x : CrossedGrid p r := (((t₁,u₁),(t₂,u₂)),((s₁,v₁),(s₂,v₂)))
  refine ⟨x,?_⟩
  funext i
  fin_cases i
  · change pathModelPairing a b δ c d ε x (pathAxisU p r) = f 0
    rw [pathModel_u]
    apply Prod.ext
    · change -(a*(-(f 0).1/a)) = (f 0).1
      rw [mul_comm a,div_mul_cancel₀ _ ha,neg_neg]
    · change -(c*((-(f 0).2-ε*u₂)/c)+ε*u₂) = (f 0).2
      rw [mul_comm c,div_mul_cancel₀ _ hc,sub_add_cancel,neg_neg]
  · change pathModelPairing a b δ c d ε x (pathAxisV p r) = f 1
    rw [pathModel_v]
    apply Prod.ext
    · change -(b*(-(f 1).1/b)) = (f 1).1
      rw [mul_comm b,div_mul_cancel₀ _ hb,neg_neg]
    · change ε*u₁-d*((ε*u₁-(f 1).2)/d) = (f 1).2
      rw [mul_comm d,div_mul_cancel₀ _ hd]
      ring
  · change pathModelPairing a b δ c d ε x (pathAxisW p r) = f 2
    rw [pathModel_w]
    apply Prod.ext
    · change a*(((f 2).1+δ*s₂)/a)-δ*s₂ = (f 2).1
      rw [mul_comm a,div_mul_cancel₀ _ ha,add_sub_cancel_right]
    · change d*((f 2).2/d) = (f 2).2
      rw [mul_comm d,div_mul_cancel₀ _ hd]
  · change pathModelPairing a b δ c d ε x (pathAxisZ p r) = f 3
    rw [pathModel_z]
    apply Prod.ext
    · change b*(((f 3).1-δ*s₁)/b)+δ*s₁ = (f 3).1
      rw [mul_comm b,div_mul_cancel₀ _ hb,sub_add_cancel]
    · change c*((f 3).2/c) = (f 3).2
      rw [mul_comm c,div_mul_cancel₀ _ hc]

/-- The two prime support graphs are complementary paths. The first
factor has the right internal edge, and the second has the left one. -/
theorem cover_signedQuad_complementary_paths {G K : Type*} [AddCommGroup G] [AddCommGroup K]
    (hp : p.Prime) (hr : r.Prime) (hpo : p % 2 = 1) (hro : r % 2 = 1) (cop : p.Coprime r)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ x,B x x = 0) (hAltD : ∀ x,D x x = 0) (u v w z : G × K)
    (ha : B u.1 w.1 ≠ 0) (hb : B v.1 z.1 ≠ 0) (hδ : B w.1 z.1 ≠ 0)
    (hc : D u.2 z.2 ≠ 0) (hd : D v.2 w.2 ≠ 0)
    (hBuv : B u.1 v.1 = 0) (hBuz : B u.1 z.1 = 0) (hBvw : B v.1 w.1 = 0)
    (hDuw : D u.2 w.2 = 0) (hDvz : D v.2 z.2 = 0) (hDwz : D w.2 z.2 = 0) :
    HasCover (directionStep (productPairing B D) (signedQuad u v w z))
      (active (productPairing B D) (signedQuad u v w z)) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact r.Prime := ⟨hr⟩
  let a := B u.1 w.1
  let b := B v.1 z.1
  let δ := B w.1 z.1
  let c := D u.2 z.2
  let d := D v.2 w.2
  let ε := D u.2 v.2
  let E := pathModelPairing a b δ c d ε
  let P := productPairing B D
  let q : Fin 4 → G × K := ![u,v,w,z]
  let v' : Fin 4 → CrossedGrid p r := ![pathAxisU p r,pathAxisV p r,pathAxisW p r,pathAxisZ p r]
  have hAltE : ∀ x,E x x = 0 := pathModel_alt a b δ c d ε
  have hAltP (x : G × K) : P x x = 0 := Prod.ext (hAltB x.1) (hAltD x.2)
  have h01 : E (v' 0) (v' 1) = P (q 0) (q 1) := by
    change pathModelPairing a b δ c d ε (pathAxisU p r) (pathAxisV p r) = (B u.1 v.1,D u.2 v.2)
    rw [pathModel_v]
    simp [pathAxisU,crossAxis₁,hBuv,ε]
  have h02 : E (v' 0) (v' 2) = P (q 0) (q 2) := by
    change pathModelPairing a b δ c d ε (pathAxisU p r) (pathAxisW p r) = (B u.1 w.1,D u.2 w.2)
    rw [pathModel_w]
    simp [pathAxisU,crossAxis₁,a,hDuw]
  have h03 : E (v' 0) (v' 3) = P (q 0) (q 3) := by
    change pathModelPairing a b δ c d ε (pathAxisU p r) (pathAxisZ p r) = (B u.1 z.1,D u.2 z.2)
    rw [pathModel_z]
    simp [pathAxisU,crossAxis₁,c,hBuz]
  have h12 : E (v' 1) (v' 2) = P (q 1) (q 2) := by
    change pathModelPairing a b δ c d ε (pathAxisV p r) (pathAxisW p r) = (B v.1 w.1,D v.2 w.2)
    rw [pathModel_w]
    simp [pathAxisV,crossAxis₂,d,hBvw]
  have h13 : E (v' 1) (v' 3) = P (q 1) (q 3) := by
    change pathModelPairing a b δ c d ε (pathAxisV p r) (pathAxisZ p r) = (B v.1 z.1,D v.2 z.2)
    rw [pathModel_z]
    simp [pathAxisV,crossAxis₂,b,hDvz]
  have h23 : E (v' 2) (v' 3) = P (q 2) (q 3) := by
    change pathModelPairing a b δ c d ε (pathAxisW p r) (pathAxisZ p r) = (B w.1 z.1,D w.2 z.2)
    rw [pathModel_z]
    simp [pathAxisW,crossAxis₁,δ,hDwz]
  have hUp (i j : Fin 4) (hij : i < j) : E (v' i) (v' j) = P (q i) (q j) := by
    fin_cases i <;> fin_cases j <;> first
    | exact h01
    | exact h02
    | exact h03
    | exact h12
    | exact h13
    | exact h23
    | simp [Fin.lt_def] at hij
  have hM : (fun i j => E (v' i) (v' j)) = fun i j => P (q i) (q j) := by
    funext i j
    rcases lt_trichotomy i j with h | rfl | h
    · exact hUp i j h
    · rw [hAltE,hAltP]
    · rw [pairing_skew E hAltE (v' i) (v' j),pairing_skew P hAltP (q i) (q j),hUp j i h]
  have hCov : HasCover (directionStep E (indexedSignedDirections v')) (active E (indexedSignedDirections v')) := by
    change HasCover (directionStep E (indexedSignedDirections ![pathAxisU p r,pathAxisV p r,pathAxisW p r,pathAxisZ p r]))
      (active E (indexedSignedDirections ![pathAxisU p r,pathAxisV p r,pathAxisW p r,pathAxisZ p r]))
    rw [indexed_signed_quad]
    exact cover_path_model (ε := ε) cop hpo hro ha hb hδ hc hd
  have hProf := cover_of_surjective_profiles E hAltE v'
    (path_model_surjective (δ := δ) (ε := ε) ha hb hc hd) hCov
  rw [hM] at hProf
  have hFinal := cover_from_direction_matrix P q hProf
  change HasCover (directionStep P (indexedSignedDirections ![u,v,w,z]))
      (active P (indexedSignedDirections ![u,v,w,z])) at hFinal
  rwa [indexed_signed_quad] at hFinal

open OMA.S_mo_482432

set_option maxHeartbeats 800000 in
/-- The exact four-direction inequality when the two prime supports
are complementary paths. -/
theorem mo_482432_four_complementary_paths {p r n : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hpo : p % 2 = 1) (hro : r % 2 = 1) (cop : p.Coprime r)
    (P Q : Finset (Vec (p*r) n)) (u v w z : Vec (p*r) n) (hQ : Q = {u,v,w,z})
    (ha : (ZMod.chineseRemainder cop (pairing u w)).1 ≠ 0)
    (hb : (ZMod.chineseRemainder cop (pairing v z)).1 ≠ 0)
    (hδ : (ZMod.chineseRemainder cop (pairing w z)).1 ≠ 0)
    (hc : (ZMod.chineseRemainder cop (pairing u z)).2 ≠ 0)
    (hd : (ZMod.chineseRemainder cop (pairing v w)).2 ≠ 0)
    (hBuv : (ZMod.chineseRemainder cop (pairing u v)).1 = 0)
    (hBuz : (ZMod.chineseRemainder cop (pairing u z)).1 = 0)
    (hBvw : (ZMod.chineseRemainder cop (pairing v w)).1 = 0)
    (hDuw : (ZMod.chineseRemainder cop (pairing u w)).2 = 0)
    (hDvz : (ZMod.chineseRemainder cop (pairing v z)).2 = 0)
    (hDwz : (ZMod.chineseRemainder cop (pairing w z)).2 = 0)
    (detects : ∀ x ∈ P,∃ q ∈ Q,pairing x q ≠ 0) :
    P.card ≤ (values P Q).ncard := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero r := ⟨hr.ne_zero⟩
  let : NeZero (p*r) := ⟨mul_ne_zero hp.ne_zero hr.ne_zero⟩
  let f := vectorsCRT cop n
  let e := f.symm
  let A := signedQuad u v w z
  let B : Pairing (Vec p n) (ZMod p) := matrixPairing
  let D : Pairing (Vec r n) (ZMod r) := matrixPairing
  have hPair (x y : Vec (p*r) n) :
      ZMod.chineseRemainder cop (pairing x y) = (B (f x).1 (f y).1,D (f x).2 (f y).2) :=
    vectorsCRT_pairing cop x y
  have hFirst (x y : Vec (p*r) n) :
      (ZMod.chineseRemainder cop (pairing x y)).1 = B (f x).1 (f y).1 :=
    congrArg (fun t : ZMod p × ZMod r => t.1) (hPair x y)
  have hSecond (x y : Vec (p*r) n) :
      (ZMod.chineseRemainder cop (pairing x y)).2 = D (f x).2 (f y).2 :=
    congrArg (fun t : ZMod p × ZMod r => t.2) (hPair x y)
  apply matrix_values_bound_of_cover P Q A (fun q => by rw [hQ]; exact mem_signedQuad_iff) ?_ detects
  refine cover_via_zero_equiv e (productPairing B D) matrixPairing A ?_ ?_
  · intro x y
    have he : ZMod.chineseRemainder cop (matrixPairing (e x) (e y)) = productPairing B D x y := by
      have h := hPair (e x) (e y)
      change ZMod.chineseRemainder cop (pairing (e x) (e y)) = (B x.1 y.1,D x.2 y.2)
      simpa only [f,e,AddEquiv.apply_symm_apply] using h
    rw [← he]
    constructor
    · intro he'
      exact (ZMod.chineseRemainder cop).injective (he'.trans (map_zero _).symm)
    · intro he'
      rw [he',map_zero]
  · have hA : e ⁻¹' A = signedQuad (f u) (f v) (f w) (f z) := by
      change e ⁻¹' adjoinSigned u (signedTriple v w z) = _
      rw [preimage_adjoinSigned_equiv,preimage_signedTriple]
      rfl
    rw [hA]
    simp only [hFirst,hSecond] at ha hb hδ hc hd hBuv hBuz hBvw hDuw hDvz hDwz
    exact cover_signedQuad_complementary_paths hp hr hpo hro cop B D matrixPairing_alt matrixPairing_alt
      (f u) (f v) (f w) (f z) ha hb hδ hc hd hBuv hBuz hBvw hDuw hDvz hDwz

end NonorthogonalSums

#print axioms NonorthogonalSums.cover_path_model
#print axioms NonorthogonalSums.cover_signedQuad_complementary_paths
#print axioms NonorthogonalSums.mo_482432_four_complementary_paths
