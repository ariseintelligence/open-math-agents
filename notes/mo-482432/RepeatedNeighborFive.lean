import RepeatedNeighborPairs
import NeighborPlanSinglePair

namespace NonorthogonalSums

universe u v

variable {G : Type u} {K : Type v} [AddCommGroup G] [AddCommGroup K] [Finite G] [Finite K]

omit [Finite G] [Finite K] in
private theorem projected_tail_cover_empty {p r : ℕ}
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r)) :
    ProjectedTailCover B D (∅ : Set (G × K)) := by
  intro G' K' _ _ _ _ _ _ B' D' _ _ f _ _ _
  have hs : active (productPairing B' D') (f '' ∅) = ∅ := by
    ext z
    simp [active]
  rw [hs]
  exact HasCover.empty

private theorem mem_signed_family {H : Type*} [AddCommGroup H] {z : H} {W T : Set H} :
    z ∈ adjoinSignedFamily W T ↔ z ∈ T ∨ z ∈ W ∨ -z ∈ W := by
  change (z ∈ T ∨ z ∈ W ∨ ∃ a, a ∈ W ∧ -a = z) ↔ _
  constructor
  · rintro (hz | hz | ⟨a, ha, rfl⟩)
    · exact Or.inl hz
    · exact Or.inr (Or.inl hz)
    · exact Or.inr (Or.inr (by simpa only [neg_neg] using ha))
  · rintro (hz | hz | hz)
    · exact Or.inl hz
    · exact Or.inr (Or.inl hz)
    · exact Or.inr (Or.inr ⟨-z, hz, neg_neg z⟩)

private theorem signed_family_of_two_signs {H : Type*} [AddCommGroup H]
    (u v w x y X Y : H) (T : Set H) (hx : X = x ∨ X = -x) (hy : Y = y ∨ Y = -y) :
    adjoinSignedFamily {X,Y} (adjoinSigned w (adjoinSigned u (adjoinSigned v T))) =
      adjoinSignedFamily {z | z ∈ [u,v,w,x,y]} T := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> ext z <;>
    simp only [adjoinSigned, mem_signed_family, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff, List.mem_cons, List.not_mem_nil, false_or,
      neg_eq_iff_eq_neg, neg_neg, or_assoc, or_comm, or_left_comm]

private theorem five_double_levels :
    ∀ a b : ZMod 5, a ≠ 0 → b ≠ 0 → b ≠ a → b ≠ -a →
      b = a + a ∨ b = -(a + a) := by decide

private theorem five_doubles_outward :
    ∀ a : ZMod 5, a ≠ 0 →
      (a + a ≠ 0 ∧ a + a ≠ -a ∧ a + a ≠ a) ∧
      (-(a + a) ≠ 0 ∧ -(a + a) ≠ -a ∧ -(a + a) ≠ a) ∧ -(a + a) ≠ a + a := by
  decide

set_option maxHeartbeats 1400000 in
/-- At the first prime five, two cross pairings can separate the reserved
positions of two repeated pairs. The original tail is preserved. -/
theorem cover_product_two_repeated_neighbor_pairs_at_five_with_probes {r : ℕ}
    (hG : ∀ a : G, 5 • a = 0) (hK : ∀ a : K, r • a = 0)
    (B : Pairing G (ZMod 5)) (D : Pairing K (ZMod r))
    (hAltB : ∀ a, B a a = 0) (hAltD : ∀ a, D a a = 0)
    (u v w x y : G × K) (T : Set (G × K)) (negT : ∀ z ∈ T, -z ∈ T)
    (hA : B u.1 v.1 ≠ 0) (hB : B u.1 x.1 ≠ 0)
    (hAeq : B u.1 w.1 = B u.1 v.1) (hBeq : B u.1 y.1 = B u.1 x.1)
    (hShift : B w.1 v.1 ≠ 0) (hOrthPair : D w.2 v.2 = 0)
    (hSep : B u.1 x.1 ≠ B u.1 v.1 ∧ B u.1 x.1 ≠ -(B u.1 v.1))
    (hV : D u.2 v.2 = 0) (hW : D u.2 w.2 = 0) (hX : D u.2 x.2 = 0) (hY : D u.2 y.2 = 0)
    (hCrossX : D x.2 v.2 ≠ 0) (hCrossY : D y.2 v.2 ≠ 0 ∨ D y.2 w.2 ≠ 0)
    (hTail : ∀ z ∈ T, B z.1 u.1 = 0 ∧ D u.2 z.2 = 0)
    (core : ProjectedTailCover B D T) :
    HasCover (directionStep (productPairing B D) (adjoinSignedFamily {z | z ∈ [u,v,w,x,y]} T))
      (active (productPairing B D) (adjoinSignedFamily {z | z ∈ [u,v,w,x,y]} T)) := by
  classical
  let a := B u.1 v.1
  have ⟨outwardPlus, outwardMinus, distinctLevels⟩ := five_doubles_outward a hA
  suffices orient : ∀ X Y : G × K, (X = x ∨ X = -x) → (Y = y ∨ Y = -y) →
      B u.1 X.1 = -(a + a) → B u.1 Y.1 = a + a →
      D u.2 X.2 = 0 → D u.2 Y.2 = 0 →
      D X.2 v.2 ≠ 0 → (D Y.2 v.2 ≠ 0 ∨ D Y.2 w.2 ≠ 0) →
      HasCover (directionStep (productPairing B D) (adjoinSignedFamily {z | z ∈ [u,v,w,x,y]} T))
        (active (productPairing B D) (adjoinSignedFamily {z | z ∈ [u,v,w,x,y]} T)) by
    rcases five_double_levels a (B u.1 x.1) hA hB hSep.1 hSep.2 with positive | negative
    · have levelY := hBeq.trans positive
      exact orient (-x) y (Or.inr rfl) (Or.inl rfl)
        (by simpa only [Prod.fst_neg, map_neg] using congrArg Neg.neg positive) levelY
        (by simpa only [Prod.snd_neg, map_neg, neg_eq_zero] using hX) hY
        (by simpa only [Prod.snd_neg, map_neg, AddMonoidHom.neg_apply, neg_ne_zero] using hCrossX) hCrossY
    · have levelY := hBeq.trans negative
      exact orient x (-y) (Or.inl rfl) (Or.inr rfl) negative
        (by simpa only [Prod.fst_neg, map_neg, neg_neg] using congrArg Neg.neg levelY)
        hX (by simpa only [Prod.snd_neg, map_neg, neg_eq_zero] using hY) hCrossX
        (by simpa only [Prod.snd_neg, map_neg, AddMonoidHom.neg_apply, neg_ne_zero] using hCrossY)
  intro X Y signX signY levelX levelY orthX orthY probeX probeY
  let W : Set (G × K) := {X, Y}
  have hSet : adjoinSignedFamily W (adjoinSigned w (adjoinSigned u (adjoinSigned v T))) =
      adjoinSignedFamily {z | z ∈ [u,v,w,x,y]} T :=
    signed_family_of_two_signs u v w x y X Y T signX signY
  rw [← hSet]
  apply cover_product_with_shifted_family_with_probes_preserving (by decide) (by decide)
    hG hK B D hAltB hAltD u v w T negT hA (fun z hz => (hTail z hz).1)
    hAeq hShift hV hW (fun z hz => (hTail z hz).2) W
  · intro z hz
    rcases (show z = X ∨ z = Y from hz) with rfl | rfl
    · simpa only [levelX] using outwardMinus
    · simpa only [levelY] using outwardPlus
  · right
    refine ⟨hOrthPair, ?_⟩
    intro z hz
    rcases (show z = X ∨ z = Y from hz) with rfl | rfl
    · exact ⟨fun _ => probeX, fun he => (distinctLevels (levelX.symm.trans he)).elim⟩
    · exact ⟨fun he => (distinctLevels (he.symm.trans levelY)).elim, fun _ => probeY⟩
  · intro s hs t ht he
    rcases (show s = X ∨ s = Y from hs) with hs' | hs' <;>
      rcases (show t = X ∨ t = Y from ht) with ht' | ht' <;> subst s <;> subst t
    · rfl
    · exact (distinctLevels (levelX.symm.trans (he.trans levelY))).elim
    · exact (distinctLevels (levelX.symm.trans (he.symm.trans levelY))).elim
    · rfl
  · intro z hz
    rcases (show z = X ∨ z = Y from hz) with rfl | rfl
    · exact orthX
    · exact orthY
  · intro L K' _ _ hAnn D' hD' f hNeg hFirst hSecond
    exact core L K' (fun z => Subtype.ext (hG z.1)) hAnn (pullPairing B L.subtype) D'
      (fun z => hAltB z.1) hD' f hNeg hFirst hSecond

/-- A bipartite graph on two pairs has at most one edge, or its vertices
can be named so the negative and positive reserved rows both have probes. -/
private theorem cross_pair_cases (a b c d : Prop) :
    (¬a ∧ (¬b ∨ ¬d)) ∨ (¬c ∧ (¬d ∨ ¬b)) ∨ (¬a ∧ ¬c) ∨ (¬b ∧ ¬d) ∨
    (b ∧ c ∧ d) ∨ (a ∧ c ∧ d) ∨ (a ∧ b ∧ d) ∨ (a ∧ b ∧ c) := by
  classical
  tauto

set_option maxHeartbeats 2200000 in
/-- At the first prime five, a center with four neighbors in two repeated,
distinct magnitudes admits a cover for all second-prime cross pairings. -/
theorem cover_product_two_repeated_neighbor_pairs_at_five {r : ℕ}
    (hr : r.Prime) (cop : Nat.Coprime 5 r) (hro : r % 2 = 1)
    (hG : ∀ a : G, 5 • a = 0) (hK : ∀ a : K, r • a = 0)
    (B : Pairing G (ZMod 5)) (D : Pairing K (ZMod r))
    (hAltB : ∀ a, B a a = 0) (hAltD : ∀ a, D a a = 0)
    (u v w x y : G × K)
    (hA : B u.1 v.1 ≠ 0) (hB : B u.1 x.1 ≠ 0)
    (hAeq : B u.1 w.1 = B u.1 v.1) (hBeq : B u.1 y.1 = B u.1 x.1)
    (hSep : B u.1 x.1 ≠ B u.1 v.1 ∧ B u.1 x.1 ≠ -(B u.1 v.1))
    (hV : D u.2 v.2 = 0) (hW : D u.2 w.2 = 0) (hX : D u.2 x.2 = 0) (hY : D u.2 y.2 = 0) :
    HasCover (directionStep (productPairing B D) (adjoinSignedFamily {z | z ∈ [u,v,w,x,y]} ∅))
      (active (productPairing B D) (adjoinSignedFamily {z | z ∈ [u,v,w,x,y]} ∅)) := by
  classical
  have negEmpty : ∀ z ∈ (∅ : Set (G × K)), -z ∈ (∅ : Set (G × K)) := by simp
  have orthEmpty : ∀ z ∈ (∅ : Set (G × K)), B z.1 u.1 = 0 ∧ D u.2 z.2 = 0 := by simp
  have core := projected_tail_cover_empty B D
  by_cases hAllowed : (B w.1 v.1 = 0 ∨ D w.2 v.2 ≠ 0) ∨ (B y.1 x.1 = 0 ∨ D y.2 x.2 ≠ 0)
  · exact cover_product_two_repeated_neighbor_pairs (by decide) hr (by decide) hro hG hK B D hAltB hAltD
      u v w x y ∅ negEmpty hA hB hAeq hBeq
      (hAllowed.imp_right Or.inl) hSep hV hW hX hY orthEmpty core
  have shiftWV : B w.1 v.1 ≠ 0 := fun h => hAllowed (Or.inl (Or.inl h))
  have shiftYX : B y.1 x.1 ≠ 0 := fun h => hAllowed (Or.inr (Or.inl h))
  have orthWV : D w.2 v.2 = 0 := not_ne_iff.mp (fun h => hAllowed (Or.inl (Or.inr h)))
  have orthYX : D y.2 x.2 = 0 := not_ne_iff.mp (fun h => hAllowed (Or.inr (Or.inr h)))
  have flipD {a b : K} : D a b = 0 ↔ D b a = 0 := by
    rw [pairing_skew D hAltD a b, neg_eq_zero]
  have flipB {a b : G} : B a b ≠ 0 ↔ B b a ≠ 0 := by
    rw [pairing_skew B hAltB a b, neg_ne_zero]
  have sepRev : B u.1 v.1 ≠ B u.1 x.1 ∧ B u.1 v.1 ≠ -(B u.1 x.1) :=
    ⟨hSep.1.symm, fun he => hSep.2 (by simpa only [neg_neg] using (congrArg Neg.neg he).symm)⟩
  have withProbes (a b c d : G × K)
      (ha : B u.1 a.1 ≠ 0) (hc : B u.1 c.1 ≠ 0)
      (hab : B u.1 b.1 = B u.1 a.1) (hcd : B u.1 d.1 = B u.1 c.1)
      (shift : B b.1 a.1 ≠ 0) (orth : D b.2 a.2 = 0)
      (sep : B u.1 c.1 ≠ B u.1 a.1 ∧ B u.1 c.1 ≠ -(B u.1 a.1))
      (oa : D u.2 a.2 = 0) (ob : D u.2 b.2 = 0) (oc : D u.2 c.2 = 0) (od : D u.2 d.2 = 0)
      (pc : D c.2 a.2 ≠ 0) (pd : D d.2 a.2 ≠ 0 ∨ D d.2 b.2 ≠ 0)
      (same : {z : G × K | z ∈ [u,a,b,c,d]} = {z | z ∈ [u,v,w,x,y]}) :
      HasCover (directionStep (productPairing B D) (adjoinSignedFamily {z | z ∈ [u,v,w,x,y]} ∅))
        (active (productPairing B D) (adjoinSignedFamily {z | z ∈ [u,v,w,x,y]} ∅)) := by
    rw [← same]
    exact cover_product_two_repeated_neighbor_pairs_at_five_with_probes hG hK B D hAltB hAltD
      u a b c d ∅ negEmpty ha hc hab hcd shift orth sep oa ob oc od pc pd orthEmpty core
  let q : Fin 5 → G × K := ![u,v,w,x,y]
  have hIndexed : indexedSignedDirections q = adjoinSignedFamily {z | z ∈ [u,v,w,x,y]} ∅ := by
    ext z
    simp [indexedSignedDirections, mem_signed_family, q, Fin.exists_fin_succ, neg_eq_iff_eq_neg,
      or_assoc, or_comm, or_left_comm]
  have sparse (a b : Fin 5) (hSecond : ∀ i j, j ≠ a → j ≠ b → D (q i).2 (q j).2 = 0) :
      HasCover (directionStep (productPairing B D) (adjoinSignedFamily {z | z ∈ [u,v,w,x,y]} ∅))
        (active (productPairing B D) (adjoinSignedFamily {z | z ∈ [u,v,w,x,y]} ∅)) := by
    rw [← hIndexed]
    exact cover_product_with_single_second_pair (by decide) hr cop (by decide) hro
      B D hAltB hAltD q a b hSecond
  have hvu := flipD.mp hV
  have hwu := flipD.mp hW
  have hxu := flipD.mp hX
  have hyu := flipD.mp hY
  have hvw := flipD.mp orthWV
  have hxy := flipD.mp orthYX
  rcases cross_pair_cases (D x.2 v.2 = 0) (D y.2 v.2 = 0) (D x.2 w.2 = 0) (D y.2 w.2 = 0) with
    ⟨ax, ay⟩ | ⟨ax, ay⟩ | ⟨ax, aw⟩ | ⟨ay, aw⟩ | ⟨hb, hc, hd⟩ | ⟨ha, hc, hd⟩ |
    ⟨ha, hb, hd⟩ | ⟨ha, hb, hc⟩
  · exact withProbes v w x y hA hB hAeq hBeq shiftWV orthWV hSep hV hW hX hY ax ay rfl
  · apply withProbes w v x y (by rwa [hAeq]) hB hAeq.symm hBeq
      (flipB.mp shiftWV) (flipD.mp orthWV)
      (by simpa only [hAeq] using hSep) hW hV hX hY ax ay
    ext z
    simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_comm, or_left_comm]
  · apply withProbes x y v w hB hA hBeq hAeq shiftYX orthYX sepRev hX hY hV hW
      (fun h => ax (flipD.mp h)) (Or.inl fun h => aw (flipD.mp h))
    ext z
    simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_comm, or_left_comm]
  · apply withProbes y x v w (by rwa [hBeq]) hA hBeq.symm hAeq
      (flipB.mp shiftYX) (flipD.mp orthYX)
      (by simpa only [hBeq] using sepRev) hY hX hV hW
      (fun h => ay (flipD.mp h)) (Or.inl fun h => aw (flipD.mp h))
    ext z
    simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_comm, or_left_comm]
  · apply sparse 1 3
    have hb' := flipD.mp hb
    have hc' := flipD.mp hc
    have hd' := flipD.mp hd
    intro i j hi hj
    fin_cases i <;> fin_cases j <;> first
    | exact (hi rfl).elim
    | exact (hj rfl).elim
    | exact hAltD _
    | assumption
  · apply sparse 1 4
    have ha' := flipD.mp ha
    have hc' := flipD.mp hc
    have hd' := flipD.mp hd
    intro i j hi hj
    fin_cases i <;> fin_cases j <;> first
    | exact (hi rfl).elim
    | exact (hj rfl).elim
    | exact hAltD _
    | assumption
  · apply sparse 2 3
    have ha' := flipD.mp ha
    have hb' := flipD.mp hb
    have hd' := flipD.mp hd
    intro i j hi hj
    fin_cases i <;> fin_cases j <;> first
    | exact (hi rfl).elim
    | exact (hj rfl).elim
    | exact hAltD _
    | assumption
  · apply sparse 2 4
    have ha' := flipD.mp ha
    have hb' := flipD.mp hb
    have hc' := flipD.mp hc
    intro i j hi hj
    fin_cases i <;> fin_cases j <;> first
    | exact (hi rfl).elim
    | exact (hj rfl).elim
    | exact hAltD _
    | assumption

private theorem three_nonzero_levels :
    ∀ a b : ZMod 3, a ≠ 0 → b ≠ 0 → b = a ∨ b = -a := by decide

private theorem signed_family_replace_second_of_pairs {H : Type*} [AddCommGroup H]
    (u v w x y W Y : H) (hw : W = w ∨ W = -w) (hy : Y = y ∨ Y = -y) :
    adjoinSignedFamily {z | z ∈ [u,v,W,x,Y]} ∅ = adjoinSignedFamily {z | z ∈ [u,v,w,x,y]} ∅ := by
  rcases hw with rfl | rfl <;> rcases hy with rfl | rfl <;> ext z <;>
    simp [mem_signed_family, neg_eq_iff_eq_neg, or_assoc, or_comm, or_left_comm]

set_option maxHeartbeats 1700000 in
/-- A five-direction family with two distinct repeated magnitudes admits the
product cover for any distinct odd primes. Either sign of each repeated value
may occur in the original family. -/
theorem cover_product_five_two_repeated_neighbor_pairs {p r : ℕ}
    (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r) (hpo : p % 2 = 1) (hro : r % 2 = 1)
    (hG : ∀ a : G, p • a = 0) (hK : ∀ a : K, r • a = 0)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ a, B a a = 0) (hAltD : ∀ a, D a a = 0)
    (u v w x y : G × K)
    (hA : B u.1 v.1 ≠ 0) (hB : B u.1 x.1 ≠ 0)
    (hWmag : B u.1 w.1 = B u.1 v.1 ∨ B u.1 w.1 = -(B u.1 v.1))
    (hYmag : B u.1 y.1 = B u.1 x.1 ∨ B u.1 y.1 = -(B u.1 x.1))
    (hSep : B u.1 x.1 ≠ B u.1 v.1 ∧ B u.1 x.1 ≠ -(B u.1 v.1))
    (hV : D u.2 v.2 = 0) (hW : D u.2 w.2 = 0) (hX : D u.2 x.2 = 0) (hY : D u.2 y.2 = 0) :
    HasCover (directionStep (productPairing B D) (adjoinSignedFamily {z | z ∈ [u,v,w,x,y]} ∅))
      (active (productPairing B D) (adjoinSignedFamily {z | z ∈ [u,v,w,x,y]} ∅)) := by
  have orient (z : G × K) (a : ZMod p) (hm : B u.1 z.1 = a ∨ B u.1 z.1 = -a)
      (ho : D u.2 z.2 = 0) :
      ∃ t : G × K, (t = z ∨ t = -z) ∧ B u.1 t.1 = a ∧ D u.2 t.2 = 0 := by
    rcases hm with pos | neg
    · exact ⟨z, Or.inl rfl, pos, ho⟩
    · exact ⟨-z, Or.inr rfl,
        by simpa only [Prod.fst_neg, map_neg, neg_neg] using congrArg Neg.neg neg,
        by simpa only [Prod.snd_neg, map_neg, neg_eq_zero] using ho⟩
  obtain ⟨W,signW,levelW,orthW⟩ := orient w _ hWmag hW
  obtain ⟨Y,signY,levelY,orthY⟩ := orient y _ hYmag hY
  rw [← signed_family_replace_second_of_pairs u v w x y W Y signW signY]
  by_cases pFive : p = 5
  · subst p
    exact cover_product_two_repeated_neighbor_pairs_at_five hr cop hro hG hK B D hAltB hAltD
      u v W x Y hA hB levelW levelY hSep hV orthW hX orthY
  by_cases pLarge : 5 < p
  · exact cover_product_two_repeated_neighbor_pairs hp hr hpo hro hG hK B D hAltB hAltD
      u v W x Y ∅ (by simp) hA hB levelW levelY (Or.inr (Or.inr pLarge))
      hSep hV orthW hX orthY (by simp) (projected_tail_cover_empty B D)
  have pThree : p = 3 := by
    have hp2 := hp.two_le
    omega
  subst p
  rcases three_nonzero_levels (B u.1 v.1) (B u.1 x.1) hA hB with same | opposite
  · exact (hSep.1 same).elim
  · exact (hSep.2 opposite).elim

open OMA.S_mo_482432

set_option maxHeartbeats 1300000 in
/-- The original cardinality inequality at a product of distinct odd primes,
for five directions whose center sees two distinct repeated magnitudes modulo the first prime
and is orthogonal to every direction modulo the other prime. -/
theorem mo_482432_two_prime_five_two_repeated_neighbor_pairs {p r n : ℕ}
    (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r) (hpo : p % 2 = 1) (hro : r % 2 = 1)
    (P Q : Finset (Vec (p*r) n)) (u v w x y : Vec (p*r) n)
    (hQ : Q = [u,v,w,x,y].toFinset)
    (hA : (ZMod.chineseRemainder cop (pairing u v)).1 ≠ 0)
    (hB : (ZMod.chineseRemainder cop (pairing u x)).1 ≠ 0)
    (hWmag : (ZMod.chineseRemainder cop (pairing u w)).1 = (ZMod.chineseRemainder cop (pairing u v)).1 ∨
      (ZMod.chineseRemainder cop (pairing u w)).1 = -(ZMod.chineseRemainder cop (pairing u v)).1)
    (hYmag : (ZMod.chineseRemainder cop (pairing u y)).1 = (ZMod.chineseRemainder cop (pairing u x)).1 ∨
      (ZMod.chineseRemainder cop (pairing u y)).1 = -(ZMod.chineseRemainder cop (pairing u x)).1)
    (hSep : (ZMod.chineseRemainder cop (pairing u x)).1 ≠ (ZMod.chineseRemainder cop (pairing u v)).1 ∧
      (ZMod.chineseRemainder cop (pairing u x)).1 ≠ -(ZMod.chineseRemainder cop (pairing u v)).1)
    (hOrth : ∀ z ∈ Q, (ZMod.chineseRemainder cop (pairing u z)).2 = 0)
    (detect : ∀ z ∈ P, ∃ t ∈ Q, pairing z t ≠ 0) :
    P.card ≤ (values P Q).ncard := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero r := ⟨hr.ne_zero⟩
  let F := vectorsCRT cop n
  let B : Pairing (Vec p n) (ZMod p) := matrixPairing
  let D : Pairing (Vec r n) (ZMod r) := matrixPairing
  let L := [u,v,w,x,y]
  let W : Set (Vec (p*r) n) := {z | z ∈ L}
  have hSigned : signedDirectionsOfFinset Q = adjoinSignedFamily W ∅ := by
    ext z
    rw [mem_signed_family]
    simp only [W, Set.notMem_empty, false_or, Set.mem_ofPred_eq]
    change (∃ t ∈ Q, z = t ∨ z = -t) ↔ z ∈ L ∨ -z ∈ L
    rw [show Q = L.toFinset from hQ]
    simp only [List.mem_toFinset]
    constructor
    · rintro ⟨t, ht, rfl | rfl⟩
      · exact Or.inl ht
      · exact Or.inr (by simpa only [neg_neg] using ht)
    · rintro (hz | hz)
      · exact ⟨z, hz, Or.inl rfl⟩
      · exact ⟨-z, hz, Or.inr (neg_neg z).symm⟩
  have hImage : F '' W = {z | z ∈ [F u,F v,F w,F x,F y]} := by
    ext z
    change (∃ a ∈ L, F a = z) ↔ _
    exact List.mem_map.symm
  have first (a b : Vec (p*r) n) :
      B (F a).1 (F b).1 = (ZMod.chineseRemainder cop (pairing a b)).1 :=
    (congrArg Prod.fst (vectorsCRT_pairing cop a b)).symm
  have second (b : Vec (p*r) n) (hb : b ∈ Q) :
      D (F u).2 (F b).2 = 0 :=
    (congrArg Prod.snd (vectorsCRT_pairing cop u b)).symm.trans (hOrth b hb)
  apply matrix_values_bound_of_crt_image_cover hp hr cop P Q ?_ detect
  change HasCover (directionStep (productPairing B D) (F '' signedDirectionsOfFinset Q))
    (active (productPairing B D) (F '' signedDirectionsOfFinset Q))
  rw [hSigned, image_signed_family_of_neg F W ∅ (fun z _ => map_neg F z), hImage, Set.image_empty]
  apply cover_product_five_two_repeated_neighbor_pairs hp hr cop hpo hro
    (fun a => funext (fun i => ZModModule.char_nsmul_eq_zero p (a i)))
    (fun a => funext (fun i => ZModModule.char_nsmul_eq_zero r (a i)))
    B D matrixPairing_alt matrixPairing_alt (F u) (F v) (F w) (F x) (F y)
    (by rwa [first]) (by rwa [first]) (by simpa only [first] using hWmag)
    (by simpa only [first] using hYmag) (by simpa only [first] using hSep)
  all_goals apply second; rw [hQ]; simp

/-- The original cardinality inequality at modulus five times a distinct odd prime,
for five directions whose center sees two distinct repeated magnitudes modulo five
and is orthogonal to every direction modulo the other prime. -/
theorem mo_482432_two_repeated_neighbor_pairs_at_five {r n : ℕ}
    (hr : r.Prime) (cop : Nat.Coprime 5 r) (hro : r % 2 = 1)
    (P Q : Finset (Vec (5*r) n)) (u v w x y : Vec (5*r) n)
    (hQ : Q = [u,v,w,x,y].toFinset)
    (hA : (ZMod.chineseRemainder cop (pairing u v)).1 ≠ 0)
    (hB : (ZMod.chineseRemainder cop (pairing u x)).1 ≠ 0)
    (hAeq : (ZMod.chineseRemainder cop (pairing u w)).1 = (ZMod.chineseRemainder cop (pairing u v)).1)
    (hBeq : (ZMod.chineseRemainder cop (pairing u y)).1 = (ZMod.chineseRemainder cop (pairing u x)).1)
    (hSep : (ZMod.chineseRemainder cop (pairing u x)).1 ≠ (ZMod.chineseRemainder cop (pairing u v)).1 ∧
      (ZMod.chineseRemainder cop (pairing u x)).1 ≠ -(ZMod.chineseRemainder cop (pairing u v)).1)
    (hOrth : ∀ z ∈ Q, (ZMod.chineseRemainder cop (pairing u z)).2 = 0)
    (detect : ∀ z ∈ P, ∃ t ∈ Q, pairing z t ≠ 0) :
    P.card ≤ (values P Q).ncard :=
  mo_482432_two_prime_five_two_repeated_neighbor_pairs (by decide) hr cop (by decide) hro
    P Q u v w x y hQ hA hB (Or.inl hAeq) (Or.inl hBeq) hSep hOrth detect

#print axioms cover_product_five_two_repeated_neighbor_pairs
#print axioms mo_482432_two_prime_five_two_repeated_neighbor_pairs
#print axioms mo_482432_two_repeated_neighbor_pairs_at_five
#print axioms cover_product_two_repeated_neighbor_pairs_at_five_with_probes
#print axioms cover_product_two_repeated_neighbor_pairs_at_five

end NonorthogonalSums
