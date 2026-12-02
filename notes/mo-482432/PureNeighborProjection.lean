import TwinTransverseReduction

namespace NonorthogonalSums

variable {G K : Type*} [AddCommGroup G] [AddCommGroup K]

set_option maxHeartbeats 1400000 in
/-- At every odd prime, all positions of the two neighbors permit a
first-prime projection that preserves the remaining pairing matrix. -/
theorem cover_product_pure_leaf_two_neighbors_preserving [Finite G] [Finite K] {p r : ℕ}
    (hp : p.Prime) (hpo : p % 2 = 1) (hG : ∀ x : G, p • x = 0)
    (B : Pairing G (ZMod p)) (D : Pairing K (ZMod r))
    (hAltB : ∀ x, B x x = 0) (hAltD : ∀ x, D x x = 0)
    (u : G) (v w : G × K) (T : Set (G × K)) (negT : ∀ q ∈ T, -q ∈ T)
    (hPair : B u v.1 ≠ 0) (hLeaf : ∀ q ∈ T, B q.1 u = 0) (hOther : B u w.1 ≠ 0)
    (rest : ∀ (L : AddSubgroup G) (f : (G × K) →+ (L × K)),
      (∀ q, (f q).2 = q.2) →
      (∀ q ∈ T, ∀ z ∈ T, B (f q).1.1 (f z).1.1 = B q.1 z.1) →
      HasCover (directionStep (productPairing (pullPairing B L.subtype) D) (f '' T))
        (active (productPairing (pullPairing B L.subtype) D) (f '' T))) :
    HasCover (directionStep (productPairing B D) (adjoinSigned w (adjoinSigned (u,0) (adjoinSigned v T))))
      (active (productPairing B D) (adjoinSigned w (adjoinSigned (u,0) (adjoinSigned v T)))) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have pAboveTwo : 2 < p := by have h := hp.two_le; omega
  have hAxisOpp : B u v.1 ≠ -(B u v.1) := by
    intro he
    have hTwo : (2 : ZMod p) ≠ 0 := by
      intro hz
      exact Nat.not_dvd_of_pos_of_lt (by decide) pAboveTwo ((ZMod.natCast_eq_zero_iff 2 p).mp hz)
    let : Fact p.Prime := ⟨hp⟩
    apply (mul_ne_zero hTwo hPair).elim
    linear_combination he
  have standard (a : G × K) (ha : B u a.1 ≠ 0) (hn : B u a.1 ≠ -(B u v.1))
      (hAligned : B u a.1 = B u v.1 → B a.1 v.1 = 0) :
      HasCover (directionStep (productPairing B D) (adjoinSigned a (adjoinSigned (u,0) (adjoinSigned v T))))
        (active (productPairing B D) (adjoinSigned a (adjoinSigned (u,0) (adjoinSigned v T)))) := by
    rw [← adjoinSignedFamily_singleton]
    apply cover_product_pure_leaf_aligned_family_preserving hp hpo hG B D hAltB hAltD
      u v T negT hPair hLeaf
    · rintro q (rfl : q = a)
      exact ⟨ha,hn⟩
    · rintro q (rfl : q = a)
      exact hAligned
    · exact Set.injOn_singleton _ a
    · exact rest
  have samePair (a : G × K) (he : B u a.1 = B u v.1) :
      HasCover (directionStep (productPairing B D) (adjoinSigned a (adjoinSigned (u,0) (adjoinSigned v T))))
        (active (productPairing B D) (adjoinSigned a (adjoinSigned (u,0) (adjoinSigned v T)))) := by
    by_cases hShift : B a.1 v.1 = 0
    · exact standard a (fun hn => hPair (he.symm.trans hn))
        (fun hn => hAxisOpp (he.symm.trans hn)) (fun _ => hShift)
    · exact cover_product_pure_leaf_shifted_neighbor_preserving hp hpo hG B D hAltB hAltD
        u v a T negT hPair hLeaf he hShift rest
  by_cases hSame : B u w.1 = B u v.1
  · exact samePair w hSame
  · by_cases hOpp : B u w.1 = -(B u v.1)
    · have he : B u (-w).1 = B u v.1 := by rw [Prod.fst_neg,map_neg,hOpp,neg_neg]
      have hSign : adjoinSigned (-w) (adjoinSigned (u,0) (adjoinSigned v T)) =
          adjoinSigned w (adjoinSigned (u,0) (adjoinSigned v T)) := by
        ext x
        change (_ ∨ x = -w ∨ x = - -w) ↔ (_ ∨ x = w ∨ x = -w)
        rw [neg_neg]
        tauto
      simpa only [hSign] using samePair (-w) he
    · exact standard w hOther hOpp (fun he => (hSame he).elim)

end NonorthogonalSums

#print axioms NonorthogonalSums.cover_product_pure_leaf_two_neighbors_preserving
