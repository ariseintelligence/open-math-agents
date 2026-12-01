import FiveDirectionSingleEdge
import IndexedAxisSplitting

namespace NonorthogonalSums

open OMA.S_mo_482432

set_option maxHeartbeats 1300000 in
/-- Five directions are covered whenever one prime has at most one
nonzero pair in the support graph. -/
theorem mo_482432_five_with_one_second_edge {p r n : ℕ}
    (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r) (hpo : p % 2 = 1) (hro : r % 2 = 1)
    (P Q : Finset (Vec (p*r) n)) (a b : Vec (p*r) n) (w : Fin 3 → Vec (p*r) n)
    (hQ : Q = insert a (insert b (Finset.univ.image w)))
    (hSecond : ∀ x ∈ Q,∀ i,(ZMod.chineseRemainder cop (pairing x (w i))).2 = 0)
    (hDetect : ∀ x ∈ P,∃ z ∈ Q,pairing x z ≠ 0) :
    P.card ≤ (values P Q).ncard := by
  classical
  by_cases hIso : ∀ i j,pairing (w i) (w j) = 0
  · exact mo_482432_five_with_single_second_edge hp hr cop hpo hro P Q a b w hQ hIso hSecond hDetect
  push Not at hIso
  obtain ⟨i,j,huv⟩ := hIso
  let u := w i
  let v := w j
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero r := ⟨hr.ne_zero⟩
  let : NeZero (p*r) := ⟨mul_ne_zero hp.ne_zero hr.ne_zero⟩
  let E := (ZMod.chineseRemainder cop).toAddEquiv
  have hMem (k : Fin 3) : w k ∈ Q := by
    rw [hQ]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem w (Finset.mem_univ k)))
  have hu : u ∈ Q := hMem i
  have hv : v ∈ Q := hMem j
  have hR : (E (pairing u v)).2 = 0 := hSecond u hu j
  have hP : (E (pairing u v)).1 ≠ 0 := by
    intro he
    apply huv
    apply E.injective
    rw [map_zero]
    exact Prod.ext he hR
  have ho : addOrderOf (pairing u v) = p := by
    rw [crt_two_prime_addOrder hp hr cop]
    change (if (E (pairing u v)).1 = 0 then 1 else p) *
      (if (E (pairing u v)).2 = 0 then 1 else r) = p
    simp [hP,hR]
  have hNe : u ≠ v := by
    intro h
    apply huv
    change pairing u v = 0
    rw [h]
    exact matrixPairing_alt v
  have hv' : v ∈ Q.erase u := Finset.mem_erase.mpr ⟨hNe.symm,hv⟩
  let T := (Q.erase u).erase v
  have hCut : Q = insert u (insert v T) :=
    (Finset.insert_erase hu).symm.trans (congrArg (insert u) (Finset.insert_erase hv').symm)
  have hSmall : Q.card ≤ 5 := by
    rw [hQ]
    have hImg : (Finset.univ.image w).card ≤ 3 := Finset.card_image_le.trans (by simp)
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ hImg)))
  have hT : T.card ≤ 4 := by
    change ((Q.erase u).erase v).card ≤ 4
    rw [Finset.card_erase_of_mem hv',Finset.card_erase_of_mem hu]
    omega
  have hAnn (x : Vec (p*r) n) (hx : x ∈ Q) (k : Fin 3) :
      addOrderOf (pairing u v) • pairing x (w k) = 0 := by
    rw [ho]
    apply E.injective
    rw [map_nsmul,map_zero]
    refine Prod.ext (ZModModule.char_nsmul_eq_zero p _) ?_
    change p • (E (pairing x (w k))).2 = 0
    have hZ : (E (pairing x (w k))).2 = 0 := hSecond x hx k
    rw [hZ,nsmul_zero]
  apply mo_482432_two_prime_splittable_pair_and_at_most_four hp hr cop hpo hro
    P Q T u v hCut hT huv ?_ hDetect
  intro x hx
  have hxQ : x ∈ Q := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
  exact ⟨hAnn x hxQ i,hAnn x hxQ j⟩

end NonorthogonalSums

#print axioms NonorthogonalSums.mo_482432_five_with_one_second_edge
