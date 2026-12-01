import IsotropicDependency

namespace NonorthogonalSums

theorem redundant_plane_direction {p : ℕ} [Fact p.Prime] (d : Fin 3 → Grid p) :
    ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ (∀ l,l = i ∨ l = j ∨ l = k) ∧
      ∃ c e : ZMod p,d i = planeScale c (d j) + planeScale e (d k) := by
  have h012 : ∀ l : Fin 3,l = 0 ∨ l = 1 ∨ l = 2 := by decide
  have h102 : ∀ l : Fin 3,l = 1 ∨ l = 0 ∨ l = 2 := by decide
  have h201 : ∀ l : Fin 3,l = 2 ∨ l = 0 ∨ l = 1 := by decide
  by_cases h0 : d 0 = 0
  · exact ⟨0,1,2,by decide,by decide,h012,0,0,by rw [h0]; ext <;> simp [planeScale]⟩
  by_cases h01 : detPairing p (d 0) (d 1) = 0
  · obtain ⟨c,hc⟩ := det_orthogonal_line h0 h01
    exact ⟨1,0,2,by decide,by decide,h102,c,0,by simp [hc,planeScale]⟩
  · obtain ⟨z,hz⟩ := (detBasis (d 0) (d 1) h01).surjective (d 2)
    exact ⟨2,0,1,by decide,by decide,h201,z.1,z.2,hz.symm⟩

open OMA.S_mo_482432

set_option maxHeartbeats 1600000 in
/-- If all second-factor pairings are confined to one pair and the
other three directions are mutually orthogonal, two coordinates suffice
for the first-factor tests on those three directions. -/
theorem mo_482432_five_with_single_second_edge {p r n : ℕ}
    (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r) (hpo : p % 2 = 1) (hro : r % 2 = 1)
    (P Q : Finset (Vec (p*r) n)) (a b : Vec (p*r) n) (w : Fin 3 → Vec (p*r) n)
    (hQ : Q = insert a (insert b (Finset.univ.image w)))
    (hIso : ∀ i j,pairing (w i) (w j) = 0)
    (hSecond : ∀ x ∈ Q,∀ i,(ZMod.chineseRemainder cop (pairing x (w i))).2 = 0)
    (hDetect : ∀ x ∈ P,∃ z ∈ Q,pairing x z ≠ 0) :
    P.card ≤ (values P Q).ncard := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero r := ⟨hr.ne_zero⟩
  let : NeZero (p*r) := ⟨mul_ne_zero hp.ne_zero hr.ne_zero⟩
  let E := (ZMod.chineseRemainder cop).toAddEquiv
  let d (l : Fin 3) : Grid p := ((E (pairing a (w l))).1,(E (pairing b (w l))).1)
  obtain ⟨i,j,k,_,_,hIndices,c,e,hRel⟩ := redundant_plane_direction d
  let T : Finset (Vec (p*r) n) := {a,b,w j,w k}
  have hv : w j ∈ T := by simp [T]
  have hw : w k ∈ T := by simp [T]
  have hSize : T.card ≤ 4 := by
    change ({a,b,w j,w k} : Finset (Vec (p*r) n)).card ≤ 4
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (by simp)))))
  have hMem (l : Fin 3) : w l ∈ Q := by
    rw [hQ]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem w (Finset.mem_univ l)))
  have hReplace : Q = insert (w i) T := by
    ext x
    constructor
    · intro hx
      rw [hQ] at hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · simp [T]
      rcases Finset.mem_insert.mp hx with rfl | hx
      · simp [T]
      obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hx
      rcases hIndices l with rfl | rfl | rfl <;> simp [T]
    · intro hx
      simp only [T,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact hMem i
      · rw [hQ]; exact Finset.mem_insert_self _ _
      · rw [hQ]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact hMem j
      · exact hMem k
  let a₁ : ℤ := c.val
  let a₂ : ℤ := e.val
  have hC : (a₁ : ZMod p) = c := by rw [show a₁ = (c.val : ℤ) from rfl,Int.cast_natCast,ZMod.natCast_zmod_val]
  have hE : (a₂ : ZMod p) = e := by rw [show a₂ = (e.val : ℤ) from rfl,Int.cast_natCast,ZMod.natCast_zmod_val]
  apply mo_482432_five_with_isotropic_dependency hp hr cop hpo hro P Q T
    (w i) (w j) (w k) hReplace hSize hv hw (hIso i j) (hIso i k) (hIso j k) a₁ a₂ ?_ hDetect
  intro x hx
  apply E.injective
  rw [map_add,map_zsmul,map_zsmul]
  apply Prod.ext
  · change (E (pairing x (w i))).1 = a₁ • (E (pairing x (w j))).1 + a₂ • (E (pairing x (w k))).1
    simp only [zsmul_eq_mul,hC,hE]
    rw [hQ] at hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact congrArg Prod.fst hRel
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact congrArg Prod.snd hRel
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hx
    simp only [hIso,map_zero,Prod.fst_zero,mul_zero,add_zero]
  · change (E (pairing x (w i))).2 = a₁ • (E (pairing x (w j))).2 + a₂ • (E (pairing x (w k))).2
    have hY (l : Fin 3) : (E (pairing x (w l))).2 = 0 := hSecond x hx l
    simp only [hY,zsmul_zero,add_zero]

end NonorthogonalSums

#print axioms NonorthogonalSums.mo_482432_five_with_single_second_edge
