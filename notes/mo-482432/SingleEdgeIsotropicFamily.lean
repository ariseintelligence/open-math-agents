import FiveDirectionSingleEdge

namespace NonorthogonalSums

variable {G C : Type*} [AddCommGroup G] [AddCommGroup C]

def signedDirectionsOfFinset (T : Finset G) : Set G :=
  {x | ∃ y ∈ T,x = y ∨ x = -y}

theorem signedDirectionsOfFinset_insert [DecidableEq G] (u : G) (T : Finset G) :
    signedDirectionsOfFinset (insert u T) = adjoinSigned u (signedDirectionsOfFinset T) := by
  ext x
  constructor
  · rintro ⟨q,hq,h⟩
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact Or.inr h
    · exact Or.inl ⟨q,hq,h⟩
  · rintro (⟨q,hq,h⟩ | h | h)
    · exact ⟨q,Finset.mem_insert_of_mem hq,h⟩
    · exact ⟨u,Finset.mem_insert_self _ _,Or.inl h⟩
    · exact ⟨u,Finset.mem_insert_self _ _,Or.inr h⟩

private theorem cover_insert_pairing_row_dependency [DecidableEq G]
    (B : Pairing G C) (alt : ∀ x,B x x = 0) (T : Finset G) (u v w : G)
    (hv : v ∈ T) (hw : w ∈ T) (huv : B u v = 0) (huw : B u w = 0) (hvw : B v w = 0)
    (a b : ℤ) (hRows : ∀ x ∈ insert u T,B x u = a • B x v + b • B x w)
    (hCover : HasCover (directionStep B (signedDirectionsOfFinset T)) (active B (signedDirectionsOfFinset T))) :
    HasCover (directionStep B (signedDirectionsOfFinset (insert u T)))
      (active B (signedDirectionsOfFinset (insert u T))) := by
  rw [signedDirectionsOfFinset_insert]
  let d := u - (a • v + b • w)
  have hZ (x : G) (hx : x ∈ insert u T) : B x d = 0 := by
    simp only [d,map_sub,map_add,map_zsmul,hRows x hx,sub_self]
  have hST : ({v,w} : Set G) ⊆ signedDirectionsOfFinset T := by
    rintro x (rfl | rfl)
    · exact ⟨_,hv,Or.inl rfl⟩
    · exact ⟨_,hw,Or.inl rfl⟩
  apply cover_adjoin_of_isotropic_dependency B alt _ _ hST u d
  · rintro x (rfl | rfl) y (rfl | rfl)
    · exact alt _
    · exact hvw
    · exact (pairing_skew B alt _ _).trans (neg_eq_zero.mpr hvw)
    · exact alt _
  · rintro x (rfl | rfl)
    · exact huv
    · exact huw
  · rw [← signedDirectionsOfFinset_insert]
    rintro x ⟨y,hy,h | h⟩
    · rw [h]
      exact hZ y hy
    · rw [h,map_neg,AddMonoidHom.neg_apply,hZ y hy,neg_zero]
  · intro x hx
    simp only [d,map_sub,map_add,map_zsmul,hx v (Or.inl rfl),hx w (Or.inr rfl),
      zsmul_zero,add_zero,sub_zero]
  · exact hCover

set_option maxHeartbeats 1600000 in
/-- When the other directions form an isotropic family and all their
mutual and axial pairings vanish in the second prime, arbitrarily many
of them can be reduced to two. -/
theorem cover_single_second_pair_with_isotropic_family
    {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (cop : p.Coprime r) (hpo : p % 2 = 1) (hro : r % 2 = 1)
    (B : Pairing G (ZMod (p*r))) (alt : ∀ x,B x x = 0) (a b : G) (Q : Finset G)
    [DecidableEq G]
    (hIso : ∀ x ∈ Q,∀ y ∈ Q,B x y = 0)
    (hSecond : ∀ x ∈ insert a (insert b Q),∀ y ∈ Q,(ZMod.chineseRemainder cop (B x y)).2 = 0) :
    HasCover (directionStep B (signedDirectionsOfFinset (insert a (insert b Q))))
      (active B (signedDirectionsOfFinset (insert a (insert b Q)))) := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero r := ⟨hr.ne_zero⟩
  let : NeZero (p*r) := ⟨mul_ne_zero hp.ne_zero hr.ne_zero⟩
  let E := (ZMod.chineseRemainder cop).toAddEquiv
  have prove : ∀ n : ℕ,∀ T : Finset G,T.card = n →
      (∀ x ∈ T,∀ y ∈ T,B x y = 0) →
      (∀ x ∈ insert a (insert b T),∀ y ∈ T,(E (B x y)).2 = 0) →
      HasCover (directionStep B (signedDirectionsOfFinset (insert a (insert b T))))
        (active B (signedDirectionsOfFinset (insert a (insert b T)))) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro T hCard iso second
      by_cases h2 : T.card ≤ 2
      · have h4 : (insert a (insert b T)).card ≤ 4 :=
          (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
            ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ h2)))
        exact cover_zmod_small_signed_family hp hr cop hpo hro B alt _ h4
      obtain ⟨g₀,g₁,h₀,h₁,hn⟩ := Finset.one_lt_card_iff.mp (show 1 < T.card by omega)
      have h₁' : g₁ ∈ T.erase g₀ := Finset.mem_erase.mpr ⟨hn.symm,h₁⟩
      have hpos : 0 < ((T.erase g₀).erase g₁).card := by
        rw [Finset.card_erase_of_mem h₁',Finset.card_erase_of_mem h₀]
        omega
      obtain ⟨g₂,h₂⟩ := Finset.card_pos.mp hpos
      have h₂₁ : g₂ ≠ g₁ := (Finset.mem_erase.mp h₂).1
      have h₂₀ : g₂ ≠ g₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp h₂).2).1
      have h₂T : g₂ ∈ T := (Finset.mem_erase.mp (Finset.mem_erase.mp h₂).2).2
      let g : Fin 3 → G := ![g₀,g₁,g₂]
      have hg (i : Fin 3) : g i ∈ T := by
        fin_cases i
        · exact h₀
        · exact h₁
        · exact h₂T
      have hInj : Function.Injective g := by
        intro i j h
        fin_cases i <;> fin_cases j <;> simp [g,hn,hn.symm,h₂₁,h₂₁.symm,h₂₀,h₂₀.symm] at h ⊢
      let d (i : Fin 3) : Grid p := ((E (B a (g i))).1,(E (B b (g i))).1)
      obtain ⟨i,j,k,hij,hik,_,c,e,hRel⟩ := redundant_plane_direction d
      let T' := T.erase (g i)
      let R := insert a (insert b T')
      have hJ : g j ∈ T' := Finset.mem_erase.mpr ⟨fun h => hij (hInj h).symm,hg j⟩
      have hK : g k ∈ T' := Finset.mem_erase.mpr ⟨fun h => hik (hInj h).symm,hg k⟩
      have hLT : T'.card < n := hCard ▸ Finset.card_erase_lt_of_mem (hg i)
      have hSub : T' ⊆ T := Finset.erase_subset _ _
      have hRSub : R ⊆ insert a (insert b T) :=
        Finset.insert_subset_insert a (Finset.insert_subset_insert b hSub)
      have hCover := ih T'.card hLT T' rfl
        (fun x hx y hy => iso x (hSub hx) y (hSub hy))
        (fun x hx y hy => second x (hRSub hx) y (hSub hy))
      have hInsert : insert (g i) R = insert a (insert b T) := by
        change insert (g i) (insert a (insert b (T.erase (g i)))) = _
        rw [Finset.insert_comm (g i) a,Finset.insert_comm (g i) b,Finset.insert_erase (hg i)]
      let a₁ : ℤ := c.val
      let a₂ : ℤ := e.val
      have hC : (a₁ : ZMod p) = c := by
        rw [show a₁ = (c.val : ℤ) from rfl,Int.cast_natCast,ZMod.natCast_zmod_val]
      have hE : (a₂ : ZMod p) = e := by
        rw [show a₂ = (e.val : ℤ) from rfl,Int.cast_natCast,ZMod.natCast_zmod_val]
      rw [← hInsert]
      apply cover_insert_pairing_row_dependency B alt R (g i) (g j) (g k)
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hJ))
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hK))
        (iso _ (hg i) _ (hg j)) (iso _ (hg i) _ (hg k)) (iso _ (hg j) _ (hg k))
        a₁ a₂ ?_ hCover
      intro x hx
      rw [hInsert] at hx
      apply E.injective
      rw [map_add,map_zsmul,map_zsmul]
      apply Prod.ext
      · change (E (B x (g i))).1 = a₁ • (E (B x (g j))).1 + a₂ • (E (B x (g k))).1
        simp only [zsmul_eq_mul,hC,hE]
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact congrArg Prod.fst hRel
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact congrArg Prod.snd hRel
        simp only [iso x hx _ (hg i),iso x hx _ (hg j),iso x hx _ (hg k),map_zero,
          Prod.fst_zero,mul_zero,add_zero]
      · change (E (B x (g i))).2 = a₁ • (E (B x (g j))).2 + a₂ • (E (B x (g k))).2
        have hY (l : Fin 3) : (E (B x (g l))).2 = 0 := second x hx _ (hg l)
        simp only [hY,zsmul_zero,add_zero]
  exact prove Q.card Q rfl hIso hSecond

end NonorthogonalSums

#print axioms NonorthogonalSums.cover_single_second_pair_with_isotropic_family
