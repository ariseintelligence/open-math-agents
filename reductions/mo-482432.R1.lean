import OMAStatements.S_mo_482432

/-!
For a symmetric relation, any set violating the neighborhood bound has an
independent subset violating it. In this problem, adding or subtracting q
preserves the pairing with q, so the signed neighbor relation is symmetric.

Pairwise orthogonal directions have a separate direct injection. The two
remaining independent-set bounds separate the case with a unit pairing
(which splits off a symplectic plane) from the composite-modulus case in
which a nonzero pairing need not be a unit.
-/

namespace OMA.R_mo_482432_R1

open OMA.S_mo_482432

private lemma pairing_add {m n : ℕ} (x y q : Vec m n) :
    pairing (x + y) q = pairing x q + pairing y q := by
  unfold pairing
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma pairing_sub {m n : ℕ} (x y q : Vec m n) :
    pairing (x - y) q = pairing x q - pairing y q := by
  apply eq_sub_of_add_eq
  rw [← pairing_add, sub_add_cancel]

private lemma pairing_self {m n : ℕ} (q : Vec m n) : pairing q q = 0 := by
  let upper (i j : Fin n) : ZMod m := if i < j then q i * q j else 0
  have split (i j : Fin n) :
      q i * (if i < j then 1 else if j < i then -1 else 0) * q j =
        upper i j - upper j i := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [upper, h, not_lt_of_ge h.le]
    · simp [upper]
    · simp [upper, h, not_lt_of_ge h.le]; ring
  unfold pairing
  simp_rw [split, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := upper), sub_self]

private lemma reverse_edge {m n : ℕ} {p z q : Vec m n}
    (hp : pairing p q ≠ 0) (h : z = p + q ∨ z = p - q) :
    pairing z q ≠ 0 ∧ (p = z + q ∨ p = z - q) := by
  rcases h with rfl | rfl
  · rw [pairing_add, pairing_self, add_zero]
    exact ⟨hp, Or.inr (by abel)⟩
  · rw [pairing_sub, pairing_self, sub_zero]
    exact ⟨hp, Or.inl (by abel)⟩

/-- Restricting the neighborhood bound to independent sets suffices. -/
private lemma independent_suffices {m n : ℕ} (hm : 2 < m)
    (P Q : Finset (Vec m n)) (detects : ∀ p ∈ P, ∃ q ∈ Q, pairing p q ≠ 0)
    (small : ∀ I ⊆ P, Disjoint (I : Set (Vec m n)) (values I Q) →
      (∀ p ∈ I, ∃ q ∈ Q, pairing p q ≠ 0) → I.card ≤ (values I Q).ncard) :
    P.card ≤ (values P Q).ncard := by
  classical
  let : NeZero m := ⟨by omega⟩
  let N : Finset (Vec m n) := Finset.univ.filter (· ∈ values P Q)
  let I := P \ N
  let K : Finset (Vec m n) := Finset.univ.filter (· ∈ values I Q)
  have hN (z : Vec m n) : z ∈ N ↔ z ∈ values P Q := by simp [N]
  have hK (z : Vec m n) : z ∈ K ↔ z ∈ values I Q := by simp [K]
  have hIP : I ⊆ P := Finset.sdiff_subset
  have hKN : K ⊆ N \ P := by
    intro z hz
    obtain ⟨p, hp, q, hq, hnon, hdir⟩ := (hK z).mp hz
    apply Finset.mem_sdiff.mpr
    refine ⟨(hN z).mpr ⟨p, hIP hp, q, hq, hnon, hdir⟩, ?_⟩
    intro hzP
    obtain ⟨hnon', hdir'⟩ := reverse_edge hnon hdir
    exact (Finset.mem_sdiff.mp hp).2 ((hN p).mpr ⟨z, hzP, q, hq, hnon', hdir'⟩)
  have hDis : Disjoint (I : Set (Vec m n)) (values I Q) := by
    refine Set.disjoint_left.mpr ?_
    intro z hzI hzV
    exact (Finset.mem_sdiff.mp (hKN ((hK z).mpr hzV))).2 (hIP hzI)
  have eN : (N : Set (Vec m n)) = values P Q := Set.ext hN
  have eK : (K : Set (Vec m n)) = values I Q := Set.ext hK
  have hCard : I.card ≤ K.card := by
    rw [← Set.ncard_coe_finset K, eK]
    exact small I hIP hDis (fun p hp => detects p (hIP hp))
  have hDiff : (P \ N).card ≤ (N \ P).card :=
    hCard.trans (Finset.card_le_card hKN)
  rw [← eN, Set.ncard_coe_finset]
  exact Finset.card_sdiff_le_card_sdiff_iff.mp hDiff

private lemma orthogonal_bound {m n : ℕ} (hm : 2 < m)
    (P Q : Finset (Vec m n)) (detects : ∀ p ∈ P, ∃ q ∈ Q, pairing p q ≠ 0)
    (hOrth : ∀ q ∈ Q, ∀ q' ∈ Q, pairing q q' = 0) :
    P.card ≤ (values P Q).ncard := by
  classical
  let : NeZero m := ⟨by omega⟩
  let E (p : Vec m n) := Q.filter (fun q => pairing p q ≠ 0)
  let choose (T : Finset (Vec m n)) : Vec m n :=
    if h : T.Nonempty then Classical.choose h else 0
  let shift (p : Vec m n) := choose (E p)
  have hShift (p) (hp : p ∈ P) : shift p ∈ Q ∧ pairing p (shift p) ≠ 0 := by
    obtain ⟨q, hq, hn⟩ := detects p hp
    have hnE : (E p).Nonempty := ⟨q, Finset.mem_filter.mpr ⟨hq, hn⟩⟩
    have hMem : shift p ∈ E p := by
      dsimp [shift, choose]
      rw [dif_pos hnE]
      exact Classical.choose_spec hnE
    exact Finset.mem_filter.mp hMem
  have hStable (p) (hp : p ∈ P) : E (p + shift p) = E p := by
    ext q
    simp only [E, Finset.mem_filter, pairing_add]
    exact and_congr_right fun hq => by rw [hOrth _ (hShift p hp).1 _ hq, add_zero]
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (fun p => p + shift p) ?_ ?_
  · intro p hp
    exact ⟨p, hp, shift p, (hShift p hp).1, (hShift p hp).2, Or.inl rfl⟩
  · intro p hp r hr he
    have hE : E p = E r := (hStable p hp).symm.trans ((congrArg E he).trans (hStable r hr))
    have hs : shift p = shift r := congrArg choose hE
    change p + shift p = r + shift r at he
    exact add_right_cancel (hs ▸ he)

/-- Independent-set bound when some pair of directions has unit pairing. -/
def H1 : Prop :=
  ∀ (m n : ℕ), 2 < m → Odd m → ∀ P Q : Finset (Vec m n),
    (∃ q ∈ Q, ∃ q' ∈ Q, IsUnit (pairing q q')) →
    Disjoint (P : Set (Vec m n)) (values P Q) →
    (∀ p ∈ P, ∃ q ∈ Q, pairing p q ≠ 0) →
    P.card ≤ (values P Q).ncard

/-- Independent-set bound when some direction pair is nonorthogonal, but
every direction pairing is a nonunit. This case is absent over fields. -/
def H2 : Prop :=
  ∀ (m n : ℕ), 2 < m → Odd m → ∀ P Q : Finset (Vec m n),
    (∀ q ∈ Q, ∀ q' ∈ Q, ¬ IsUnit (pairing q q')) →
    (∃ q ∈ Q, ∃ q' ∈ Q, pairing q q' ≠ 0) →
    Disjoint (P : Set (Vec m n)) (values P Q) →
    (∀ p ∈ P, ∃ q ∈ Q, pairing p q ≠ 0) →
    P.card ≤ (values P Q).ncard

theorem main : H1 → H2 → type_of% @OMA.S_mo_482432.main := by
  classical
  intro hUnit hNonunit m n hm hOdd P Q hDetect
  by_cases hOrth : ∀ q ∈ Q, ∀ q' ∈ Q, pairing q q' = 0
  · exact orthogonal_bound hm P Q hDetect hOrth
  · by_cases hPair : ∃ q ∈ Q, ∃ q' ∈ Q, IsUnit (pairing q q')
    · exact independent_suffices hm P Q hDetect fun I _ hDis hDet =>
        hUnit m n hm hOdd I Q hPair hDis hDet
    · push Not at hOrth hPair
      exact independent_suffices hm P Q hDetect fun I _ hDis hDet =>
        hNonunit m n hm hOdd I Q hPair hOrth hDis hDet

end OMA.R_mo_482432_R1
