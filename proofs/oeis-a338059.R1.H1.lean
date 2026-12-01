import OMAReductions.R_oeis_a338059_R1

-- Step oeis-a338059.R1.H1
-- Credit: @ariseintelligence. The prefix and index argument uses @LudovicTuncay's desk note #894248.
namespace EnotsWolley

theorem freshCandidate (previous : List ℕ) {a b p : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hp : p.Prime) (hpb : p ∣ b) (hpa : ¬ p ∣ a) :
    ∃ m : ℕ, 1 ≤ m ∧ m ∉ previous ∧ 1 < Nat.gcd m b ∧
      Nat.gcd m a = 1 ∧ ¬ m.primeFactors ⊆ b.primeFactors := by
  obtain ⟨q, hqbig, hq⟩ := Nat.exists_infinite_primes (a + b + previous.sum + 1)
  have hqa : ¬ q ∣ a := fun h => by have := Nat.le_of_dvd ha h; omega
  have hqb : ¬ q ∣ b := fun h => by have := Nat.le_of_dvd hb h; omega
  have hpos : 0 < p * q := Nat.mul_pos hp.pos hq.pos
  have hqle : q ≤ p * q := by
    simpa using Nat.mul_le_mul_right q hp.pos
  have hqmul : q ∣ p * q := dvd_mul_left q p
  have hpmul : p ∣ p * q := dvd_mul_right p q
  refine ⟨p * q, hpos, ?_, ?_, ?_, ?_⟩
  · intro hm
    have hsum : p * q ≤ previous.sum := List.le_sum_of_mem hm
    omega
  · exact hp.one_lt.trans_le (Nat.le_of_dvd
      (Nat.gcd_pos_of_pos_left _ hpos) (Nat.dvd_gcd hpmul hpb))
  · exact ((hp.coprime_iff_not_dvd.mpr hpa).mul_left
      (hq.coprime_iff_not_dvd.mpr hqa)).gcd_eq_one
  · intro hs
    have hin : q ∈ (p * q).primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqmul, hpos.ne'⟩
    exact hqb (Nat.mem_primeFactors.mp (hs hin)).2.1

theorem candidate_not_prime_power {m b : ℕ}
    (hg : 1 < Nat.gcd m b) (hnew : ¬ m.primeFactors ⊆ b.primeFactors) (hb : b ≠ 0) :
    ¬ IsPrimePow m := by
  intro h
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd (show Nat.gcd m b ≠ 1 by omega)
  have hpm := dvd_trans hpg (Nat.gcd_dvd_left m b)
  have hpb := dvd_trans hpg (Nat.gcd_dvd_right m b)
  obtain ⟨q, hq, hu⟩ := isPrimePow_iff_unique_prime_dvd.mp h
  apply hnew
  intro r hr
  have hr' := Nat.mem_primeFactors.mp hr
  have er : r = p := (hu r ⟨hr'.1, hr'.2.1⟩).trans (hu p ⟨hp, hpm⟩).symm
  subst r
  exact Nat.mem_primeFactors.mpr ⟨hp, hpb, hb⟩

open OMA.S_oeis_a338059

private theorem table_length : ∀ n, (wtab n).length = n
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | n+3 => by
      rw [wtab, List.length_append, List.length_singleton, table_length (n+2)]

private theorem table_succ (n : ℕ) : wtab (n+1) = wtab n ++ [W (n+1)] := by
  obtain ⟨x, hx⟩ : ∃ x, wtab (n+1) = wtab n ++ [x] := by
    rcases n with _ | _ | n
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨_,rfl⟩
  have hW : W (n+1) = x := by
    rw [W, hx, Nat.add_sub_cancel, List.getD_append_right _ _ _ _ (by rw [table_length]),
      table_length, Nat.sub_self]
    rfl
  rwa [hW]

private theorem W_one : W 1 = 1 := rfl

private theorem W_two : W 2 = 2 := rfl

private def candidates (n : ℕ) : Set ℕ :=
  {m | 1 ≤ m ∧ m ∉ wtab (n+2) ∧
    1 < Nat.gcd m (W (n+2)) ∧ Nat.gcd m (W (n+1)) = 1 ∧
    ¬ m.primeFactors ⊆ (W (n+2)).primeFactors}

private theorem W_is_inf (n : ℕ) : W (n+3) = sInf (candidates n) := by
  have eq₁ : (wtab (n+2)).getD (n+1) 0 = W (n+2) := rfl
  have eq₂ : (wtab (n+2)).getD n 0 = W (n+1) := by
    change (wtab (n+1+1)).getD n 0 = W (n+1)
    rw [table_succ (n+1), List.getD_append _ _ _ _ (by rw [table_length]; omega)]
    rfl
  rw [W, show (n+3)-1 = n+2 by omega, wtab,
    List.getD_append_right _ _ _ _ (by rw [table_length]), table_length, Nat.sub_self]
  simp only [List.getD_cons_zero, eq₁, eq₂, candidates]

private theorem W_properties (n : ℕ) :
    0 < W (n+1) ∧ 0 < W (n+2) ∧ W (n+3) ∈ candidates n := by
  have complete (k a b : ℕ) (ha : 0 < a) (hb : 0 < b)
      (hnew : ∃ p : ℕ, p.Prime ∧ p ∣ b ∧ ¬ p ∣ a) :
      ∃ m : ℕ, 1 ≤ m ∧ m ∉ wtab (k+2) ∧ 1 < Nat.gcd m b ∧ Nat.gcd m a = 1 ∧
        ¬ m.primeFactors ⊆ b.primeFactors := by
    obtain ⟨p, hp, hpb, hpa⟩ := hnew
    exact freshCandidate _ ha hb hp hpb hpa
  induction n with
  | zero =>
    have ha : 0 < W 1 := by simp [W_one]
    have hb : 0 < W 2 := by simp [W_two]
    refine ⟨ha, hb, ?_⟩
    rw [W_is_inf]
    exact Nat.sInf_mem (s := candidates 0)
      (complete 0 (W 1) (W 2) ha hb ⟨2, Nat.prime_two, by simp [W_two], by rw [W_one]; decide⟩)
  | succ n ih =>
    obtain ⟨ha, hb, hg⟩ := ih
    rw [candidates, Set.mem_ofPred_eq] at hg
    have hc : 0 < W (n+3) := hg.1
    refine ⟨hb, hc, ?_⟩
    rw [W_is_inf]
    have hn : ∃ p : ℕ, p.Prime ∧ p ∣ W (n+3) ∧ ¬ p ∣ W (n+2) := by
      obtain ⟨p, hp, hn⟩ := Finset.not_subset.mp hg.2.2.2.2
      have hpm := Nat.mem_primeFactors.mp hp
      exact ⟨p, hpm.1, hpm.2.1,
        fun hd => hn (Nat.mem_primeFactors.mpr ⟨hpm.1,hd,hb.ne'⟩)⟩
    exact Nat.sInf_mem (s := candidates (n+1)) (complete (n+1) (W (n+2)) (W (n+3)) hb hc hn)

private theorem W_not_mem_table (n : ℕ) : W (n+3) ∉ wtab (n+2) :=
  (W_properties n).2.2.2.1

private theorem W_not_prime_power (n : ℕ) : ¬ IsPrimePow (W (n+3)) := by
  have h := W_properties n
  exact candidate_not_prime_power h.2.2.2.2.1 h.2.2.2.2.2.2 h.2.1.ne'

private noncomputable def inserted (i : ℕ) : List ℕ :=
  (List.range (W (i+2))).filter fun q =>
    decide (IsPrimePow q ∧ q ∉ blocks i ∧ q ≠ W (i+1) ∧
      1 < Nat.gcd q (W (i+1)) ∧ Nat.gcd q (W i) = 1)

private theorem blocks_succ' (i : ℕ) :
    blocks (i+1) = (blocks i ++ [W (i+1)]) ++ inserted i := by
  simp only [blocks, inserted]

private theorem blocks_one : blocks 1 = [1] := by
  rw [blocks_succ', W_one, blocks]
  simp [inserted, W_one]

private theorem mem_blocks_table_or_prime_pow {q : ℕ} :
    ∀ {i}, q ∈ blocks i → q ∈ wtab i ∨ IsPrimePow q
  | 0 => by simp [blocks]
  | i+1 => by
    rw [blocks_succ', table_succ i, List.mem_append, List.mem_append]
    rintro (hq | hq)
    · rcases hq with hbefore | hterm
      · rcases mem_blocks_table_or_prime_pow hbefore with ht | ht
        · exact Or.inl (List.mem_append.mpr (Or.inl ht))
        · exact Or.inr ht
      · exact Or.inl (List.mem_append.mpr (Or.inr hterm))
    · exact Or.inr (of_decide_eq_true (List.mem_filter.mp hq).2).1

private theorem W_not_mem_blocks (i : ℕ) : W (i+1) ∉ blocks i := by
  rcases i with _ | _ | i
  · simp [blocks]
  · simp [blocks_one, W_two]
  · intro hm
    rcases mem_blocks_table_or_prime_pow hm with ht | ht
    · exact W_not_mem_table i ht
    · exact W_not_prime_power i ht

private theorem blocks_nodup : ∀ i, (blocks i).Nodup
  | 0 => by simp [blocks]
  | i+1 => by
    rw [blocks_succ', List.nodup_append']
    refine ⟨?_, List.nodup_range.filter _, ?_⟩
    · rw [List.nodup_append']
      refine ⟨blocks_nodup i, by simp, ?_⟩
      intro q h₁ h₂
      have hq : q = W (i+1) := by simpa using h₂
      exact W_not_mem_blocks i (hq ▸ h₁)
    · intro q h₁ h₂
      have hx := of_decide_eq_true (List.mem_filter.mp h₂).2
      rcases List.mem_append.mp h₁ with ht | ht
      · exact hx.2.1 ht
      · exact hx.2.2.1 (by simpa using ht)

-- Prefix and index lemmas from @LudovicTuncay, desk note #894248.
private theorem blocks_prefix_succ (n : ℕ) : List.IsPrefix (blocks n) (blocks (n+1)) := by
  rw [blocks_succ']
  exact List.prefix_append _ _ |>.trans (List.prefix_append _ _)

private theorem blocks_prefix {n m : ℕ} (h : n ≤ m) : List.IsPrefix (blocks n) (blocks m) := by
  induction m, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ m _ ih => exact ih.trans (blocks_prefix_succ m)

private theorem blocks_length (n : ℕ) : n ≤ (blocks n).length := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [blocks_succ']
    simp only [List.length_append, List.length_singleton]
    omega

private theorem a_eq_blocks_getElem {n m : ℕ} (hn : 1 ≤ n) (h : n ≤ m) :
    a n = (blocks m)[n-1]'(by have := blocks_length m; omega) := by
  have hn' : n-1 < (blocks n).length := by have := blocks_length n; omega
  rw [a, List.getD_eq_getElem _ _ hn']
  exact (blocks_prefix h).getElem hn'

private theorem injective_of_blocks_nodup (hd : ∀ n : ℕ, (blocks n).Nodup) :
    ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → a n = a m → n = m := by
  intro n m hn hm heq
  rw [a_eq_blocks_getElem hn (Nat.le_max_left n m), a_eq_blocks_getElem hm (Nat.le_max_right n m)] at heq
  have := (hd (max n m)).getElem_inj_iff.mp heq
  omega

theorem sequence_injective : OMA.R_oeis_a338059_R1.H1 :=
  injective_of_blocks_nodup blocks_nodup

end EnotsWolley

theorem OMA.solution : OMA.R_oeis_a338059_R1.H1 :=
  EnotsWolley.sequence_injective




