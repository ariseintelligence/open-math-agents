import OMAReductions.R_oeis_a338059_R1_H2_R1

-- Step oeis-a338059.R1.H2.R1.H2
-- Prime recurrence follows the argument in Lemma 4.1 of https://arxiv.org/abs/2609.18054v5.
namespace EnotsWolleyPrimeRuns

private theorem freshCandidate (previous : List ℕ) {a b p : ℕ}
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

private theorem candidate_not_prime_power {m b : ℕ}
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

private theorem table_mem_iff {x n : ℕ} :
    x ∈ wtab n ↔ ∃ i : ℕ, 0 < i ∧ i ≤ n ∧ W i = x := by
  induction n with
  | zero => simp [wtab]
  | succ n ih =>
    rw [table_succ, List.mem_append, List.mem_singleton, ih]
    constructor
    · rintro (⟨i, hi, hn, he⟩ | rfl)
      · exact ⟨i, hi, by omega, he⟩
      · exact ⟨n+1, by omega, le_rfl, rfl⟩
    · rintro ⟨i, hi, hin, he⟩
      by_cases en : i = n+1
      · subst i
        exact Or.inr he.symm
      · exact Or.inl ⟨i, hi, by omega, he⟩

private theorem W_fresh (n : ℕ) : W (n+1) ∉ wtab n := by
  rcases n with _ | _ | n
  · simp [wtab]
  · simp [W_two, wtab]
  · exact W_not_mem_table n

private theorem W_injOn : Set.InjOn W {i : ℕ | 0 < i} := by
  have unequal {i j : ℕ} (hi : 0 < i) (hij : i < j) : W i ≠ W j := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    intro he
    exact W_fresh k (table_mem_iff.mpr ⟨i, hi, by omega, he⟩)
  intro i hi j hj eq
  rcases lt_trichotomy i j with h | h | h
  · exact (unequal hi h eq).elim
  · exact h
  · exact (unequal hj h eq.symm).elim

private theorem W_eventually_gt (bound : ℕ) :
    ∃ N : ℕ, ∀ i : ℕ, N < i → bound < W i := by
  let low : Set ℕ := { i | 0 < i ∧ W i ≤ bound }
  have fin : low.Finite := Set.Finite.of_injOn (t := { n | n ≤ bound })
    (fun _ hi => hi.2) (fun _ hi _ hj eq => W_injOn hi.1 hj.1 eq) (Set.finite_le_nat bound)
  obtain ⟨N, hN⟩ := fin.bddAbove
  refine ⟨N, fun i hi => ?_⟩
  by_contra! h
  exact (not_le_of_gt hi) (hN (show i ∈ low from ⟨by omega, h⟩))

private theorem W_overlap (n : ℕ) :
    ∃ b : ℕ, b.Prime ∧ b ∣ W (n+3) ∧ b ∣ W (n+2) := by
  have hg : 1 < Nat.gcd (W (n+3)) (W (n+2)) := (W_properties n).2.2.2.2.1
  have hne : Nat.gcd (W (n+3)) (W (n+2)) ≠ 1 := by omega
  obtain ⟨b, hb, hbd⟩ := Nat.exists_prime_and_dvd hne
  exact ⟨b, hb, dvd_trans hbd (Nat.gcd_dvd_left _ _), dvd_trans hbd (Nat.gcd_dvd_right _ _)⟩

private theorem W_lagTwo (n : ℕ) : Nat.Coprime (W (n+3)) (W (n+1)) :=
  (W_properties n).2.2.2.2.2.1

private theorem W_prime_power_bound (n : ℕ) {b q e : ℕ} (hb : b.Prime) (hq : q.Prime)
    (he : 0 < e) (hprev : b ∣ W (n+2)) (hback : ¬ b ∣ W (n+1))
    (hqprev : ¬ q ∣ W (n+2)) (hqback : ¬ q ∣ W (n+1))
    (fresh : ∀ i : ℕ, 0 < i → i ≤ n+2 → W i ≠ b * q^e) :
    W (n+3) ≤ b * q^e := by
  have pos : 0 < b * q^e := Nat.mul_pos hb.pos (pow_pos hq.pos _)
  have hd : q ∣ b * q^e := dvd_trans (dvd_pow_self q he.ne') (dvd_mul_left _ _)
  have hbp : b ∣ b * q^e := dvd_mul_right _ _
  have hc : (b * q^e) ∈ candidates n := by
    refine ⟨pos, ?_, ?_, ?_, ?_⟩
    · intro hm
      obtain ⟨i, hi, hin, eq⟩ := table_mem_iff.mp hm
      exact fresh i hi hin eq
    · exact hb.one_lt.trans_le (Nat.le_of_dvd
        (Nat.gcd_pos_of_pos_left _ pos) (Nat.dvd_gcd hbp hprev))
    · exact ((hb.coprime_iff_not_dvd.mpr hback).mul_left
        ((hq.coprime_iff_not_dvd.mpr hqback).pow_left e)).gcd_eq_one
    · intro hsub
      have hqf : q ∈ (b * q^e).primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hd, pos.ne'⟩
      exact hqprev (Nat.mem_primeFactors.mp (hsub hqf)).2.1
  rw [W_is_inf]
  exact Nat.sInf_le hc

private theorem W_prime_pair_bound (n : ℕ) {b q : ℕ} (hb : b.Prime) (hq : q.Prime)
    (hprev : b ∣ W (n+2)) (hback : ¬ b ∣ W (n+1))
    (hqprev : ¬ q ∣ W (n+2)) (hqback : ¬ q ∣ W (n+1))
    (fresh : ∀ i : ℕ, 0 < i → i ≤ n+2 → W i ≠ b * q) :
    W (n+3) ≤ b * q := by
  simpa using W_prime_power_bound n hb hq (e := 1) (by decide) hprev hback hqprev hqback
    (fun i hi hin => by simpa using fresh i hi hin)

private theorem large_prime_occurs (bound : ℕ) :
    ∃ q : ℕ, q.Prime ∧ bound < q ∧ ∃ i : ℕ, 0 < i ∧ q ∣ W i := by
  obtain ⟨q, hqge, hq⟩ := Nat.exists_infinite_primes (bound+1)
  by_cases seen : ∃ i : ℕ, 0 < i ∧ q ∣ W i
  · exact ⟨q, hq, by omega, seen⟩
  push Not at seen
  obtain ⟨N, hN⟩ := W_eventually_gt (bound*q)
  obtain ⟨b, hb, hbcur, hbprev⟩ := W_overlap N
  have hnob : ¬ b ∣ W (N+1) := by
    intro h
    exact hb.not_dvd_one ((W_lagTwo N).gcd_eq_one ▸ Nat.dvd_gcd hbcur h)
  have le : W (N+3) ≤ b*q :=
    W_prime_pair_bound N hb hq hbprev hnob (seen _ (by omega)) (seen _ (by omega))
      (fun i hi _ eq => seen i hi (eq ▸ dvd_mul_left q b))
  refine ⟨b, hb, ?_, N+2, by omega, hbprev⟩
  by_contra! h
  exact (not_le_of_gt (hN (N+3) (by omega))) (le.trans (Nat.mul_le_mul_right q h))

private theorem debut_shape (n : ℕ) {q : ℕ} (hq : q.Prime) (hqd : q ∣ W (n+3))
    (unseen : ∀ i : ℕ, 0 < i → i ≤ n+2 → ¬ q ∣ W i) :
    ∃ b : ℕ, b.Prime ∧ b ∣ W (n+2) ∧ W (n+3) = b*q := by
  obtain ⟨b, hb, hbcur, hbprev⟩ := W_overlap n
  have qNoPrev : ¬ q ∣ W (n+2) := unseen _ (by omega) le_rfl
  have hnob : ¬ b ∣ W (n+1) := by
    intro h
    exact hb.not_dvd_one ((W_lagTwo n).gcd_eq_one ▸ Nat.dvd_gcd hbcur h)
  have hbne : b ≠ q := fun eq => qNoPrev (eq ▸ hbprev)
  have co : Nat.Coprime b q := (Nat.coprime_primes hb hq).2 hbne
  have d : b*q ∣ W (n+3) := co.mul_dvd_of_dvd_of_dvd hbcur hqd
  have le : W (n+3) ≤ b*q :=
    W_prime_pair_bound n hb hq hbprev hnob qNoPrev (unseen _ (by omega) (by omega))
      (fun i hi hn eq => unseen i hi hn (eq ▸ dvd_mul_left q b))
  exact ⟨b, hb, hbprev, le_antisymm le (Nat.le_of_dvd (W_properties n).2.2.1 d)⟩


private theorem W_pos {i : ℕ} (hi : 0 < i) : 0 < W i := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  exact (W_properties n).1

private theorem prime_eq_of_dvd {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hd : p ∣ q) :
    p = q :=
  (hq.eq_one_or_self_of_dvd p hd).resolve_left hp.ne_one

private theorem prime_recurs {p : ℕ} (hp : p.Prime) (cutoff : ℕ) :
    ∃ i : ℕ, cutoff ≤ i ∧ p ∣ W i := by
  classical
  by_contra absent
  push Not at absent
  -- Choose a power of p larger than every term in the possibly p-divisible prefix.
  let B := (wtab cutoff).sum
  let e := B+1
  have he : 0 < e := Nat.succ_pos _
  have hpow : B < p^e := (Nat.lt_succ_self B).trans (Nat.lt_pow_self hp.one_lt)
  obtain ⟨N, hN⟩ := W_eventually_gt (p * p^e)
  let K := max cutoff N
  obtain ⟨Q, hQ, hQbig, occurs⟩ := large_prime_occurs ((wtab (K+2)).sum + p)
  let j := Nat.find occurs
  have hj : 0 < j ∧ Q ∣ W j := Nat.find_spec occurs
  have freshQ (i : ℕ) (hi : 0 < i) (hij : i < j) : ¬ Q ∣ W i :=
    fun hd => Nat.find_min occurs hij ⟨hi, hd⟩
  have hjLate : K+2 < j := by
    by_contra! h
    have small : W j ≤ (wtab (K+2)).sum :=
      List.le_sum_of_mem (table_mem_iff.mpr ⟨j, hj.1, h, rfl⟩)
    have large := Nat.le_of_dvd (W_pos hj.1) hj.2
    omega
  let n := j-3
  have hindex : j = n+3 := by dsimp [n]; omega
  have hn : K ≤ n := by omega
  have hcut : cutoff ≤ n := (Nat.le_max_left _ _).trans hn
  have hlate : N ≤ n := (Nat.le_max_right _ _).trans hn
  have noP (i : ℕ) (hi : n ≤ i) : ¬ p ∣ W i := absent i (hcut.trans hi)
  obtain ⟨b, hb, hbprev, debut⟩ := debut_shape n hQ (hindex ▸ hj.2)
    (fun i hi hile => freshQ i hi (by omega))
  -- The fresh candidate Q*p bounds the term after the debut of Q.
  have hpQ : W (n+4) ≤ Q*p := W_prime_pair_bound (n+1) hQ hp
    (hindex ▸ hj.2) (freshQ _ (by omega) (by omega))
    (noP _ (by omega)) (noP _ (by omega)) (by
      intro i hi hin eq
      by_cases h : i < j
      · exact freshQ i hi h (eq ▸ dvd_mul_right Q p)
      · have hi' : i = n+3 := by omega
        subst i
        exact noP _ (by omega) (eq ▸ dvd_mul_left p Q))
  have hpQlt : W (n+4) < Q*p :=
    lt_of_le_of_ne hpQ (fun eq => noP _ (by omega) (eq ▸ dvd_mul_left p Q))
  have nob : ¬ b ∣ W (n+4) := by
    intro h
    exact hb.not_dvd_one ((W_lagTwo (n+1)).gcd_eq_one ▸ Nat.dvd_gcd h hbprev)
  have Qnext : Q ∣ W (n+4) := by
    obtain ⟨r, hr, hrcur, hrprev⟩ := W_overlap (n+1)
    change r ∣ W (n+3) at hrprev
    rw [debut] at hrprev
    rcases hr.dvd_mul.mp hrprev with h | h
    · exact (nob (prime_eq_of_dvd hr hb h ▸ hrcur)).elim
    · exact prime_eq_of_dvd hr hQ h ▸ hrcur
  obtain ⟨v, hv⟩ := Qnext
  have hvl : v < p := Nat.lt_of_mul_lt_mul_left (hv ▸ hpQlt)
  have hvne : v ≠ 1 := by
    intro h
    have Eq : W (n+4) = Q := by simpa [h] using hv
    exact W_not_prime_power (n+1) (Eq.symm ▸ hQ.isPrimePow)
  have hvpos : 0 < v := by
    by_contra! h
    have z : v = 0 := by omega
    exact (W_pos (i := n+4) (by omega)).ne' (by simp [hv, z])
  obtain ⟨u, hu, hud⟩ := Nat.exists_prime_and_dvd hvne
  have huLe := Nat.le_of_dvd hvpos hud
  have huNext : u ∣ W (n+4) := hv.symm ▸ dvd_trans hud (dvd_mul_left v Q)
  have huNoDebut : ¬ u ∣ W (n+3) := by
    intro h
    rw [debut] at h
    rcases hu.dvd_mul.mp h with h | h
    · exact nob (prime_eq_of_dvd hu hb h ▸ huNext)
    · have Eq := prime_eq_of_dvd hu hQ h
      omega
  -- Replacing Q by a fixed power of p makes the following term bounded.
  have candidateFresh (i : ℕ) (hi : 0 < i) (_ : i ≤ n+4) :
      W i ≠ u * p^e := by
    intro eq
    by_cases h : cutoff ≤ i
    · exact absent i h (eq ▸ dvd_trans (dvd_pow_self p he.ne') (dvd_mul_left (p^e) u))
    · have hs : W i ≤ B := List.le_sum_of_mem (table_mem_iff.mpr ⟨i, hi, by omega, rfl⟩)
      have hlarge : p^e ≤ u * p^e := by
        simpa using Nat.mul_le_mul_right (p^e) hu.pos
      omega
  have upper : W (n+5) ≤ u * p^e := W_prime_power_bound (n+2) hu hp he huNext
    huNoDebut (noP _ (by omega)) (noP _ (by omega)) candidateFresh
  exact (not_le_of_gt (hN (n+5) (by omega)))
    (upper.trans (Nat.mul_le_mul_right _ (by omega)))

theorem run_starts : OMA.R_oeis_a338059_R1_H2_R1.H2 := by
  intro p hp bound
  obtain ⟨N, hN⟩ := W_eventually_gt bound
  obtain ⟨j, hj, hpd⟩ := prime_recurs hp (N+3)
  by_cases hprev : p ∣ W (j-1)
  · have lag := W_lagTwo (j-3)
    rw [show j-3+3 = j by omega, show j-3+1 = j-2 by omega] at lag
    have hback : ¬ p ∣ W (j-2) :=
      fun h => hp.not_dvd_one (lag.gcd_eq_one ▸ Nat.dvd_gcd hpd h)
    refine ⟨j-1, by omega, hprev, ?_, ?_⟩
    · rwa [show j-1-1 = j-2 by omega]
    · rw [show j-1+1 = j by omega]
      exact hN _ (by omega)
  · exact ⟨j, by omega, hpd, hprev, hN _ (by omega)⟩


def CoversAt (support : Finset ℕ) (i : ℕ) : Prop :=
  ∃ p ∈ support, p ∣ W i

def CoversEventually (support : Finset ℕ) : Prop :=
  ∃ cutoff : ℕ, ∀ i : ℕ, cutoff < i → CoversAt support i

private theorem cover_of_no_late_entries {support : Finset ℕ} {p : ℕ}
    (hp : p.Prime) (hmem : p ∈ support)
    (entries : ∃ cutoff : ℕ, ∀ i : ℕ, cutoff < i →
      CoversAt support (i+1) → CoversAt support i) :
    CoversEventually support := by
  obtain ⟨cutoff, hcutoff⟩ := entries
  refine ⟨cutoff, fun i hi => ?_⟩
  by_contra hnot
  have hall (j : ℕ) (hij : i ≤ j) : ¬ CoversAt support j := by
    induction j, hij using Nat.le_induction with
    | base => exact hnot
    | succ j hij ih =>
      exact fun hc => ih (hcutoff j (hi.trans_le hij) hc)
  obtain ⟨j, hj, hd⟩ := prime_recurs hp i
  exact hall j hj ⟨p, hmem, hd⟩

private theorem late_debut (cutoff threshold : ℕ) :
    ∃ n q b : ℕ, cutoff ≤ n ∧ threshold < q ∧ q.Prime ∧ b.Prime ∧ W (n+3) = b*q := by
  classical
  obtain ⟨q, hq, hlarge, occurs⟩ := large_prime_occurs ((wtab (cutoff+2)).sum + threshold)
  let j := Nat.find occurs
  have spec : 0 < j ∧ q ∣ W j := Nat.find_spec occurs
  have jlate : cutoff+2 < j := by
    by_contra! h
    have small := List.le_sum_of_mem (table_mem_iff.mpr ⟨j, spec.1, h, rfl⟩)
    have large := Nat.le_of_dvd (W_pos spec.1) spec.2
    omega
  let n := j-3
  have eq : j = n+3 := by dsimp [n]; omega
  obtain ⟨b, hb, _, heq⟩ := debut_shape n hq (eq ▸ spec.2) (by
    intro i hi hile hd
    exact Nat.find_min occurs (show i < j by omega) ⟨hi, hd⟩)
  exact ⟨n, q, b, by omega, by omega, hq, hb, heq⟩

private theorem mem_le_sum {p : ℕ} {support : Finset ℕ} (h : p ∈ support) :
    p ≤ support.sum id :=
  Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) h

private theorem older_prime_in_cover {n q b : ℕ} {support : Finset ℕ}
    (hq : q.Prime) (hb : b.Prime) (eq : W (n+3) = b*q)
    (hbig : support.sum id < q) (hprime : ∀ p ∈ support, Nat.Prime p)
    (hcover : CoversAt support (n+3)) : b ∈ support := by
  obtain ⟨p, hmem, hpd⟩ := hcover
  have hp := hprime p hmem
  rw [eq] at hpd
  rcases hp.dvd_mul.mp hpd with hd | hd
  · exact prime_eq_of_dvd hp hb hd ▸ hmem
  · have he := prime_eq_of_dvd hp hq hd
    have hle := mem_le_sum hmem
    omega

private theorem disjoint_covers_impossible {left right : Finset ℕ}
    (hleft : ∀ p ∈ left, Nat.Prime p) (hright : ∀ p ∈ right, Nat.Prime p)
    (hd : Disjoint left right) (cl : CoversEventually left) (cr : CoversEventually right) :
    False := by
  obtain ⟨L, hL⟩ := cl
  obtain ⟨R, hR⟩ := cr
  obtain ⟨n, q, b, hn, hbig, hq, hb, eq⟩ :=
    late_debut (max L R) (left.sum id + right.sum id)
  have bl := older_prime_in_cover hq hb eq (by omega) hleft
    (hL (n+3) (by have := Nat.le_max_left L R; omega))
  have br := older_prime_in_cover hq hb eq (by omega) hright
    (hR (n+3) (by have := Nat.le_max_right L R; omega))
  exact Finset.disjoint_left.mp hd bl br

private theorem omitted_product_of_cover {support : Finset ℕ}
    (hprime : ∀ p ∈ support, Nat.Prime p) (hcover : CoversEventually support) :
    ∃ m : ℕ, 2 ≤ m.primeFactors.card ∧ Disjoint support m.primeFactors ∧
      ¬ ∃ i : ℕ, 0 < i ∧ W i = m := by
  obtain ⟨N, hN⟩ := hcover
  let B := (wtab N).sum + support.sum id
  obtain ⟨r, hrbig, hr⟩ := Nat.exists_infinite_primes (B+1)
  obtain ⟨s, hsbig, hs⟩ := Nat.exists_infinite_primes (r+1)
  have hrs : r ≠ s := by omega
  have hset : (r*s).primeFactors = {r,s} := by
    rw [Nat.primeFactors_mul hr.ne_zero hs.ne_zero, hr.primeFactors, hs.primeFactors]
    ext p
    simp
  have hrout : r ∉ support := by
    intro h
    have := mem_le_sum h
    dsimp [B] at hrbig
    omega
  have hsout : s ∉ support := by
    intro h
    have := mem_le_sum h
    dsimp [B] at hrbig
    omega
  have disjoint : Disjoint support (r*s).primeFactors := by
    rw [hset]
    apply Finset.disjoint_left.mpr
    intro p hp h
    rcases (show p = r ∨ p = s by simpa using h) with rfl | rfl
    · exact hrout hp
    · exact hsout hp
  refine ⟨r*s, ?_, disjoint, ?_⟩
  · rw [hset]
    simp [hrs]
  · rintro ⟨i, hi, eq⟩
    by_cases h : i ≤ N
    · have small := List.le_sum_of_mem (table_mem_iff.mpr ⟨i, hi, h, rfl⟩)
      have large := Nat.le_of_dvd (Nat.mul_pos hr.pos hs.pos) (dvd_mul_right r s)
      dsimp [B] at hrbig
      omega
    · obtain ⟨p, hp, hpd⟩ := hN i (Nat.lt_of_not_ge h)
      have hd : p ∣ r*s := eq ▸ hpd
      have pp : p ∈ (r*s).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hprime p hp, hd, (Nat.mul_pos hr.pos hs.pos).ne'⟩
      exact Finset.disjoint_left.mp disjoint hp pp

/-- Nichols's final argument. The episode bound of Theorem 8.5 is the sole input. -/
theorem base_coverage_of_finite_entries
    (hentries : ∀ v : ℕ, 2 ≤ v.primeFactors.card →
      (¬ ∃ i : ℕ, 0 < i ∧ W i = v) →
      ∃ cutoff : ℕ, ∀ i : ℕ, cutoff < i →
        CoversAt v.primeFactors (i+1) → CoversAt v.primeFactors i) :
    OMA.R_oeis_a338059_R1_H2_R1.H1 := by
  have cover {v : ℕ} (card : 2 ≤ v.primeFactors.card)
      (missing : ¬ ∃ i : ℕ, 0 < i ∧ W i = v) : CoversEventually v.primeFactors := by
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < v.primeFactors.card)
    exact cover_of_no_late_entries (Nat.prime_of_mem_primeFactors hp) hp
      (hentries v card missing)
  intro v hv hn
  by_cases h1 : v = 1
  · subst v
    exact ⟨1, Nat.one_pos, W_one⟩
  have hc := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega : 1 < v))
  rw [isPrimePow_iff_card_primeFactors_eq_one] at hn
  have card : 2 ≤ v.primeFactors.card := by omega
  by_contra missing
  have cv := cover card missing
  obtain ⟨m, cm, hdis, hm⟩ := omitted_product_of_cover (fun _ => Nat.prime_of_mem_primeFactors) cv
  exact disjoint_covers_impossible (fun _ => Nat.prime_of_mem_primeFactors)
    (fun _ => Nat.prime_of_mem_primeFactors) hdis cv (cover cm hm)


def SupportAllowed (support : Finset ℕ) (i : ℕ) : Prop :=
  ¬ Disjoint support (W (i+2)).primeFactors ∧
    Disjoint support (W (i+1)).primeFactors ∧
    ¬ support ⊆ (W (i+2)).primeFactors

/-- Once a missing value is below all later selections, its support is never admissible. -/
theorem omitted_support_eventually_blocked {v : ℕ} (hv : 0 < v)
    (omitted : ¬ ∃ i : ℕ, 0 < i ∧ W i = v) :
    ∃ cutoff : ℕ, ∀ i : ℕ, cutoff < i → ¬ SupportAllowed v.primeFactors i := by
  obtain ⟨N, hN⟩ := W_eventually_gt v
  refine ⟨N, fun i hi h => ?_⟩
  rcases h with ⟨overlap, avoids, novelty⟩
  rw [Nat.disjoint_primeFactors hv.ne' (W_pos (i := i+2) (by omega)).ne'] at overlap
  rw [Nat.disjoint_primeFactors hv.ne' (W_pos (i := i+1) (by omega)).ne'] at avoids
  rw [Nat.coprime_iff_gcd_eq_one] at overlap
  have gcdPos := Nat.gcd_pos_of_pos_left (W (i+2)) hv
  have new : v ∉ wtab (i+2) := by
    intro hin
    obtain ⟨j, hj, _, eq⟩ := table_mem_iff.mp hin
    exact omitted ⟨j, hj, eq⟩
  have upper : W (i+3) ≤ v := by
    rw [W_is_inf]
    exact Nat.sInf_le (show v ∈ candidates i from ⟨hv, new, by omega, avoids.gcd_eq_one, novelty⟩)
  exact (not_le_of_gt (hN (i+3) (by omega))) upper

/-- A late entry starts with all support primes, and the term two places later has none. -/
theorem episode_start_is_full {support : Finset ℕ} {i : ℕ}
    (hp : ∀ p ∈ support, p.Prime) (blocked : ¬ SupportAllowed support i)
    (hfree : ¬ CoversAt support (i+1)) (hentry : CoversAt support (i+2)) :
    support ⊆ (W (i+2)).primeFactors ∧ ¬ CoversAt support (i+4) := by
  have overlap : ¬ Disjoint support (W (i+2)).primeFactors := by
    rintro hd
    obtain ⟨p, hm, hdiv⟩ := hentry
    have fact : p ∈ (W (i+2)).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp p hm, hdiv, (W_pos (i := i+2) (by omega)).ne'⟩
    exact Finset.disjoint_left.mp hd hm fact
  have avoids : Disjoint support (W (i+1)).primeFactors :=
    Finset.disjoint_left.mpr fun p hm hf => hfree ⟨p, hm, Nat.dvd_of_mem_primeFactors hf⟩
  have full : support ⊆ (W (i+2)).primeFactors := by
    by_contra hn
    exact blocked ⟨overlap, avoids, hn⟩
  refine ⟨full, ?_⟩
  rintro ⟨p, hm, hpdiv⟩
  have hprev := Nat.dvd_of_mem_primeFactors (full hm)
  exact (hp p hm).not_dvd_one ((W_lagTwo (i+1)).gcd_eq_one ▸ Nat.dvd_gcd hpdiv hprev)


private theorem full_excludes_two_later {support : Finset ℕ} {i : ℕ} (hi : 0 < i)
    (hp : ∀ p ∈ support, p.Prime) (full : support ⊆ (W i).primeFactors) :
    ¬ CoversAt support (i+2) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rintro ⟨p, hm, hd⟩
  have hprev := Nat.dvd_of_mem_primeFactors (full hm)
  exact (hp p hm).not_dvd_one ((W_lagTwo n).gcd_eq_one ▸ Nat.dvd_gcd hd hprev)

/-- Each proper term after a late free term has a full predecessor. -/
theorem proper_follows_full {support : Finset ℕ} {cutoff anchor : ℕ}
    (hp : ∀ p ∈ support, p.Prime)
    (blocked : ∀ i : ℕ, cutoff < i → ¬ SupportAllowed support i)
    (hanchor : cutoff+1 < anchor) (free : ¬ CoversAt support anchor)
    (j : ℕ) (hlate : anchor < j) (covered : CoversAt support j)
    (proper : ¬ support ⊆ (W j).primeFactors) : support ⊆ (W (j-1)).primeFactors := by
  induction j using Nat.strong_induction_on with
  | h j earlier =>
    by_cases prev : CoversAt support (j-1)
    · by_contra prevProper
      have prevLate : anchor < j-1 := by
        by_contra! h
        have eq : j-1 = anchor := by omega
        exact free (eq ▸ prev)
      have prevPrev := earlier (j-1) (by omega) prevLate prev prevProper
      have hno := full_excludes_two_later (show 0 < j-1-1 by omega) hp prevPrev
      rw [show j-1-1+2 = j by omega] at hno
      exact hno covered
    · have hcox : CoversAt support (j-2+2) := by rwa [show j-2+2 = j by omega]
      have hf : ¬ CoversAt support (j-2+1) := by rwa [show j-2+1 = j-1 by omega]
      have hfull := (episode_start_is_full hp (blocked (j-2) (by omega)) hf hcox).1
      rw [show j-2+2 = j by omega] at hfull
      exact (proper hfull).elim

open Classical in
theorem count_proper_le_full_after_free {support : Finset ℕ} {cutoff anchor : ℕ}
    (hp : ∀ p ∈ support, p.Prime)
    (blocked : ∀ i : ℕ, cutoff < i → ¬ SupportAllowed support i)
    (hanchor : cutoff+1 < anchor) (free : ¬ CoversAt support anchor) (N : ℕ) :
    ((Finset.Ioc anchor N).filter fun j =>
        CoversAt support j ∧ ¬ support ⊆ (W j).primeFactors).card ≤
      ((Finset.Icc anchor N).filter fun j => support ⊆ (W j).primeFactors).card := by
  apply Finset.card_le_card_of_injOn (fun j : ℕ => j-1)
  · intro j hj
    obtain ⟨hi, cover, proper⟩ := Finset.mem_filter.mp hj
    obtain ⟨hjlow, hjhi⟩ := Finset.mem_Ioc.mp hi
    have inInterval : j-1 ∈ Finset.Icc anchor N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    exact Finset.mem_filter.mpr
      ⟨inInterval, proper_follows_full hp blocked hanchor free j hjlow cover proper⟩
  · intro i hi j hj eq
    have ilow := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hi).1).1
    have jlow := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hj).1).1
    change i-1 = j-1 at eq
    omega

end EnotsWolleyPrimeRuns

#print axioms EnotsWolleyPrimeRuns.base_coverage_of_finite_entries
#print axioms EnotsWolleyPrimeRuns.omitted_support_eventually_blocked
#print axioms EnotsWolleyPrimeRuns.episode_start_is_full
#print axioms EnotsWolleyPrimeRuns.count_proper_le_full_after_free
