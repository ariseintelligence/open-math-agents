import OMAReductions.R_oeis_a338059_R1_H2_R1
import ExchangeBounds
import CofactorCount
import PrimeExchange
import ModulusDensity
import ExceptionAsymptotics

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

theorem W_injOn : Set.InjOn W {i : ℕ | 0 < i} := by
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


theorem W_pos {i : ℕ} (hi : 0 < i) : 0 < W i := by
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

/-- An admissible positive value below the chosen value has already been used. -/
theorem smaller_admissible_is_historical {v i : ℕ} (hv : 0 < v)
    (smaller : v < W (i+3)) (h : SupportAllowed v.primeFactors i) :
    v ∈ wtab (i+2) := by
  by_contra unused
  rcases h with ⟨overlap, avoids, novelty⟩
  rw [Nat.disjoint_primeFactors hv.ne' (W_pos (i := i+2) (by omega)).ne'] at overlap
  rw [Nat.disjoint_primeFactors hv.ne' (W_pos (i := i+1) (by omega)).ne'] at avoids
  rw [Nat.coprime_iff_gcd_eq_one] at overlap
  have gcdPos := Nat.gcd_pos_of_pos_left (W (i+2)) hv
  have chosen : W (i+3) ≤ v := by
    rw [W_is_inf]
    exact Nat.sInf_le (show v ∈ candidates i from
      ⟨hv, unused, by omega, avoids.gcd_eq_one, novelty⟩)
  exact (not_le_of_gt smaller) chosen

/-- Once a missing value is below all later selections, its support is never admissible. -/
theorem omitted_support_eventually_blocked {v : ℕ} (hv : 0 < v)
    (omitted : ¬ ∃ i : ℕ, 0 < i ∧ W i = v) :
    ∃ cutoff : ℕ, ∀ i : ℕ, cutoff < i → ¬ SupportAllowed v.primeFactors i := by
  obtain ⟨N, hN⟩ := W_eventually_gt v
  refine ⟨N, fun i hi h => ?_⟩
  have previous := smaller_admissible_is_historical hv (hN (i+3) (by omega)) h
  obtain ⟨j, hj, _, eq⟩ := table_mem_iff.mp previous
  exact omitted ⟨j, hj, eq⟩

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

def ProperAt (support : Finset ℕ) (i : ℕ) : Prop :=
  CoversAt support i ∧ ¬ support ⊆ (W i).primeFactors

/-- The outside prime whose incidence preserves overlap or novelty at a source selection. -/
def ProtectedAt (support : Finset ℕ) (i h : ℕ) : Prop :=
  h.Prime ∧ h ∉ support ∧ h ∣ W (i+3) ∧
    ((¬ CoversAt support (i+2)) ∧ h ∣ W (i+2) ∨
      support ⊆ (W (i+2)).primeFactors ∧ ¬ h ∣ W (i+2))

theorem protected_prime_exists {support : Finset ℕ} {i : ℕ}
    (prev : (¬ CoversAt support (i+2)) ∨ support ⊆ (W (i+2)).primeFactors) :
    ∃ h : ℕ, ProtectedAt support i h := by
  rcases prev with free | fullPrev
  · obtain ⟨h, hh, hnext, hprev⟩ := W_overlap i
    exact ⟨h, hh, fun hmem => free ⟨h, hmem, hprev⟩, hnext, Or.inl ⟨free, hprev⟩⟩
  · have novelty : ¬ (W (i+3)).primeFactors ⊆ (W (i+2)).primeFactors :=
      (W_properties i).2.2.2.2.2.2
    obtain ⟨h, hin, hout⟩ := Finset.not_subset.mp novelty
    have data := Nat.mem_primeFactors.mp hin
    have hPrevPos := W_pos (i := i+2) (by omega)
    exact ⟨h, data.1, fun hmem => hout (fullPrev hmem), data.2.1, Or.inr ⟨fullPrev,
      fun hd => hout (Nat.mem_primeFactors.mpr ⟨data.1, hd, hPrevPos.ne'⟩)⟩⟩


/-- A full term after a free or full term has an earlier proper value within a factor of p. -/
theorem near_height_proper_replacement {support : Finset ℕ} {p q i : ℕ}
    (hp : p.Prime) (hq : q.Prime) (pMem : p ∈ support) (qMem : q ∈ support) (hqne : q ≠ p)
    (full : support ⊆ (W (i+3)).primeFactors)
    (prev : (¬ CoversAt support (i+2)) ∨ support ⊆ (W (i+2)).primeFactors) :
    ∃ j : ℕ, 0 < j ∧ j ≤ i+2 ∧ ProperAt support j ∧
      W (i+3) < p*W j ∧ W j < W (i+3) := by
  have pNext := Nat.dvd_of_mem_primeFactors (full pMem)
  have qNext := Nat.dvd_of_mem_primeFactors (full qMem)
  obtain ⟨h, hh, hOutside, hNext, choice⟩ := protected_prime_exists prev
  have aligned : (p ∣ W (i+2) ∧ ¬ h ∣ W (i+2)) ∨ (h ∣ W (i+2) ∧ ¬ p ∣ W (i+2)) := by
    rcases choice with ⟨free, hdiv⟩ | ⟨fullPrev, hAbsent⟩
    · exact Or.inr ⟨hdiv, fun hd => free ⟨p, pMem, hd⟩⟩
    · exact Or.inl ⟨Nat.dvd_of_mem_primeFactors (fullPrev pMem), hAbsent⟩

  have hneP : h ≠ p := fun he => hOutside (he.symm ▸ pMem)
  have qneH : q ≠ h := fun he => hOutside (he ▸ qMem)
  have noQuotient (e : ℕ) : ¬ q ∣ h*p^e := by
    intro hd
    rcases hq.dvd_mul.mp hd with hhdiv | hpdiv
    · exact qneH (prime_eq_of_dvd hq hh hhdiv)
    · exact hqne (prime_eq_of_dvd hq hp (hq.dvd_of_dvd_pow hpdiv))
  have havePair : h*p ∣ W (i+3) :=
    ((Nat.coprime_primes hh hp).mpr hneP).mul_dvd_of_dvd_of_dvd hNext pNext
  have below : h*p < W (i+3) := by
    refine lt_of_le_of_ne (Nat.le_of_dvd (W_pos (i := i+3) (by omega)) havePair) ?_
    intro eq
    exact noQuotient 1 (by simpa only [pow_one, eq] using qNext)
  obtain ⟨e, _, belowNext, near, _, factors⟩ :=
    EnotsWolleyExchange.rescale_below hp hh.pos below
  have shape : (h*p^e).primeFactors = {p,h} := by
    rw [factors, hh.primeFactors]
    ext r
    simp [or_comm]
  have above : W (i+3) < p*(h*p^e) := by
    refine lt_of_le_of_ne near ?_
    intro eq
    have prod : p*(h*p^e) = h*p^(e+1) := by rw [pow_succ]; ac_rfl
    exact noQuotient (e+1) (by rwa [← prod, ← eq])
  have noBack {r : ℕ} (hr : r.Prime) (hnext : r ∣ W (i+3)) : ¬ r ∣ W (i+1) :=
    fun hdiv => hr.not_dvd_one ((W_lagTwo i).gcd_eq_one ▸ Nat.dvd_gcd hnext hdiv)
  have pAvoid := noBack hp pNext
  have hAvoid := noBack hh hNext
  have avoid : Disjoint ({p,h} : Finset ℕ) (W (i+1)).primeFactors := by
    refine Finset.disjoint_left.mpr ?_
    intro r hr hb
    rcases (show r = p ∨ r = h by simpa using hr) with rfl | rfl
    · exact pAvoid (Nat.dvd_of_mem_primeFactors hb)
    · exact hAvoid (Nat.dvd_of_mem_primeFactors hb)
  have allowed : SupportAllowed (h*p^e).primeFactors i := by
    rw [shape]
    have hpos := W_pos (i := i+2) (by omega)
    constructor
    · intro hd
      rcases aligned with ⟨pa, _⟩ | ⟨ha, _⟩
      · exact Finset.disjoint_left.mp hd (by simp : p ∈ ({p,h} : Finset ℕ))
          (Nat.mem_primeFactors.mpr ⟨hp, pa, hpos.ne'⟩)
      · exact Finset.disjoint_left.mp hd (by simp : h ∈ ({p,h} : Finset ℕ))
          (Nat.mem_primeFactors.mpr ⟨hh, ha, hpos.ne'⟩)
    · refine ⟨avoid, fun hs => ?_⟩
      rcases aligned with ⟨_, hn⟩ | ⟨_, pn⟩
      · exact hn (Nat.dvd_of_mem_primeFactors (hs (by simp : h ∈ ({p,h} : Finset ℕ))))
      · exact pn (Nat.dvd_of_mem_primeFactors (hs (by simp : p ∈ ({p,h} : Finset ℕ))))
  have vol : 0 < h*p^e := Nat.mul_pos hh.pos (pow_pos hp.pos _)
  obtain ⟨j, jpos, jle, eq⟩ :=
    table_mem_iff.mp (smaller_admissible_is_historical vol belowNext allowed)
  refine ⟨j, jpos, jle, ?_, ?_, ?_⟩
  · constructor
    · have mem : p ∈ (h*p^e).primeFactors := by rw [shape]; simp
      exact ⟨p, pMem, eq.symm ▸ Nat.dvd_of_mem_primeFactors mem⟩
    · intro contained
      exact noQuotient e (eq ▸ Nat.dvd_of_mem_primeFactors (contained qMem))
  · simpa only [eq] using above
  · simpa only [eq] using belowNext

/-- A late full term has either a free predecessor or a full predecessor. -/
theorem full_predecessor_free_or_full {support : Finset ℕ} {p cutoff anchor i : ℕ}
    (primes : ∀ r ∈ support, r.Prime) (pMem : p ∈ support)
    (blocked : ∀ n, cutoff < n → ¬ SupportAllowed support n)
    (anchorLate : cutoff+1 < anchor) (free : ¬ CoversAt support anchor)
    (prevLate : anchor ≤ i+2) (full : support ⊆ (W (i+3)).primeFactors) :
    (¬ CoversAt support (i+2)) ∨ support ⊆ (W (i+2)).primeFactors := by
  by_cases hc : CoversAt support (i+2)
  · right
    by_contra notFull
    have later : anchor < i+2 := by
      by_contra! h
      have eq : i+2 = anchor := by omega
      exact free (eq ▸ hc)
    have earlier := proper_follows_full primes blocked anchorLate free (i+2) later hc notFull
    rw [show i+2-1 = i+1 by omega] at earlier
    have notCovered := full_excludes_two_later (show 0 < i+1 by omega) primes earlier
    exact notCovered ⟨p, pMem, Nat.dvd_of_mem_primeFactors (full pMem)⟩
  · exact Or.inl hc

/-- Every late full term has a prior proper term within the same multiplicative bound. -/
theorem full_value_bound_after_free {support : Finset ℕ} {p q cutoff anchor i : ℕ}
    (primes : ∀ r ∈ support, r.Prime)
    (pMem : p ∈ support) (qMem : q ∈ support) (hne : q ≠ p)
    (blocked : ∀ n, cutoff < n → ¬ SupportAllowed support n)
    (anchorLate : cutoff+1 < anchor) (free : ¬ CoversAt support anchor)
    (prevLate : anchor ≤ i+2) (full : support ⊆ (W (i+3)).primeFactors) :
    ∃ j : ℕ, 0 < j ∧ j ≤ i+2 ∧ ProperAt support j ∧ W (i+3) < p*W j := by
  have prev := full_predecessor_free_or_full primes pMem blocked anchorLate free prevLate full
  obtain ⟨j, jpos, jle, proper, bound, _⟩ :=
    near_height_proper_replacement (primes p pMem) (primes q qMem) pMem qMem hne full prev
  exact ⟨j, jpos, jle, proper, bound⟩

/-- Arbitrarily late entries yield arbitrarily large proper values. -/
theorem proper_values_unbounded_of_late_entries {support : Finset ℕ} {p q cutoff : ℕ}
    (primes : ∀ r ∈ support, r.Prime)
    (pMem : p ∈ support) (qMem : q ∈ support) (hne : q ≠ p)
    (blocked : ∀ n, cutoff < n → ¬ SupportAllowed support n)
    (starts : ∀ n : ℕ, ∃ i : ℕ, n < i ∧ ¬ CoversAt support (i+1) ∧ CoversAt support (i+2))
    (bound : ℕ) : ∃ j : ℕ, 0 < j ∧ ProperAt support j ∧ bound < W j := by
  obtain ⟨threshold, big⟩ := W_eventually_gt (p*bound)
  obtain ⟨i, hi, free, covered⟩ := starts (max threshold (cutoff+1))
  have iLate : cutoff < i := by have := Nat.le_max_right threshold (cutoff+1); omega
  have iPast : threshold < i := (Nat.le_max_left threshold (cutoff+1)).trans_lt hi
  have full := (episode_start_is_full primes (blocked i iLate) free covered).1
  have e1 : i-1+2 = i+1 := by omega
  have e2 : i-1+3 = i+2 := by omega
  obtain ⟨j, jpos, _, proper, larger, _⟩ :=
    near_height_proper_replacement (i := i-1) (primes p pMem) (primes q qMem) pMem qMem hne
      (by rwa [e2]) (Or.inl (by rwa [e1]))
  rw [e2] at larger
  exact ⟨j, jpos, proper, Nat.lt_of_mul_lt_mul_left ((big (i+2) (by omega)).trans larger)⟩

/-- Unbounded proper values produce proper records above any index and any height. -/
theorem proper_records_arbitrarily_late {support : Finset ℕ}
    (unbounded : ∀ bound : ℕ, ∃ j : ℕ, 0 < j ∧ ProperAt support j ∧ bound < W j)
    (N height : ℕ) :
    ∃ j : ℕ, N < j ∧ height < W j ∧ ProperAt support j ∧
      ∀ i : ℕ, 0 < i → i < j → ProperAt support i → W i < W j := by
  classical
  let bound := (wtab N).sum + height
  have ex := unbounded bound
  let j := Nat.find ex
  have spec : 0 < j ∧ ProperAt support j ∧ bound < W j := Nat.find_spec ex
  refine ⟨j, ?_, ?_, spec.2.1, ?_⟩
  · by_contra! h
    have hmem : W j ∈ wtab N := table_mem_iff.mpr ⟨j, spec.1, h, rfl⟩
    have small := List.le_sum_of_mem hmem
    have b := spec.2.2
    dsimp [bound] at b
    omega
  · have b := spec.2.2
    dsimp [bound] at b
    omega
  · intro i hi hij proper
    have limit : W i ≤ bound := by
      by_contra! h
      exact Nat.find_min ex hij ⟨hi, proper, h⟩
    exact limit.trans_lt spec.2.2

/-- For a proper term after the cutoff, its full predecessor was preceded by a free term. -/
theorem proper_neighborhood {support : Finset ℕ} {cutoff anchor i p : ℕ}
    (primes : ∀ r ∈ support, r.Prime) (pMem : p ∈ support)
    (blocked : ∀ n, cutoff < n → ¬ SupportAllowed support n)
    (anchorLate : cutoff+1 < anchor) (free : ¬ CoversAt support anchor)
    (late : anchor < i+3) (proper : ProperAt support (i+3)) :
    (¬ CoversAt support (i+1)) ∧ support ⊆ (W (i+2)).primeFactors := by
  have prev := proper_follows_full primes blocked anchorLate free (i+3) late proper.1 proper.2
  rw [show i+3-1 = i+2 by omega] at prev
  have prevCovered : CoversAt support (i+2) :=
    ⟨p, pMem, Nat.dvd_of_mem_primeFactors (prev pMem)⟩
  have prevLate : anchor < i+2 := by
    by_contra! h
    have eq : i+2 = anchor := by omega
    exact free (eq ▸ prevCovered)
  refine ⟨?_, prev⟩
  intro olderCovered
  have olderLate : anchor < i+1 := by
    by_contra! h
    have eq : i+1 = anchor := by omega
    exact free (eq ▸ olderCovered)
  by_cases olderFull : support ⊆ (W (i+1)).primeFactors
  · have hno := full_excludes_two_later (show 0 < i+1 by omega) primes olderFull
    exact hno proper.1
  · have oldFull := proper_follows_full primes blocked anchorLate free (i+1)
      olderLate olderCovered olderFull
    rw [show i+1-1 = i by omega] at oldFull
    have hno := full_excludes_two_later (show 0 < i by omega) primes oldFull
    exact hno prevCovered

/-- A smaller product with a coprime cofactor is an earlier proper value. -/
theorem smaller_proper_products_occur {support : Finset ℕ} {p q u i : ℕ}
    (hp : p.Prime) (hq : q.Prime) (pMem : p ∈ support) (qMem : q ∈ support) (hqp : q ≠ p)
    (free : ¬ CoversAt support (i+1)) (full : support ⊆ (W (i+2)).primeFactors)
    (hu : 1 < u) (hA : Nat.Coprime u (W (i+1))) (hB : Nat.Coprime u (W (i+2)))
    (avoidsSupport : ∀ r ∈ support, ¬ r ∣ u) (smaller : p*u < W (i+3)) :
    ∃ j : ℕ, 0 < j ∧ j ≤ i+2 ∧ ProperAt support j ∧ W j = p*u := by
  have pos : 0 < p*u := Nat.mul_pos hp.pos (by omega)
  have pd : p ∣ p*u := dvd_mul_right _ _
  have pIn : p ∈ (p*u).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, pd, pos.ne'⟩
  obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd (show u ≠ 1 by omega)
  have rNoPrev : ¬ r ∣ W (i+2) :=
    fun h => hr.not_dvd_one (hB.gcd_eq_one ▸ Nat.dvd_gcd hd h)
  have rIn : r ∈ (p*u).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hr, dvd_trans hd (dvd_mul_left u p), pos.ne'⟩
  have pNoA : ¬ p ∣ W (i+1) := fun h => free ⟨p, pMem, h⟩
  have cp : Nat.Coprime (p*u) (W (i+1)) := (hp.coprime_iff_not_dvd.mpr pNoA).mul_left hA
  have admissible : SupportAllowed (p*u).primeFactors i := by
    refine ⟨fun hdj => Finset.disjoint_left.mp hdj pIn (full pMem), ?_, ?_⟩
    · exact (Nat.disjoint_primeFactors pos.ne' (W_pos (i := i+1) (by omega)).ne').mpr cp
    · exact fun hs => rNoPrev (Nat.dvd_of_mem_primeFactors (hs rIn))
  obtain ⟨j, hj, hjle, eq⟩ :=
    table_mem_iff.mp (smaller_admissible_is_historical pos smaller admissible)
  refine ⟨j, hj, hjle, ⟨⟨p, pMem, eq.symm ▸ pd⟩, ?_⟩, eq⟩
  intro wrong
  have qd : q ∣ p*u := eq ▸ Nat.dvd_of_mem_primeFactors (wrong qMem)
  rcases hq.dvd_mul.mp qd with qDP | qDU
  · exact hqp (prime_eq_of_dvd hq hp qDP)
  · exact avoidsSupport q qMem qDU

/-- A completed debut above the historical p-multiple bound forces a small term two places later. -/
theorem bounded_after_large_debut {p Q U N i : ℕ}
    (hp : p.Prime) (hQ : Q.Prime) (pLe : p ≤ U) (big : U < Q)
    (finish : i+5 ≤ N)
    (bound : ∀ j : ℕ, 0 < j → j ≤ N → p ∣ W j → W j ≤ U)
    (newQ : ∀ j : ℕ, 0 < j → j ≤ i+2 → ¬ Q ∣ W j)
    (hd : Q ∣ W (i+3)) : W (i+5) ≤ p*U := by
  obtain ⟨b, hb, hbprev, debut⟩ := debut_shape i hQ hd newQ
  have qAvoid := newQ (i+2) (by omega) le_rfl
  have hNoP : ¬ p ∣ W (i+3) := by
    intro h
    exact (not_le_of_gt big)
      ((Nat.le_of_dvd (W_pos (i := i+3) (by omega)) hd).trans (bound _ (by omega) (by omega) h))
  have noBnext : ¬ b ∣ W (i+4) := by
    intro h
    exact hb.not_dvd_one ((W_lagTwo (i+1)).gcd_eq_one ▸ Nat.dvd_gcd h hbprev)
  have retained : Q ∣ W (i+4) := by
    obtain ⟨r, hr, hdNext, hdPrev⟩ := W_overlap (i+1)
    change r ∣ W (i+3) at hdPrev
    rw [debut] at hdPrev
    rcases hr.dvd_mul.mp hdPrev with h | h
    · exact (noBnext (prime_eq_of_dvd hr hb h ▸ hdNext)).elim
    · exact prime_eq_of_dvd hr hQ h ▸ hdNext
  have nextNoP : ¬ p ∣ W (i+4) := by
    intro h
    exact (not_le_of_gt big) ((Nat.le_of_dvd (W_pos (i := i+4) (by omega)) retained).trans
      (bound _ (by omega) (by omega) h))
  obtain ⟨v, hv⟩ := retained
  have vne : v ≠ 1 := by
    intro eq
    have eqPrime : W (i+4) = Q := by simpa [eq] using hv
    exact W_not_prime_power (i+1) (eqPrime.symm ▸ hQ.isPrimePow)
  have vpos : 0 < v := by
    by_contra! h
    have vz : v = 0 := by omega
    exact (W_pos (i := i+4) (by omega)).ne' (by simp [hv,vz])
  have aCandidate {r : ℕ} (hr : r.Prime) (noA : ¬ r ∣ W (i+2)) (noH : ¬ r ∣ W (i+3)) :
      v ≤ r := by
    have unused (j : ℕ) (hj : 0 < j) (hle : j ≤ i+3) : W j ≠ Q*r := by
      intro eq
      by_cases early : j ≤ i+2
      · exact newQ j hj early (eq ▸ dvd_mul_right Q r)
      · have ej : j = i+3 := by omega
        subst j
        exact noH (eq ▸ dvd_mul_left r Q)
    have le := W_prime_pair_bound (i+1) hQ hr hd qAvoid noH noA unused
    have mulLe : Q*v ≤ Q*r := hv ▸ le
    exact Nat.le_of_mul_le_mul_right (by simpa only [Nat.mul_comm] using mulLe) hQ.pos
  have vLe : v ≤ U := by
    by_cases pA : p ∣ W (i+2)
    · have aLe := bound (i+2) (by omega) (by omega) pA
      have aPos := W_pos (i := i+2) (by omega)
      have aLarge : 2 < W (i+2) := by
        by_contra! a
        have bpLe := Nat.le_of_dvd aPos hbprev
        have p_a := Nat.le_of_dvd aPos pA
        have btwo := hb.two_le
        have ptwo := hp.two_le
        have eq : p = b := by omega
        exact hNoP (eq ▸ show b ∣ W (i+3) by rw [debut]; exact dvd_mul_right _ _)
      obtain ⟨r, hr, rA⟩ := Nat.exists_prime_and_dvd
        (show W (i+2)-1 ≠ 1 by omega)
      have rLe := Nat.le_of_dvd (by omega : 0 < W (i+2)-1) rA
      have noA : ¬ r ∣ W (i+2) := by
        intro ra
        apply hr.not_dvd_one
        simpa only [show W (i+2)-(W (i+2)-1) = 1 by omega] using Nat.dvd_sub ra rA
      have noH : ¬ r ∣ W (i+3) := by
        rw [debut]
        intro rH
        rcases hr.dvd_mul.mp rH with rb | rq
        · exact noA (prime_eq_of_dvd hr hb rb ▸ hbprev)
        · have eq := prime_eq_of_dvd hr hQ rq
          omega
      exact (aCandidate hr noA noH).trans (by omega)
    · exact (aCandidate hp pA hNoP).trans pLe
  obtain ⟨u, hu, uDiv⟩ := Nat.exists_prime_and_dvd vne
  have uLe := (Nat.le_of_dvd vpos uDiv).trans vLe
  have uNext : u ∣ W (i+4) := hv.symm ▸ dvd_trans uDiv (dvd_mul_left v Q)
  have uNoH : ¬ u ∣ W (i+3) := by
    rw [debut]
    intro uH
    rcases hu.dvd_mul.mp uH with ub | uq
    · exact noBnext (prime_eq_of_dvd hu hb ub ▸ uNext)
    · have eq := prime_eq_of_dvd hu hQ uq
      omega
  obtain ⟨e, ePos, beyond, eBound, _, _⟩ := EnotsWolleyExchange.rescale_above hp hu.pos uLe
  have fresh (j : ℕ) (hj : 0 < j) (hle : j ≤ i+4) : W j ≠ u*p^e := by
    intro eq
    have pd : p ∣ u*p^e := dvd_trans (dvd_pow_self p ePos.ne') (dvd_mul_left _ _)
    have old := bound j hj (by omega) (eq ▸ pd)
    omega
  exact (W_prime_power_bound (i+2) hu hp ePos uNext uNoH nextNoP hNoP fresh).trans eBound

/-- At most one previously unseen prime divides a single noninitial term. -/
theorem prime_debut_unique {q r i : ℕ} (hq : q.Prime) (hr : r.Prime)
    (freshQ : ∀ j : ℕ, 0 < j → j ≤ i+2 → ¬ q ∣ W j)
    (freshR : ∀ j : ℕ, 0 < j → j ≤ i+2 → ¬ r ∣ W j)
    (dq : q ∣ W (i+3)) (dr : r ∣ W (i+3)) : r = q := by
  obtain ⟨b, hb, hbprev, debut⟩ := debut_shape i hq dq freshQ
  rw [debut] at dr
  rcases hr.dvd_mul.mp dr with rb | rq
  · exact (freshR (i+2) (by omega) le_rfl (prime_eq_of_dvd hr hb rb ▸ hbprev)).elim
  · exact prime_eq_of_dvd hr hq rq

/-- Every prime smaller than a debut prime already occurs in the prefix. -/
theorem smaller_prime_seen_before_debut {q r i : ℕ} (hq : q.Prime) (hr : r.Prime)
    (smaller : r < q) (freshQ : ∀ j : ℕ, 0 < j → j ≤ i+2 → ¬ q ∣ W j)
    (qd : q ∣ W (i+3)) :
    ∃ j : ℕ, 0 < j ∧ j ≤ i+2 ∧ r ∣ W j := by
  by_contra absent
  push Not at absent
  obtain ⟨b, hb, bPrev, debut⟩ := debut_shape i hq qd freshQ
  have bHere : b ∣ W (i+3) := by rw [debut]; exact dvd_mul_right _ _
  have bNoBack : ¬ b ∣ W (i+1) :=
    fun h => hb.not_dvd_one ((W_lagTwo i).gcd_eq_one ▸ Nat.dvd_gcd bHere h)
  have fresh (j : ℕ) (hj : 0 < j) (hjle : j ≤ i+2) : W j ≠ b*r :=
    fun eq => absent j hj hjle (eq ▸ dvd_mul_left r b)
  have chosen := W_prime_pair_bound i hb hr bPrev bNoBack (absent _ (by omega) le_rfl)
    (absent _ (by omega) (by omega)) fresh
  rw [debut] at chosen
  exact (not_lt_of_ge chosen) (Nat.mul_lt_mul_of_pos_left smaller hb.pos)

private theorem appeared_prime_lt_unseen {q r N j : ℕ} (hq : q.Prime) (hr : r.Prime)
    (absent : ∀ k : ℕ, 0 < k → k ≤ N → ¬ q ∣ W k)
    (hj : 0 < j) (hjle : j ≤ N) (rDiv : r ∣ W j) : r < q := by
  classical
  by_contra! hqr
  have neq : q ≠ r := fun eq => absent j hj hjle (eq.symm ▸ rDiv)
  have lt : q < r := lt_of_le_of_ne hqr neq
  have existsR : ∃ k : ℕ, 0 < k ∧ r ∣ W k := ⟨j, hj, rDiv⟩
  let j₀ := Nat.find existsR
  have spec : 0 < j₀ ∧ r ∣ W j₀ := Nat.find_spec existsR
  have held : j₀ ≤ N := (Nat.find_min' existsR ⟨hj, rDiv⟩).trans hjle
  by_cases early : j₀ ≤ 2
  · have small : j₀ = 1 ∨ j₀ = 2 := by omega
    rcases small with e | e
    · exact hr.not_dvd_one (by simpa only [e, W_one] using spec.2)
    · have rtwo := prime_eq_of_dvd hr Nat.prime_two (by simpa only [e, W_two] using spec.2)
      have := hq.two_le
      omega
  let i := j₀-3
  have ei : j₀ = i+3 := by dsimp [i]; omega
  have fresh (k : ℕ) (hk : 0 < k) (hklt : k ≤ i+2) : ¬ r ∣ W k :=
    fun hd => Nat.find_min existsR (show k < j₀ by omega) ⟨hk, hd⟩
  obtain ⟨k, hk, hkLe, qDiv⟩ := smaller_prime_seen_before_debut hr hq lt fresh (ei ▸ spec.2)
  exact absent k hk (by omega) qDiv

/-- A prime absent from the prefix bounds every selected value by its square. -/
theorem prefix_below_unseen_prime_square {q N j : ℕ} (hq : q.Prime)
    (absent : ∀ k : ℕ, 0 < k → k ≤ N → ¬ q ∣ W k)
    (hj : 0 < j) (hN : j ≤ N) : W j < q^2 := by
  by_cases early : j ≤ 2
  · have lower : 4 ≤ q*q := Nat.mul_le_mul hq.two_le hq.two_le
    have small : j = 1 ∨ j = 2 := by omega
    rcases small with rfl | rfl
    · rw [W_one, pow_two]; omega
    · rw [W_two, pow_two]; omega
  let i := j-3
  have ei : j = i+3 := by dsimp [i]; omega
  obtain ⟨b, hb, bHere, bPrev⟩ := W_overlap i
  have bSmall := appeared_prime_lt_unseen hq hb absent (by omega : 0 < i+2)
    (by omega : i+2 ≤ N) bPrev
  have bNoBack : ¬ b ∣ W (i+1) :=
    fun h => hb.not_dvd_one ((W_lagTwo i).gcd_eq_one ▸ Nat.dvd_gcd bHere h)
  have fresh (k : ℕ) (hk : 0 < k) (hkLe : k ≤ i+2) : W k ≠ b*q :=
    fun eq => absent k hk (by omega) (eq ▸ dvd_mul_left q b)
  have upper := W_prime_pair_bound i hb hq bPrev bNoBack (absent _ (by omega) (by omega))
    (absent _ (by omega) (by omega)) fresh
  rw [ei, pow_two]
  exact upper.trans_lt (Nat.mul_lt_mul_of_pos_right bSmall hq.pos)

private noncomputable def firstOccurrence (prime : ℕ) : ℕ := by
  classical
  exact if h : ∃ i : ℕ, 0 < i ∧ prime ∣ W i then Nat.find h else 0

private theorem firstOccurrence_spec {r : ℕ}
    (occurs : ∃ i : ℕ, 0 < i ∧ r ∣ W i) :
    (0 < firstOccurrence r ∧ r ∣ W (firstOccurrence r)) ∧
      ∀ i : ℕ, 0 < i → r ∣ W i → firstOccurrence r ≤ i := by
  classical
  simp only [firstOccurrence, dif_pos occurs]
  exact ⟨Nat.find_spec occurs, fun _ hi hd => Nat.find_min' occurs ⟨hi, hd⟩⟩

private theorem firstOccurrence_bounds {r U N : ℕ} (hr : r.Prime) (hU : 2 ≤ U)
    (rLarge : U < r) (seen : ∃ j : ℕ, 0 < j ∧ j ≤ N ∧ r ∣ W j) :
    3 ≤ firstOccurrence r ∧ firstOccurrence r ≤ N ∧ r ∣ W (firstOccurrence r) ∧
      ∀ i : ℕ, 0 < i → i < firstOccurrence r → ¬ r ∣ W i := by
  obtain ⟨j, hj, jle, rd⟩ := seen
  obtain ⟨⟨positive, divides⟩, least⟩ := firstOccurrence_spec ⟨j, hj, rd⟩
  have noninit : 3 ≤ firstOccurrence r := by
    by_contra! early
    have small : firstOccurrence r = 1 ∨ firstOccurrence r = 2 := by omega
    rcases small with e | e
    · exact hr.not_dvd_one (by simpa only [e, W_one] using divides)
    · exact (not_le_of_gt rLarge)
        ((Nat.le_of_dvd (by decide : 0 < 2) (by simpa only [e, W_two] using divides)).trans hU)
  exact ⟨noninit, (least j hj rd).trans jle, divides,
    fun i hi earlier hd => (not_le_of_gt earlier) (least i hi hd)⟩

private theorem firstOccurrence_injective_large {r s U N : ℕ} (hr : r.Prime) (hs : s.Prime)
    (hU : 2 ≤ U) (rLarge : U < r) (sLarge : U < s)
    (rSeen : ∃ j : ℕ, 0 < j ∧ j ≤ N ∧ r ∣ W j)
    (sSeen : ∃ j : ℕ, 0 < j ∧ j ≤ N ∧ s ∣ W j)
    (eq : firstOccurrence r = firstOccurrence s) : r = s := by
  obtain ⟨rLate, _, rDiv, rBefore⟩ := firstOccurrence_bounds hr hU rLarge rSeen
  obtain ⟨_, _, sDiv, sBefore⟩ := firstOccurrence_bounds hs hU sLarge sSeen
  let i := firstOccurrence r-3
  have ei : firstOccurrence r = i+3 := by dsimp [i]; omega
  exact (prime_debut_unique hr hs
    (fun j hj hle => rBefore j hj (by omega))
    (fun j hj hle => sBefore j hj (by omega))
    (ei ▸ rDiv) ((eq.symm.trans ei) ▸ sDiv)).symm

/-- Completed large debuts contribute at most p*U, with at most two unfinished debuts. -/
theorem prime_frontier_count {p q U N : ℕ} (hp : p.Prime) (pLe : p ≤ U)
    (bound : ∀ j : ℕ, 0 < j → j ≤ N → p ∣ W j → W j ≤ U)
    (seenBelow : ∀ r : ℕ, r.Prime → r < q → ∃ j : ℕ, 0 < j ∧ j ≤ N ∧ r ∣ W j) :
    (Nat.primesLE q).card ≤ (Nat.primesLE U).card + p*U + 3 := by
  classical
  have Ularge := hp.two_le.trans pLe
  let completed := (Nat.primesLE q).filter fun r =>
    U < r ∧ r < q ∧ firstOccurrence r+2 ≤ N
  let unfinished := (Nat.primesLE q).filter fun r =>
    U < r ∧ r < q ∧ N < firstOccurrence r+2
  have completeCount : completed.card ≤ p*U := by
    have h : completed.card ≤ (Finset.Icc 1 (p*U)).card := by
      apply Finset.card_le_card_of_injOn (fun r : ℕ => W (firstOccurrence r+2))
      · intro r hr
        obtain ⟨base, more, below, close⟩ := Finset.mem_filter.mp hr
        have rp := Nat.prime_of_mem_primesLE base
        have rSeen := seenBelow r rp below
        obtain ⟨late, _, div, before⟩ := firstOccurrence_bounds rp Ularge more rSeen
        let i := firstOccurrence r - 3
        have eq : firstOccurrence r = i+3 := by dsimp [i]; omega
        have upper := bounded_after_large_debut hp rp pLe more (by omega) bound
          (fun j hj hjle => before j hj (by omega)) (eq ▸ div)
        apply Finset.mem_Icc.mpr
        constructor
        · exact W_pos (i := firstOccurrence r+2) (by omega)
        · simpa only [show i+5 = firstOccurrence r+2 by omega] using upper
      · intro r hr s hs hEqual
        obtain ⟨rb, ru, rq, _⟩ := Finset.mem_filter.mp hr
        obtain ⟨sb, su, sq, _⟩ := Finset.mem_filter.mp hs
        have rp := Nat.prime_of_mem_primesLE rb
        have sp := Nat.prime_of_mem_primesLE sb
        have same : firstOccurrence r+2 = firstOccurrence s+2 :=
          W_injOn (by dsimp; omega) (by dsimp; omega) hEqual
        exact firstOccurrence_injective_large rp sp Ularge ru su (seenBelow r rp rq)
          (seenBelow s sp sq) (by omega)
    simpa using h
  have unfinishedCount : unfinished.card ≤ 2 := by
    have h : unfinished.card ≤ (Finset.range 2).card := by
      apply Finset.card_le_card_of_injOn (fun r : ℕ => N-firstOccurrence r)
      · intro r hr
        obtain ⟨rb, ru, rq, hl⟩ := Finset.mem_filter.mp hr
        change N-firstOccurrence r ∈ Finset.range 2
        apply Finset.mem_range.mpr
        omega
      · intro r hr s hs heq
        obtain ⟨rb, ru, rq, _⟩ := Finset.mem_filter.mp hr
        obtain ⟨sb, su, sq, _⟩ := Finset.mem_filter.mp hs
        have rp := Nat.prime_of_mem_primesLE rb
        have sp := Nat.prime_of_mem_primesLE sb
        have rSeen := seenBelow r rp rq
        have sSeen := seenBelow s sp sq
        have rIndex := (firstOccurrence_bounds rp Ularge ru rSeen).2.1
        have sIndex := (firstOccurrence_bounds sp Ularge su sSeen).2.1
        change N-firstOccurrence r = N-firstOccurrence s at heq
        exact firstOccurrence_injective_large rp sp Ularge ru su rSeen sSeen (by omega)
    simpa using h
  have all : Nat.primesLE q ⊆ Nat.primesLE U ∪ (completed ∪ (unfinished ∪ {q})) := by
    intro r hr
    obtain ⟨rq, rp⟩ := Nat.mem_primesLE.mp hr
    by_cases small : r ≤ U
    · exact Finset.mem_union.mpr (Or.inl (Nat.mem_primesLE.mpr ⟨small, rp⟩))
    apply Finset.mem_union.mpr
    right
    by_cases eq : r = q
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr
        (Or.inr (Finset.mem_singleton.mpr eq))))
    have lt := lt_of_le_of_ne rq eq
    by_cases finished : firstOccurrence r+2 ≤ N
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr
        ⟨hr, Nat.lt_of_not_ge small, lt, finished⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inl
        (Finset.mem_filter.mpr ⟨hr, Nat.lt_of_not_ge small, lt, Nat.lt_of_not_ge finished⟩))))
  have total := Finset.card_le_card all
  have c1 := Finset.card_union_le (Nat.primesLE U) (completed ∪ (unfinished ∪ {q}))
  have c2 := Finset.card_union_le completed (unfinished ∪ {q})
  have c3 := Finset.card_union_le unfinished ({q} : Finset ℕ)
  rw [Finset.card_singleton] at c3
  omega

/-- A bound on historical multiples of a fixed prime controls the whole prefix polynomially. -/
theorem prefix_polynomial_in_multiple_bound {p U N : ℕ} (hp : p.Prime) (pLe : p ≤ U)
    (bounded : ∀ j : ℕ, 0 < j → j ≤ N → p ∣ W j → W j ≤ U)
    {j : ℕ} (hj : 0 < j) (hjle : j ≤ N) :
    W j < (16*((p+1)*U+6)^2)^2 := by
  classical
  have unseenExists : ∃ q : ℕ, q.Prime ∧
      ∀ i : ℕ, 0 < i → i ≤ N → ¬ q ∣ W i := by
    obtain ⟨q, qLarge, qPrime⟩ := Nat.exists_infinite_primes ((wtab N).sum+1)
    refine ⟨q, qPrime, ?_⟩
    intro i hi hile hd
    have mem : W i ∈ wtab N := table_mem_iff.mpr ⟨i, hi, hile, rfl⟩
    have low := Nat.le_of_dvd (W_pos hi) hd
    have up := List.le_sum_of_mem mem
    omega
  let q := Nat.find unseenExists
  have spec : q.Prime ∧ ∀ i : ℕ, 0 < i → i ≤ N → ¬ q ∣ W i := Nat.find_spec unseenExists
  have seenBelow (r : ℕ) (rp : r.Prime) (rlt : r < q) :
      ∃ i : ℕ, 0 < i ∧ i ≤ N ∧ r ∣ W i := by
    by_contra missed
    push Not at missed
    exact Nat.find_min unseenExists rlt ⟨rp, missed⟩
  have count := prime_frontier_count hp pLe bounded seenBelow
  have smallCount : (Nat.primesLE U).card ≤ U+1 := by
    have subset : Nat.primesLE U ⊆ Finset.range (U+1) := by
      intro r hr
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_mem_primesLE hr))
    simpa using Finset.card_le_card subset
  have simpleCount : (Nat.primesLE q).card+2 ≤ (p+1)*U+6 := by
    rw [Nat.add_mul, one_mul]
    omega
  have qBound : q ≤ 16*((p+1)*U+6)^2 :=
    (EnotsWolleyExchange.prime_count_polynomial_bound q).trans
      (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left simpleCount 2))
  exact (prefix_below_unseen_prime_square spec.1 spec.2 hj hjle).trans_le
    (Nat.pow_le_pow_left qBound 2)

/-- At a proper record the full historical prefix is polynomially bounded by its height. -/
theorem prefix_polynomial_at_proper_record {support : Finset ℕ}
    {p q cutoff anchor N : ℕ}
    (primes : ∀ r ∈ support, r.Prime)
    (pMem : p ∈ support) (qMem : q ∈ support) (hne : q ≠ p)
    (blocked : ∀ n, cutoff < n → ¬ SupportAllowed support n)
    (anchorLate : cutoff+1 < anchor) (free : ¬ CoversAt support anchor)
    (recordHigh : (wtab anchor).sum ≤ W N)
    (record : ∀ i : ℕ, 0 < i → i < N → ProperAt support i → W i < W N)
    {j : ℕ} (hj : 0 < j) (hjle : j ≤ N) :
    W j < (16*((p+1)*(p*W N)+6)^2)^2 := by
  have hp := primes p pMem
  have Hpos := W_pos (i := N) (by omega)
  have pLe : p ≤ p*W N := by simpa using Nat.mul_le_mul_left p Hpos
  have Hle : W N ≤ p*W N := by simpa using Nat.mul_le_mul_right (W N) hp.pos
  have historical (i : ℕ) (hi : 0 < i) (hile : i ≤ N) (pd : p ∣ W i) :
      W i ≤ p*W N := by
    by_cases early : i ≤ anchor
    · have hm : W i ∈ wtab anchor := table_mem_iff.mpr ⟨i, hi, early, rfl⟩
      exact (List.le_sum_of_mem hm).trans (recordHigh.trans Hle)
    · by_cases full : support ⊆ (W i).primeFactors
      · let k := i-3
        have ek : i = k+3 := by dsimp [k]; omega
        obtain ⟨w, wp, wle, wproper, wheight⟩ :=
          full_value_bound_after_free (i := k) primes pMem qMem hne blocked anchorLate free
            (by omega) (by rwa [← ek])
        have wsmall := record w wp (by omega) wproper
        rw [← ek] at wheight
        exact wheight.le.trans (Nat.mul_le_mul_left p wsmall.le)
      · by_cases eq : i = N
        · simpa [eq] using Hle
        · exact (record i hi (by omega) ⟨⟨p, pMem, pd⟩, full⟩).le.trans Hle
  exact prefix_polynomial_in_multiple_bound hp pLe historical hj hjle


open Classical in
theorem proper_count_le_full_plus_anchor {support : Finset ℕ} {cutoff anchor : ℕ}
    (primes : ∀ r ∈ support, r.Prime)
    (blocked : ∀ i, cutoff < i → ¬ SupportAllowed support i)
    (anchorLate : cutoff+1 < anchor) (free : ¬ CoversAt support anchor) (N : ℕ) :
    ((Finset.Icc 1 N).filter (ProperAt support)).card ≤
      ((Finset.Icc 1 N).filter fun j => support ⊆ (W j).primeFactors).card + anchor := by
  let properTail := (Finset.Ioc anchor N).filter fun j =>
    CoversAt support j ∧ ¬ support ⊆ (W j).primeFactors
  let fullTail := (Finset.Icc anchor N).filter fun j => support ⊆ (W j).primeFactors
  let full := (Finset.Icc 1 N).filter fun j => support ⊆ (W j).primeFactors
  have all : (Finset.Icc 1 N).filter (ProperAt support) ⊆ Finset.Icc 1 anchor ∪ properTail := by
    intro j hj
    obtain ⟨h, proper⟩ := Finset.mem_filter.mp hj
    obtain ⟨pos, upper⟩ := Finset.mem_Icc.mp h
    by_cases early : j ≤ anchor
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_Icc.mpr ⟨pos, early⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr
        ⟨Finset.mem_Ioc.mpr ⟨Nat.lt_of_not_ge early, upper⟩, proper⟩))
  have subset : fullTail ⊆ full := by
    intro j hj
    obtain ⟨h, hf⟩ := Finset.mem_filter.mp hj
    obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hi⟩, hf⟩
  have tailCount : properTail.card ≤ fullTail.card :=
    count_proper_le_full_after_free primes blocked anchorLate free N
  have fullCount := Finset.card_le_card subset
  have a := Finset.card_le_card all
  have b := Finset.card_union_le (Finset.Icc 1 anchor) properTail
  rw [Nat.card_Icc, Nat.add_sub_cancel] at b
  change _ ≤ full.card + anchor
  omega

open Classical in
/-- Distinct admissible cofactors give distinct earlier proper indices. -/
theorem count_coprime_cofactors_le_proper {support : Finset ℕ} {p q i : ℕ}
    (primes : ∀ r ∈ support, r.Prime)
    (pMem : p ∈ support) (qMem : q ∈ support) (hqp : q ≠ p)
    (free : ¬ CoversAt support (i+1)) (full : support ⊆ (W (i+2)).primeFactors) :
    ((Finset.range (W (i+3))).filter fun u =>
      1 < u ∧ p*u < W (i+3) ∧
        u.Coprime (support.prod id * W (i+1) * W (i+2))).card ≤
      ((Finset.Icc 1 (i+2)).filter (ProperAt support)).card := by
  let D := support.prod id * W (i+1) * W (i+2)
  let cofactors := (Finset.range (W (i+3))).filter fun u =>
    1 < u ∧ p*u < W (i+3) ∧ u.Coprime D
  let earlier := (Finset.Icc 1 (i+2)).filter (ProperAt support)
  change cofactors.card ≤ earlier.card
  have occurs (u : ℕ) (hu : u ∈ cofactors) : ∃ j ∈ earlier, W j = p*u := by
    obtain ⟨_, uLarge, less, cop⟩ := Finset.mem_filter.mp hu
    have da : W (i+1) ∣ D :=
      dvd_trans (dvd_mul_left _ _) (dvd_mul_right _ _)
    have db : W (i+2) ∣ D := dvd_mul_left _ _
    have avoids (r : ℕ) (hr : r ∈ support) : ¬ r ∣ u := by
      intro du
      have rad : r ∣ support.prod id := Finset.dvd_prod_of_mem id hr
      have dd : r ∣ D := dvd_trans rad (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _))
      exact (primes r hr).not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd du dd)
    obtain ⟨j, hj, jle, proper, eq⟩ :=
      smaller_proper_products_occur (primes p pMem) (primes q qMem) pMem qMem hqp
        free full uLarge (Nat.Coprime.coprime_dvd_right da cop)
        (Nat.Coprime.coprime_dvd_right db cop) avoids less
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj, jle⟩, proper⟩, eq⟩
  let f (u : ℕ) := if hu : u ∈ cofactors then Classical.choose (occurs u hu) else 0
  have fGood (u : ℕ) (hu : u ∈ cofactors) : f u ∈ earlier ∧ W (f u) = p*u := by
    simpa only [f, dif_pos hu] using Classical.choose_spec (occurs u hu)
  apply Finset.card_le_card_of_injOn f
  · exact fun u hu => (fGood u hu).1
  · intro u hu v hv eq
    have equal : p*u = p*v := by
      rw [← (fGood u hu).2, ← (fGood v hv).2, eq]
    exact Nat.eq_of_mul_eq_mul_left (primes p pMem).pos equal

open Classical in
/-- The admissible-cofactor count at a proper term is a lower bound for the full population up to an offset. -/
theorem cofactor_count_le_full_plus_anchor_at_proper {support : Finset ℕ}
    {p q cutoff anchor i : ℕ}
    (primes : ∀ r ∈ support, r.Prime)
    (pMem : p ∈ support) (qMem : q ∈ support) (hqp : q ≠ p)
    (blocked : ∀ j, cutoff < j → ¬ SupportAllowed support j)
    (anchorLate : cutoff+1 < anchor) (free : ¬ CoversAt support anchor)
    (late : anchor < i+3) (proper : ProperAt support (i+3)) :
    ((Finset.range (W (i+3))).filter fun u =>
      1 < u ∧ p*u < W (i+3) ∧
        u.Coprime (support.prod id * W (i+1) * W (i+2))).card ≤
      ((Finset.Icc 1 (i+2)).filter fun j => support ⊆ (W j).primeFactors).card + anchor := by
  obtain ⟨olderFree, previousFull⟩ :=
    proper_neighborhood primes pMem blocked anchorLate free late proper
  exact (count_coprime_cofactors_le_proper primes pMem qMem hqp olderFree previousFull).trans
    (proper_count_le_full_plus_anchor primes blocked anchorLate free (i+2))

open scoped BigOperators

open Classical in
/-- The Euler-product estimate gives a finite lower bound on the full population. -/
theorem density_lower_bound_for_full_count {support : Finset ℕ}
    {p q cutoff anchor i : ℕ}
    (primes : ∀ r ∈ support, r.Prime)
    (pMem : p ∈ support) (qMem : q ∈ support) (hqp : q ≠ p)
    (blocked : ∀ j, cutoff < j → ¬ SupportAllowed support j)
    (anchorLate : cutoff+1 < anchor) (free : ¬ CoversAt support anchor)
    (late : anchor < i+3) (proper : ProperAt support (i+3)) :
    let D := support.prod id * W (i+1) * W (i+2)
    let L := (W (i+3)-1)/p
    (L:ℝ)*(∏ r ∈ D.primeFactors, ((1:ℝ)-1/(r:ℝ))) ≤
      (((Finset.Icc 1 (i+2)).filter fun j => support ⊆ (W j).primeFactors).card : ℝ)
        + (anchor:ℝ) + 1 + (2:ℝ)^D.primeFactors.card := by
  intro D L
  have pPos := (primes p pMem).pos
  have dPos : 0 < D := Nat.mul_pos
    (Nat.mul_pos (Finset.prod_pos (fun r hr => (primes r hr).pos)) (W_pos (i := i+1) (by omega)))
    (W_pos (i := i+2) (by omega))
  let choices := (Finset.range (W (i+3))).filter fun u =>
    1 < u ∧ p*u < W (i+3) ∧ u.Coprime D
  let full := (Finset.Icc 1 (i+2)).filter fun j => support ⊆ (W j).primeFactors
  let coprime := EnotsWolleyCofactors.avoids L D.primeFactors
  have inject : coprime.card ≤ (insert 1 choices).card := by
    apply Finset.card_le_card_of_injOn (fun a : Fin L => (a:ℕ)+1)
    · intro a ha
      change (a:ℕ)+1 ∈ insert 1 choices
      by_cases zero : (a:ℕ) = 0
      · simp [zero]
      have cop := (EnotsWolleyCofactors.mem_avoids_primeFactors_iff dPos).mp ha
      have prodLe : ((a:ℕ)+1)*p ≤ W (i+3)-1 :=
        (Nat.le_div_iff_mul_le pPos).mp (Nat.succ_le_of_lt a.isLt)
      rw [Nat.mul_comm] at prodLe
      have window : p*((a:ℕ)+1) < W (i+3) := by
        have := W_pos (i := i+3) (by omega)
        omega
      have uLe : (a:ℕ)+1 ≤ p*((a:ℕ)+1) := by
        simpa using Nat.mul_le_mul_right ((a:ℕ)+1) pPos
      exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (uLe.trans_lt window), by omega, window, cop⟩)
    · intro a _ b _ eq
      apply Fin.ext
      change (a:ℕ)+1 = (b:ℕ)+1 at eq
      omega
  have choicesBound : choices.card ≤ full.card + anchor :=
    cofactor_count_le_full_plus_anchor_at_proper primes pMem qMem hqp blocked
      anchorLate free late proper
  have population : coprime.card ≤ full.card + anchor + 1 :=
    inject.trans ((Finset.card_insert_le 1 choices).trans (Nat.add_le_add_right choicesBound 1))
  have populationReal : (coprime.card : ℝ) ≤ (full.card:ℝ)+(anchor:ℝ)+1 := by
    exact_mod_cast population
  have approximation := EnotsWolleyCofactors.card_avoids_error_bound L
    (support := D.primeFactors) (fun _ => Nat.prime_of_mem_primeFactors)
  have lower := (abs_le.mp approximation).1
  change -(2:ℝ)^D.primeFactors.card ≤
    (coprime.card:ℝ) - (L:ℝ)*(∏ r ∈ D.primeFactors, ((1:ℝ)-1/(r:ℝ))) at lower
  change _ ≤ (full.card:ℝ) + (anchor:ℝ) + 1 + (2:ℝ)^D.primeFactors.card
  linarith


/-- A valid exchange gives a smaller proper value that already appeared before the source. -/
theorem prime_exchange_is_historical {support : Finset ℕ} {i Y c d t s r ell h : ℕ}
    (cPos : 0 < c) (dPos : 0 < d) (cSupport : c.primeFactors = support)
    (source : W (i+3) = c*d*r)
    (small : ∀ p ∈ support, p ≤ Y) (freePart : Disjoint support d.primeFactors)
    (rPrime : r.Prime) (tPrime : t.Prime) (sPrime : s.Prime) (ellPrime : ell.Prime)
    (ht : t ∈ support) (hs : s ∈ support) (hne : t ≠ s)
    (rLarge : Y < r) (rAbsent : ¬ r ∣ d)
    (keep : ProtectedAt support i h) (hDiv : h ∣ d)
    (exclude : ¬ ell ∣ W (i+1)*d)
    (low : 3*(c*r) < 4*(t*ell)) (high : t*ell < c*r) :
    ∃ j : ℕ, 0 < j ∧ j ≤ i+2 ∧ W j = t*d*ell ∧ ProperAt support j ∧
      3*W (i+3) < 4*W j ∧ W j < W (i+3) ∧ (W j).primeFactors ∩ support = {t} ∧
      (EnotsWolleyExchange.largeFactors Y (W j)).card =
        (EnotsWolleyExchange.largeFactors Y (W (i+3))).card := by
  rcases keep with ⟨hPrime, _, _, choice⟩
  have ellAbsent : ¬ ell ∣ d := fun hd => exclude (dvd_trans hd (dvd_mul_left _ _))
  have ellNoBack : ¬ ell ∣ W (i+1) := fun hd => exclude (dvd_trans hd (dvd_mul_right _ _))
  have result := EnotsWolleyExchange.exchange_preserves_large_count
    cPos dPos cSupport small freePart rPrime tPrime sPrime ellPrime ht hs hne
    rLarge rAbsent ellAbsent low high
  obtain ⟨_, third, below, intersection, largeCount⟩ := result
  have valuePos : 0 < t*d*ell := Nat.mul_pos (Nat.mul_pos tPrime.pos dPos) ellPrime.pos
  have tIn : t ∈ (t*d*ell).primeFactors := by
    have inBoth : t ∈ (t*d*ell).primeFactors ∩ support := by rw [intersection]; simp
    exact (Finset.mem_inter.mp inBoth).1
  have hDvd : h ∣ t*d*ell :=
    dvd_trans hDiv (dvd_trans (dvd_mul_left _ _) (dvd_mul_right _ _))
  have hIn : h ∈ (t*d*ell).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hPrime, hDvd, valuePos.ne'⟩
  have tDivC : t ∣ c := Nat.dvd_of_mem_primeFactors (cSupport ▸ ht)
  have cDivW : c ∣ W (i+3) := ⟨d*r, by rw [source]; ring⟩
  have dDivW : d ∣ W (i+3) := ⟨c*r, by rw [source]; ring⟩
  have old := W_lagTwo i
  have tCop : t.Coprime (W (i+1)) :=
    Nat.Coprime.coprime_dvd_left (dvd_trans tDivC cDivW) old
  have dCop : d.Coprime (W (i+1)) := Nat.Coprime.coprime_dvd_left dDivW old
  have ellCop : ell.Coprime (W (i+1)) := ellPrime.coprime_iff_not_dvd.mpr ellNoBack
  have safe : Disjoint (t*d*ell).primeFactors (W (i+1)).primeFactors :=
    (Nat.disjoint_primeFactors valuePos.ne' (W_pos (i := i+1) (by omega)).ne').mpr
      ((tCop.mul_left dCop).mul_left ellCop)
  have prevPos := W_pos (i := i+2) (by omega)
  have allowed : SupportAllowed (t*d*ell).primeFactors i := by
    rcases choice with ⟨free, hPrev⟩ | ⟨fullPrev, hFresh⟩
    · refine ⟨?_, safe, ?_⟩
      · intro disj
        exact Finset.disjoint_left.mp disj hIn
          (Nat.mem_primeFactors.mpr ⟨hPrime, hPrev, prevPos.ne'⟩)
      · intro subFactors
        exact free ⟨t, ht, Nat.dvd_of_mem_primeFactors (subFactors tIn)⟩
    · refine ⟨fun disj => Finset.disjoint_left.mp disj tIn (fullPrev ht), safe, ?_⟩
      exact fun subFactors => hFresh (Nat.dvd_of_mem_primeFactors (subFactors hIn))
  rw [← source] at below third largeCount
  obtain ⟨j, hj, jle, eq⟩ :=
    table_mem_iff.mp (smaller_admissible_is_historical valuePos below allowed)
  have proper : ProperAt support j := by
    refine ⟨⟨t, ht, eq.symm ▸ Nat.dvd_of_mem_primeFactors tIn⟩, fun hFull => ?_⟩
    have sHere : s ∈ (t*d*ell).primeFactors ∩ support :=
      Finset.mem_inter.mpr ⟨eq ▸ hFull hs, hs⟩
    rw [intersection] at sHere
    exact hne (Finset.mem_singleton.mp sHere).symm
  exact ⟨j, hj, jle, eq, proper, by rwa [eq], by rwa [eq], by rwa [eq], by rwa [eq]⟩


/-- The exchange computed from a full source and an eligible removed prime is historical. -/
theorem prime_exchange_from_removed_prime {support : Finset ℕ} {i Y t s r ell h : ℕ}
    (full : support ⊆ (W (i+3)).primeFactors) (small : ∀ p ∈ support, p ≤ Y)
    (tPrime : t.Prime) (sPrime : s.Prime) (rPrime : r.Prime) (ellPrime : ell.Prime)
    (ht : t ∈ support) (hs : s ∈ support) (hne : t ≠ s)
    (rLarge : Y < r) (rDiv : r ∣ W (i+3)) (squarefreeAtR : ¬ r^2 ∣ W (i+3))
    (keep : ProtectedAt support i h) (different : h ≠ r)
    (exclude : ¬ ell ∣ W (i+1) *
      (W (i+3) / (EnotsWolleyExchange.targetPart support (W (i+3))*r)))
    (low : 3*(EnotsWolleyExchange.targetPart support (W (i+3))*r) < 4*(t*ell))
    (high : t*ell < EnotsWolleyExchange.targetPart support (W (i+3))*r) :
    ∃ j : ℕ, 0 < j ∧ j ≤ i+2 ∧
      W j = t*(W (i+3) / (EnotsWolleyExchange.targetPart support (W (i+3))*r))*ell ∧
      ProperAt support j ∧ 3*W (i+3) < 4*W j ∧ W j < W (i+3) ∧
      (W j).primeFactors ∩ support = {t} ∧
      (EnotsWolleyExchange.largeFactors Y (W j)).card =
        (EnotsWolleyExchange.largeFactors Y (W (i+3))).card := by
  let c := EnotsWolleyExchange.targetPart support (W (i+3))
  have positive := W_pos (i := i+3) (by omega)
  have factors := EnotsWolleyExchange.target_part_factorization positive full
  have outside : r ∉ support := fun hr => (not_le_of_gt rLarge) (small r hr)
  obtain ⟨d, dPos, dec, disj, rFresh, hIn⟩ := EnotsWolleyExchange.remove_outside_prime
    positive full rPrime keep.1 outside keep.2.1 different rDiv keep.2.2.1 squarefreeAtR
  change W (i+3) = c*d*r at dec
  have equal : W (i+3)/(c*r) = d := by
    calc
      _ = (c*d*r)/(c*r) := congrArg (fun n : ℕ => n/(c*r)) dec
      _ = (d*(c*r))/(c*r) := by congr 1; ring
      _ = d := Nat.mul_div_cancel d (Nat.mul_pos factors.1 rPrime.pos)
  change ¬ ell ∣ W (i+1)*(W (i+3)/(c*r)) at exclude
  rw [equal] at exclude
  have historical := prime_exchange_is_historical factors.1 dPos factors.2.1 dec
    small disj rPrime tPrime sPrime ellPrime ht hs hne rLarge rFresh keep hIn exclude low high
  simpa only [← equal] using historical


open Classical in
/-- At sufficiently high proper records the full population is bounded below by H over log log H. -/
theorem full_population_lower_at_proper_records {support : Finset ℕ}
    {p q cutoff anchor : ℕ}
    (primes : ∀ r ∈ support, r.Prime)
    (pMem : p ∈ support) (qMem : q ∈ support) (hne : q ≠ p)
    (blocked : ∀ j, cutoff < j → ¬ SupportAllowed support j)
    (anchorLate : cutoff+1 < anchor) (free : ¬ CoversAt support anchor) :
    ∃ C : ℝ, 0 < C ∧ ∃ bound : ℕ, ∀ i : ℕ, anchor < i+3 →
      ProperAt support (i+3) → bound ≤ W (i+3) →
      (∀ j : ℕ, 0 < j → j < i+3 → ProperAt support j → W j < W (i+3)) →
      C*(W (i+3):ℝ)/Real.log (Real.log (W (i+3):ℝ)) ≤
        (((Finset.Icc 1 (i+2)).filter fun j => support ⊆ (W j).primeFactors).card:ℝ) := by
  let P : ℕ := (16*((p+1)*p+6)^2)^2
  let A : ℝ := ((support.prod id * P^2 : ℕ):ℝ)
  have radPos : 0 < support.prod id := Finset.prod_pos (fun r hr => (primes r hr).pos)
  have aPos : 0 < A := by dsimp [A,P]; positivity
  obtain ⟨C, Cpos, eventually⟩ :=
    EnotsWolleyCofactors.cofactor_estimate_yields_population aPos 8 (primes p pMem).pos anchor
  obtain ⟨bound, eventualBound⟩ := Filter.eventually_atTop.1 eventually
  refine ⟨C, Cpos, max bound (wtab anchor).sum, ?_⟩
  intro i late proper height record
  let H := W (i+3)
  let D := support.prod id * W (i+1) * W (i+2)
  let F := (Finset.Icc 1 (i+2)).filter fun j => support ⊆ (W j).primeFactors
  have hPos : 0 < H := W_pos (i := i+3) (by omega)
  have hOne : 1 ≤ H := hPos
  have recordHigh : (wtab anchor).sum ≤ W (i+3) := (Nat.le_max_right _ _).trans height
  have threshold : bound ≤ H := (Nat.le_max_left _ _).trans height
  have inside : (p+1)*(p*H)+6 ≤ ((p+1)*p+6)*H := by
    calc
      _ ≤ (p+1)*(p*H)+6*H :=
        Nat.add_le_add_left (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left 6 hOne) _
      _ = _ := by ring
  have poly : (16*((p+1)*(p*H)+6)^2)^2 ≤ P*H^4 := by
    calc
      _ ≤ (16*(((p+1)*p+6)*H)^2)^2 :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left inside 2)) 2
      _ = _ := by dsimp [P]; ring
  have earlierBound (j : ℕ) (jpos : 0 < j) (jle : j ≤ i+3) : W j ≤ P*H^4 :=
    (prefix_polynomial_at_proper_record primes pMem qMem hne blocked anchorLate free
      recordHigh record jpos jle).le.trans poly
  have dPos : 0 < D := Nat.mul_pos (Nat.mul_pos radPos (W_pos (i := i+1) (by omega)))
    (W_pos (i := i+2) (by omega))
  have dLe : D ≤ support.prod id * P^2 * H^8 := by
    calc
      _ ≤ support.prod id * (P*H^4) * (P*H^4) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (earlierBound (i+1) (by omega) (by omega)))
          (earlierBound (i+2) (by omega) (by omega))
      _ = _ := by ring
  have dReal : (D:ℝ) ≤ A*(H:ℝ)^8 := by
    dsimp [A]
    exact_mod_cast dLe
  have finite := density_lower_bound_for_full_count primes pMem qMem hne blocked
    anchorLate free late proper
  exact eventualBound H threshold D F.card dPos dReal finite

open Classical in
/-- At a high proper record only a small number of late full terms fail the exchange conditions. -/
theorem exceptional_late_full_count_at_proper_records {support : Finset ℕ}
    {p q cutoff anchor : ℕ}
    (primes : ∀ r ∈ support, r.Prime)
    (pMem : p ∈ support) (qMem : q ∈ support) (hne : q ≠ p)
    (blocked : ∀ j, cutoff < j → ¬ SupportAllowed support j)
    (anchorLate : cutoff+1 < anchor) (free : ¬ CoversAt support anchor) :
    ∃ C : ℝ, 0 < C ∧ ∃ bound : ℕ, ∀ i : ℕ, bound ≤ W (i+3) →
      (∀ j : ℕ, 0 < j → j < i+3 → ProperAt support j → W j < W (i+3)) →
      let X := p*W (i+3)
      (((Finset.Ioc anchor (i+2)).filter fun j => support ⊆ (W j).primeFactors ∧
        ¬ EnotsWolleyExceptions.GoodSource support X (W j)).card:ℝ) ≤
      C*(X:ℝ)/(Real.log (Real.log (X:ℝ)))^2 := by
  obtain ⟨C, Cpos, arithmetic⟩ :=
    EnotsWolleyExceptions.exceptional_full_values_eventually_le support primes
  obtain ⟨bound, large⟩ := Filter.eventually_atTop.1 arithmetic
  refine ⟨C, Cpos, bound, ?_⟩
  intro i height record
  let H := W (i+3)
  let X := p*H
  let bad := (Finset.Ioc anchor (i+2)).filter fun j => support ⊆ (W j).primeFactors ∧
    ¬ EnotsWolleyExceptions.GoodSource support X (W j)
  let integers := (Finset.range X).filter fun k => support ⊆ (k+1).primeFactors ∧
    ¬ EnotsWolleyExceptions.GoodSource support X (k+1)
  have enough : bound ≤ X := by
    apply height.trans
    change H ≤ p*H
    have pOne : 1 ≤ p := (primes p pMem).pos
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right H pOne
  have positive (j : ℕ) (hj : j ∈ bad) : 0 < j :=
    Nat.zero_lt_of_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hj).1).1
  have count : bad.card ≤ integers.card := by
    apply Finset.card_le_card_of_injOn (fun j => W j-1)
    · intro j hj
      obtain ⟨jMem, full, notGood⟩ := Finset.mem_filter.mp hj
      obtain ⟨after, before⟩ := Finset.mem_Ioc.mp jMem
      have shift : j-3+3 = j := by omega
      obtain ⟨m, mPos, mLe, mProper, valueBound⟩ :=
        full_value_bound_after_free (i := j-3) primes pMem qMem hne blocked anchorLate free
          (by omega) (by rwa [shift])
      rw [shift] at valueBound
      have recordBound := record m mPos (by omega) mProper
      have value : W j < X := valueBound.trans_le
        (Nat.mul_le_mul_left p recordBound.le)
      have addBack : W j-1+1 = W j := Nat.sub_add_cancel (W_pos (positive j hj))
      change W j-1 ∈ integers
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_range.mpr (by omega), by rw [addBack]; exact ⟨full, notGood⟩⟩
    · intro j hj k hk eq
      change W j-1 = W k-1 at eq
      have left := W_pos (positive j hj)
      have right := W_pos (positive k hk)
      exact W_injOn (positive j hj) (positive k hk) (by omega)
  change (bad.card:ℝ) ≤ _
  exact (show (bad.card:ℝ) ≤ (integers.card:ℝ) by exact_mod_cast count).trans (large X enough)

open Filter in
open Classical in
/-- At high proper records the proportion of early full terms that are late good sources
can be made at least one minus any positive error. -/
theorem good_source_population_at_proper_records {support : Finset ℕ}
    {p q cutoff anchor : ℕ}
    (primes : ∀ r ∈ support, r.Prime)
    (pMem : p ∈ support) (qMem : q ∈ support) (hne : q ≠ p)
    (blocked : ∀ j, cutoff < j → ¬ SupportAllowed support j)
    (anchorLate : cutoff+1 < anchor) (free : ¬ CoversAt support anchor)
    {η : ℝ} (ηPos : 0 < η) :
    ∃ bound : ℕ, ∀ i : ℕ, anchor < i+3 → ProperAt support (i+3) → bound ≤ W (i+3) →
      (∀ j : ℕ, 0 < j → j < i+3 → ProperAt support j → W j < W (i+3)) →
      let X := p*W (i+3)
      (1-η)*(((Finset.Icc 1 (i+2)).filter fun j => support ⊆ (W j).primeFactors).card:ℝ) ≤
        (((Finset.Ioc anchor (i+2)).filter fun j => support ⊆ (W j).primeFactors ∧
          EnotsWolleyExceptions.GoodSource support X (W j)).card:ℝ) := by
  obtain ⟨c, cPos, lowerHeight, lower⟩ :=
    full_population_lower_at_proper_records primes pMem qMem hne blocked anchorLate free
  obtain ⟨d, dPos, upperHeight, upper⟩ :=
    exceptional_late_full_count_at_proper_records primes pMem qMem hne blocked anchorLate free
  let M := max 1 (max (2*d*(p:ℝ)/(η*c)) (8*(anchor:ℝ)/(η*c)))
  have tNat : Tendsto (fun H : ℕ => (H:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have tLog : Tendsto (fun H : ℕ => Real.log (H:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tNat
  have tDouble : Tendsto (fun H : ℕ => Real.log (Real.log (H:ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp tLog
  have large : ∀ᶠ H : ℕ in atTop, 2 ≤ Real.log (H:ℝ) ∧ M ≤ Real.log (Real.log (H:ℝ)) := by
    filter_upwards [tendsto_atTop.1 tLog (2:ℝ), tendsto_atTop.1 tDouble M] with H hg hl
    exact ⟨hg, hl⟩
  obtain ⟨growthHeight, growth⟩ := eventually_atTop.1 large
  refine ⟨max lowerHeight (max upperHeight growthHeight), ?_⟩
  intro i late proper height record
  let H := W (i+3)
  let X := p*H
  let x : ℝ := H
  let L := Real.log (Real.log x)
  let LX := Real.log (Real.log (X:ℝ))
  let F := (Finset.Icc 1 (i+2)).filter fun j => support ⊆ (W j).primeFactors
  let G := (Finset.Ioc anchor (i+2)).filter fun j => support ⊆ (W j).primeFactors ∧
    EnotsWolleyExceptions.GoodSource support X (W j)
  let B := (Finset.Ioc anchor (i+2)).filter fun j => support ⊆ (W j).primeFactors ∧
    ¬ EnotsWolleyExceptions.GoodSource support X (W j)
  let early := Finset.Icc 1 anchor
  obtain ⟨logBig, doubleBig⟩ := growth H ((le_max_right _ _).trans
    ((le_max_right _ _).trans height))
  have LPos : 0 < L := by
    have h : 1 ≤ L := (le_max_left _ _).trans doubleBig
    linarith
  have logPos : 0 < Real.log x := by linarith
  have xPos : 0 < x := by
    change 0 < (H:ℝ)
    exact_mod_cast (show 0 < H from W_pos (by omega))
  have lowerCount : c*x/L ≤ (F.card:ℝ) :=
    lower i late proper ((le_max_left _ _).trans height) record
  have upperCount : (B.card:ℝ) ≤ d*(X:ℝ)/LX^2 :=
    upper i ((le_max_left _ _).trans ((le_max_right _ _).trans height)) record
  have included : F ⊆ (G ∪ B) ∪ early := by
    intro j hj
    obtain ⟨jMem, full⟩ := Finset.mem_filter.mp hj
    obtain ⟨first, last⟩ := Finset.mem_Icc.mp jMem
    by_cases h : j ≤ anchor
    · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨first, h⟩)
    · have later := Finset.mem_Ioc.mpr ⟨lt_of_not_ge h, last⟩
      apply Finset.mem_union_left
      by_cases good : EnotsWolleyExceptions.GoodSource support X (W j)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨later, full, good⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨later, full, good⟩)
  have count : F.card ≤ G.card+B.card+anchor :=
    (Finset.card_le_card included).trans
      ((Finset.card_union_le _ _).trans
        (Nat.add_le_add (Finset.card_union_le _ _) (by simp [early])))
  have countReal : (F.card:ℝ) ≤ (G.card:ℝ)+(B.card:ℝ)+(anchor:ℝ) := by exact_mod_cast count
  have DEN : 0 < η*c := mul_pos ηPos cPos
  have thresholdEarly : 8*(anchor:ℝ) ≤ L*(η*c) := (div_le_iff₀ DEN).mp
    ((le_max_right _ _).trans ((le_max_right _ _).trans doubleBig))
  have thresholdLate : 2*d*(p:ℝ) ≤ L*(η*c) := (div_le_iff₀ DEN).mp
    ((le_max_left _ _).trans ((le_max_right _ _).trans doubleBig))
  have lSquare : L^2 ≤ 4*x := by
    have sqrtPos := Real.sqrt_pos_of_pos xPos
    have e := Real.log_le_sub_one_of_pos sqrtPos
    rw [Real.log_sqrt xPos.le] at e
    have hL := Real.log_le_sub_one_of_pos logPos
    change L ≤ Real.log x-1 at hL
    have raw : L ≤ 2*Real.sqrt x := by linarith
    calc
      _ ≤ (2*Real.sqrt x)^2 := pow_le_pow_left₀ LPos.le raw 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt xPos.le]; norm_num
  have earlySmall : (anchor:ℝ) ≤ (η/2)*(c*x/L) := by
    calc
      _ ≤ η*c*L/8 := by linarith only [thresholdEarly]
      _ ≤ η*c*x/(2*L) := by
        apply (le_div_iff₀ (by positivity : 0 < 2*L)).mpr
        have scaled := mul_le_mul_of_nonneg_left lSquare DEN.le
        nlinarith only [scaled]
      _ = _ := by ring
  have Xcast : (X:ℝ) = (p:ℝ)*x := Nat.cast_mul p H
  have Xbig : x ≤ (X:ℝ) := by
    have one : 1 ≤ (p:ℝ) := by exact_mod_cast (primes p pMem).pos
    rw [Xcast]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right one xPos.le
  have logRatio : L ≤ LX :=
    Real.log_le_log logPos (Real.log_le_log xPos Xbig)
  have lateSmall : (B.card:ℝ) ≤ (η/2)*(c*x/L) := by
    have cut : d*(p:ℝ) ≤ η*c*L/2 := by linarith only [thresholdLate]
    calc
      _ ≤ d*(X:ℝ)/LX^2 := upperCount
      _ ≤ d*(X:ℝ)/L^2 := div_le_div_of_nonneg_left
        (by positivity) (by positivity) (pow_le_pow_left₀ LPos.le logRatio 2)
      _ = (d*(p:ℝ))*x/L^2 := by rw [Xcast]; ring
      _ ≤ (η*c*L/2)*x/L^2 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right cut xPos.le) (by positivity)
      _ = _ := by field_simp [LPos.ne']
  have budget : (B.card:ℝ)+(anchor:ℝ) ≤ η*(F.card:ℝ) := by
    calc
      _ ≤ (η/2)*(c*x/L)+(η/2)*(c*x/L) := add_le_add lateSmall earlySmall
      _ = η*(c*x/L) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left lowerCount ηPos.le
  change (1-η)*(F.card:ℝ) ≤ (G.card:ℝ)
  linarith only [countReal, budget]

end EnotsWolleyPrimeRuns

#print axioms EnotsWolleyPrimeRuns.base_coverage_of_finite_entries
#print axioms EnotsWolleyPrimeRuns.omitted_support_eventually_blocked
#print axioms EnotsWolleyPrimeRuns.episode_start_is_full
#print axioms EnotsWolleyPrimeRuns.count_proper_le_full_after_free


#print axioms EnotsWolleyPrimeRuns.near_height_proper_replacement

#print axioms EnotsWolleyPrimeRuns.full_value_bound_after_free
#print axioms EnotsWolleyPrimeRuns.proper_values_unbounded_of_late_entries
#print axioms EnotsWolleyPrimeRuns.proper_records_arbitrarily_late

#print axioms EnotsWolleyPrimeRuns.proper_neighborhood
#print axioms EnotsWolleyPrimeRuns.smaller_proper_products_occur

#print axioms EnotsWolleyPrimeRuns.bounded_after_large_debut

#print axioms EnotsWolleyPrimeRuns.prime_debut_unique
#print axioms EnotsWolleyPrimeRuns.smaller_prime_seen_before_debut
#print axioms EnotsWolleyPrimeRuns.prefix_below_unseen_prime_square

#print axioms EnotsWolleyPrimeRuns.prime_frontier_count

#print axioms EnotsWolleyPrimeRuns.prefix_polynomial_in_multiple_bound
#print axioms EnotsWolleyPrimeRuns.prefix_polynomial_at_proper_record

#print axioms EnotsWolleyPrimeRuns.cofactor_count_le_full_plus_anchor_at_proper

#print axioms EnotsWolleyPrimeRuns.density_lower_bound_for_full_count

#print axioms EnotsWolleyPrimeRuns.prime_exchange_is_historical

#print axioms EnotsWolleyPrimeRuns.prime_exchange_from_removed_prime
#print axioms EnotsWolleyPrimeRuns.full_population_lower_at_proper_records
#print axioms EnotsWolleyPrimeRuns.exceptional_late_full_count_at_proper_records
#print axioms EnotsWolleyPrimeRuns.good_source_population_at_proper_records
