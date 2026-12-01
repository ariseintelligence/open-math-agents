import Mathlib

namespace EnotsWolleyExceptions

open scoped BigOperators

private theorem inverse_square_tail_le {Y X : ℕ} (Ypos : 0 < Y) :
    (∑ r ∈ Finset.Ioc Y X, (1:ℝ)/(r:ℝ)^2) ≤ 1/(Y:ℝ) := by
  by_cases bound : Y ≤ X
  · have telescopes : (∑ r ∈ Finset.Ioc Y X, (1:ℝ)/(r:ℝ)^2) ≤ 1/(Y:ℝ)-1/(X:ℝ) := by
      induction X, bound using Nat.le_induction with
      | base => simp
      | succ X hx ih =>
        have split : Finset.Ioc Y (X+1) = insert (X+1) (Finset.Ioc Y X) := by
          ext r
          simp only [Finset.mem_Ioc, Finset.mem_insert]
          omega
        have notMem : X+1 ∉ Finset.Ioc Y X := fun h => by have := (Finset.mem_Ioc.mp h).2; omega
        have xPos : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
        have sPos : 0 < ((X+1:ℕ):ℝ) := by positivity
        have order : (X:ℝ) ≤ ((X+1:ℕ):ℝ) := by exact_mod_cast Nat.le_succ X
        have gap : (1:ℝ)/(((X+1:ℕ):ℝ)^2) ≤ 1/(X:ℝ)-1/((X+1:ℕ):ℝ) := by
          calc
            _ ≤ 1/((X:ℝ)*((X+1:ℕ):ℝ)) :=
              div_le_div_of_nonneg_left (by norm_num) (mul_pos xPos sPos)
                (by rw [pow_two]; exact mul_le_mul_of_nonneg_right order sPos.le)
            _ = _ := by field_simp [xPos.ne', sPos.ne']; push_cast; ring
        rw [split, Finset.sum_insert notMem]
        linarith
    have nonneg : 0 ≤ (1:ℝ)/(X:ℝ) := by positivity
    linarith
  · have empty : Finset.Ioc Y X = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro r hr
      obtain ⟨lo, hi⟩ := Finset.mem_Ioc.mp hr
      omega
    rw [empty, Finset.sum_empty]
    positivity

open Classical in
/-- Among the first X positive integers, a square divisor with base above Y occurs at most X/Y times. -/
theorem repeated_large_square_count_le (X : ℕ) {Y : ℕ} (Ypos : 0 < Y) :
    (((Finset.range X).filter fun k => ∃ r : ℕ, Y < r ∧ r^2 ∣ k+1).card:ℝ) ≤
      (X:ℝ)/(Y:ℝ) := by
  let bad := (Finset.range X).filter fun k => ∃ r : ℕ, Y < r ∧ r^2 ∣ k+1
  let hit (r : ℕ) := (Finset.range X).filter fun k => r^2 ∣ k+1
  have included : bad ⊆ (Finset.Ioc Y X).biUnion hit := by
    intro k hk
    obtain ⟨kMem, r, rLarge, rDiv⟩ := Finset.mem_filter.mp hk
    have rPos : 0 < r := by omega
    have rSq : r ≤ r^2 := by simpa only [pow_two, Nat.mul_one] using Nat.mul_le_mul_left r rPos
    have upper := rSq.trans (Nat.le_of_dvd (show 0 < k+1 by omega) rDiv)
    have kLe := Nat.succ_le_of_lt (Finset.mem_range.mp kMem)
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_Ioc.mpr ⟨rLarge, upper.trans kLe⟩,
      Finset.mem_filter.mpr ⟨kMem, rDiv⟩⟩
  have natCount : bad.card ≤ ∑ r ∈ Finset.Ioc Y X, (hit r).card :=
    (Finset.card_le_card included).trans Finset.card_biUnion_le
  change (bad.card:ℝ) ≤ _
  calc
    _ ≤ ∑ r ∈ Finset.Ioc Y X, ((hit r).card:ℝ) := by exact_mod_cast natCount
    _ ≤ ∑ r ∈ Finset.Ioc Y X, (X:ℝ)/(r:ℝ)^2 := by
      apply Finset.sum_le_sum
      intro r hr
      have rPos : 0 < (r:ℝ) := by exact_mod_cast ((Finset.mem_Ioc.mp hr).1.pos)
      unfold hit
      rw [Nat.card_multiples]
      apply (le_div_iff₀ (by positivity : 0 < (r:ℝ)^2)).mpr
      exact_mod_cast Nat.div_mul_le_self X (r^2)
    _ = (X:ℝ)*(∑ r ∈ Finset.Ioc Y X, (1:ℝ)/(r:ℝ)^2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      ring
    _ ≤ (X:ℝ)*(1/(Y:ℝ)) := mul_le_mul_of_nonneg_left (inverse_square_tail_le Ypos) (by positivity)
    _ = _ := by ring

open Classical in
/-- A fourth-moment sum bounds the number of values below a specified cutoff. -/
theorem fourth_moment_controls_low_count {items : Finset ℕ} {f : ℕ → ℝ} {cut mean : ℝ}
    (h : cut ≤ mean) :
    (((items.filter fun k => f k ≤ cut).card:ℝ))*(mean-cut)^4 ≤
      ∑ k ∈ items, (f k-mean)^4 := by
  let low := items.filter fun k => f k ≤ cut
  have subset : low ⊆ items := Finset.filter_subset _ _
  change (low.card:ℝ)*(mean-cut)^4 ≤ _
  calc
    _ = ∑ _ ∈ low, (mean-cut)^4 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ low, (f k-mean)^4 := by
      apply Finset.sum_le_sum
      intro k hk
      have bound : f k ≤ cut := (Finset.mem_filter.mp hk).2
      have le : mean-cut ≤ mean-f k := by linarith
      calc
        _ ≤ (mean-f k)^4 := pow_le_pow_left₀ (sub_nonneg.mpr h) le _
        _ = _ := by ring
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg subset (fun _ _ _ => by positivity)

end EnotsWolleyExceptions

#print axioms EnotsWolleyExceptions.repeated_large_square_count_le
#print axioms EnotsWolleyExceptions.fourth_moment_controls_low_count
