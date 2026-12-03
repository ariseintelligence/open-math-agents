import OMAReductions.R_oeis_a254680_R1

namespace A254680Certificate
open OMA.S_oeis_a254680

private def tri (x : ℕ) : ℕ := x * (x + 1) / 2
private def sq (y : ℕ) : ℕ := (2 * y) ^ 2
private def pent (z : ℕ) : ℕ := z * (3 * z + 1) / 2

private def rest (m x z : ℕ) : ℕ := m - (tri x + pent z)

private def recover (m x z : ℕ) : ℕ := Nat.sqrt (rest m x z / 4)

private def countPairs (m : ℕ) : ℕ :=
  (((Finset.range ((2 * m).sqrt + 1)) ×ˢ (Finset.range (m.sqrt + 1))).filter
    (fun (x, z) => tri x + pent z ≤ m ∧ sq (recover m x z) = rest m x z)).card

private theorem recover_exact {m x y z : ℕ} (h : tri x + sq y + pent z = m) :
    recover m x z = y := by
  have hrest : rest m x z = sq y := by unfold rest; omega
  have hdiv : sq y = 4 * y ^ 2 := by unfold sq; ring
  simp [recover, hrest, hdiv]

private theorem exact_count (m : ℕ) : r m = countPairs m := by
  unfold r countPairs
  apply Finset.card_nbij' (fun (x, _, z) => (x, z))
    (fun (x, z) => (x, recover m x z, z))
  · rintro ⟨x, y, z⟩ hy
    have h := (Finset.mem_filter.mp hy).2
    change tri x + sq y + pent z = m at h
    have htri : x ^ 2 ≤ 2 * tri x := by
      unfold tri
      have hx : x * x + x = x * (x + 1) := by ring
      have hxx : x ^ 2 = x * x := by ring
      by_cases h0 : x = 0
      · simp [h0]
      · omega
    have hpent : z ^ 2 ≤ pent z := by
      unfold pent
      have hz : 2 * z ^ 2 + z ^ 2 + z = z * (3 * z + 1) := by ring
      by_cases h0 : z = 0
      · simp [h0]
      · have hz1 : 1 ≤ z := by omega
        omega
    change (x, z) ∈ _
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩,
      by omega, ?_⟩
    · exact Nat.lt_succ_of_le (Nat.le_sqrt'.2 (show x ^ 2 ≤ 2 * m by omega))
    · exact Nat.lt_succ_of_le (Nat.le_sqrt'.2 (show z ^ 2 ≤ m by omega))
    · rw [recover_exact h]
      unfold rest
      omega
  · rintro ⟨x, z⟩ hx
    obtain ⟨hle, heq⟩ := (Finset.mem_filter.mp hx).2
    have htotal : tri x + sq (recover m x z) + pent z = m := by unfold rest at heq; omega
    have hx0 : x ≤ tri x := by
      by_cases h : x = 0
      · simp [h, tri]
      · unfold tri
        have hx : 2 * x ≤ x * (x + 1) := by
          simpa only [Nat.mul_comm x 2] using Nat.mul_le_mul_left x (show 2 ≤ x + 1 by omega)
        omega
    have hy0 : recover m x z ≤ sq (recover m x z) := by
      unfold sq
      generalize recover m x z = y
      by_cases h : y = 0
      · simp [h]
      · have hy : y ≤ y ^ 2 := by simpa [pow_two] using Nat.mul_le_mul_left y (show 1 ≤ y by omega)
        nlinarith
    have hz0 : z ≤ pent z := by
      by_cases h : z = 0
      · simp [h, pent]
      · unfold pent
        have hz : 2 * z ≤ z * (3 * z + 1) := by
          simpa only [Nat.mul_comm z 2] using Nat.mul_le_mul_left z (show 2 ≤ 3 * z + 1 by omega)
        omega
    change (x, recover m x z, z) ∈ _
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (show x < m + 1 by omega),
        Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (show recover m x z < m + 1 by omega),
            Finset.mem_range.mpr (show z < m + 1 by omega)⟩⟩, htotal⟩
  · rintro ⟨x, y, z⟩ hy
    have h := (Finset.mem_filter.mp hy).2
    change tri x + sq y + pent z = m at h
    simp [recover_exact h]
  · rintro ⟨x, z⟩ _
    rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_1 : countPairs 1 = 1 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_2 : countPairs 3 = 2 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_3 : countPairs 7 = 3 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_4 : countPairs 17 = 4 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_5 : countPairs 21 = 5 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_6 : countPairs 51 = 6 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_7 : countPairs 66 = 7 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_8 : countPairs 72 = 8 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_9 : countPairs 157 = 9 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_10 : countPairs 147 = 10 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_11 : countPairs 121 = 11 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_12 : countPairs 136 = 12 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_13 : countPairs 246 = 13 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_14 : countPairs 297 = 14 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_15 : countPairs 332 = 15 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_16 : countPairs 367 = 16 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_17 : countPairs 402 = 17 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_18 : countPairs 506 = 18 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_19 : countPairs 547 = 19 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_20 : countPairs 577 = 20 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_21 : countPairs 677 = 21 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_22 : countPairs 796 = 22 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_23 : countPairs 892 = 23 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_24 : countPairs 731 = 24 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_25 : countPairs 926 = 25 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_26 : countPairs 1216 = 26 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_27 : countPairs 1116 = 27 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_28 : countPairs 976 = 28 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_29 : countPairs 1181 = 29 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_30 : countPairs 1402 = 30 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_31 : countPairs 1556 = 31 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_32 : countPairs 1416 = 32 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_33 : countPairs 1507 = 33 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_34 : countPairs 1496 = 34 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_35 : countPairs 2287 = 35 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_36 : countPairs 1622 = 36 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_37 : countPairs 1977 = 37 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_38 : countPairs 2112 = 38 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_39 : countPairs 1942 = 39 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_40 : countPairs 2131 = 40 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_41 : countPairs 2017 = 41 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_42 : countPairs 2882 = 42 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_43 : countPairs 2767 = 43 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_44 : countPairs 2501 = 44 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_45 : countPairs 3162 = 45 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_46 : countPairs 3671 = 46 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_47 : countPairs 3097 = 47 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_48 : countPairs 3187 = 48 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_49 : countPairs 3047 = 49 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_50 : countPairs 3762 = 50 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_51 : countPairs 3867 = 51 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_52 : countPairs 2952 = 52 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_53 : countPairs 4356 = 53 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_54 : countPairs 4111 = 54 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_55 : countPairs 4826 = 55 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_56 : countPairs 5112 = 56 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_57 : countPairs 5211 = 57 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_58 : countPairs 4811 = 58 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_59 : countPairs 4686 = 59 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_60 : countPairs 5461 = 60 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_61 : countPairs 4917 = 61 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_62 : countPairs 5596 = 62 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_63 : countPairs 5406 = 63 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_64 : countPairs 5372 = 64 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_65 : countPairs 6256 = 65 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_66 : countPairs 5346 = 66 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_67 : countPairs 6267 = 67 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_68 : countPairs 5882 = 68 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_69 : countPairs 5176 = 69 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_70 : countPairs 7166 = 70 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_71 : countPairs 7572 = 71 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_72 : countPairs 8657 = 72 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_73 : countPairs 7607 = 73 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_74 : countPairs 8146 = 74 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_75 : countPairs 8137 = 75 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_76 : countPairs 9207 = 76 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_77 : countPairs 6802 = 77 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_78 : countPairs 8976 = 78 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_79 : countPairs 8881 = 79 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_80 : countPairs 9431 = 80 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_81 : countPairs 8916 = 81 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_82 : countPairs 8661 = 82 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_83 : countPairs 9046 = 83 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_84 : countPairs 9257 = 84 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_85 : countPairs 9376 = 85 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_86 : countPairs 10307 = 86 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_87 : countPairs 10652 = 87 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_88 : countPairs 10432 = 88 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_89 : countPairs 10806 = 89 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_90 : countPairs 11686 = 90 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_91 : countPairs 10377 = 91 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_92 : countPairs 10986 = 92 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_93 : countPairs 13116 = 93 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_94 : countPairs 12427 = 94 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_95 : countPairs 13492 = 95 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_96 : countPairs 14212 = 96 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_97 : countPairs 12941 = 97 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_98 : countPairs 13162 = 98 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_99 : countPairs 15122 = 99 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem count_100 : countPairs 15676 = 100 := by
  decide +kernel

theorem finite_range (n : ℕ) (hmax : n ≤ 100) (hpos : 0 < n) :
    ∃ m : ℕ, 0 < m ∧ r m = n := by
  interval_cases n
  · exact ⟨1, by decide, (exact_count _).trans count_1⟩
  · exact ⟨3, by decide, (exact_count _).trans count_2⟩
  · exact ⟨7, by decide, (exact_count _).trans count_3⟩
  · exact ⟨17, by decide, (exact_count _).trans count_4⟩
  · exact ⟨21, by decide, (exact_count _).trans count_5⟩
  · exact ⟨51, by decide, (exact_count _).trans count_6⟩
  · exact ⟨66, by decide, (exact_count _).trans count_7⟩
  · exact ⟨72, by decide, (exact_count _).trans count_8⟩
  · exact ⟨157, by decide, (exact_count _).trans count_9⟩
  · exact ⟨147, by decide, (exact_count _).trans count_10⟩
  · exact ⟨121, by decide, (exact_count _).trans count_11⟩
  · exact ⟨136, by decide, (exact_count _).trans count_12⟩
  · exact ⟨246, by decide, (exact_count _).trans count_13⟩
  · exact ⟨297, by decide, (exact_count _).trans count_14⟩
  · exact ⟨332, by decide, (exact_count _).trans count_15⟩
  · exact ⟨367, by decide, (exact_count _).trans count_16⟩
  · exact ⟨402, by decide, (exact_count _).trans count_17⟩
  · exact ⟨506, by decide, (exact_count _).trans count_18⟩
  · exact ⟨547, by decide, (exact_count _).trans count_19⟩
  · exact ⟨577, by decide, (exact_count _).trans count_20⟩
  · exact ⟨677, by decide, (exact_count _).trans count_21⟩
  · exact ⟨796, by decide, (exact_count _).trans count_22⟩
  · exact ⟨892, by decide, (exact_count _).trans count_23⟩
  · exact ⟨731, by decide, (exact_count _).trans count_24⟩
  · exact ⟨926, by decide, (exact_count _).trans count_25⟩
  · exact ⟨1216, by decide, (exact_count _).trans count_26⟩
  · exact ⟨1116, by decide, (exact_count _).trans count_27⟩
  · exact ⟨976, by decide, (exact_count _).trans count_28⟩
  · exact ⟨1181, by decide, (exact_count _).trans count_29⟩
  · exact ⟨1402, by decide, (exact_count _).trans count_30⟩
  · exact ⟨1556, by decide, (exact_count _).trans count_31⟩
  · exact ⟨1416, by decide, (exact_count _).trans count_32⟩
  · exact ⟨1507, by decide, (exact_count _).trans count_33⟩
  · exact ⟨1496, by decide, (exact_count _).trans count_34⟩
  · exact ⟨2287, by decide, (exact_count _).trans count_35⟩
  · exact ⟨1622, by decide, (exact_count _).trans count_36⟩
  · exact ⟨1977, by decide, (exact_count _).trans count_37⟩
  · exact ⟨2112, by decide, (exact_count _).trans count_38⟩
  · exact ⟨1942, by decide, (exact_count _).trans count_39⟩
  · exact ⟨2131, by decide, (exact_count _).trans count_40⟩
  · exact ⟨2017, by decide, (exact_count _).trans count_41⟩
  · exact ⟨2882, by decide, (exact_count _).trans count_42⟩
  · exact ⟨2767, by decide, (exact_count _).trans count_43⟩
  · exact ⟨2501, by decide, (exact_count _).trans count_44⟩
  · exact ⟨3162, by decide, (exact_count _).trans count_45⟩
  · exact ⟨3671, by decide, (exact_count _).trans count_46⟩
  · exact ⟨3097, by decide, (exact_count _).trans count_47⟩
  · exact ⟨3187, by decide, (exact_count _).trans count_48⟩
  · exact ⟨3047, by decide, (exact_count _).trans count_49⟩
  · exact ⟨3762, by decide, (exact_count _).trans count_50⟩
  · exact ⟨3867, by decide, (exact_count _).trans count_51⟩
  · exact ⟨2952, by decide, (exact_count _).trans count_52⟩
  · exact ⟨4356, by decide, (exact_count _).trans count_53⟩
  · exact ⟨4111, by decide, (exact_count _).trans count_54⟩
  · exact ⟨4826, by decide, (exact_count _).trans count_55⟩
  · exact ⟨5112, by decide, (exact_count _).trans count_56⟩
  · exact ⟨5211, by decide, (exact_count _).trans count_57⟩
  · exact ⟨4811, by decide, (exact_count _).trans count_58⟩
  · exact ⟨4686, by decide, (exact_count _).trans count_59⟩
  · exact ⟨5461, by decide, (exact_count _).trans count_60⟩
  · exact ⟨4917, by decide, (exact_count _).trans count_61⟩
  · exact ⟨5596, by decide, (exact_count _).trans count_62⟩
  · exact ⟨5406, by decide, (exact_count _).trans count_63⟩
  · exact ⟨5372, by decide, (exact_count _).trans count_64⟩
  · exact ⟨6256, by decide, (exact_count _).trans count_65⟩
  · exact ⟨5346, by decide, (exact_count _).trans count_66⟩
  · exact ⟨6267, by decide, (exact_count _).trans count_67⟩
  · exact ⟨5882, by decide, (exact_count _).trans count_68⟩
  · exact ⟨5176, by decide, (exact_count _).trans count_69⟩
  · exact ⟨7166, by decide, (exact_count _).trans count_70⟩
  · exact ⟨7572, by decide, (exact_count _).trans count_71⟩
  · exact ⟨8657, by decide, (exact_count _).trans count_72⟩
  · exact ⟨7607, by decide, (exact_count _).trans count_73⟩
  · exact ⟨8146, by decide, (exact_count _).trans count_74⟩
  · exact ⟨8137, by decide, (exact_count _).trans count_75⟩
  · exact ⟨9207, by decide, (exact_count _).trans count_76⟩
  · exact ⟨6802, by decide, (exact_count _).trans count_77⟩
  · exact ⟨8976, by decide, (exact_count _).trans count_78⟩
  · exact ⟨8881, by decide, (exact_count _).trans count_79⟩
  · exact ⟨9431, by decide, (exact_count _).trans count_80⟩
  · exact ⟨8916, by decide, (exact_count _).trans count_81⟩
  · exact ⟨8661, by decide, (exact_count _).trans count_82⟩
  · exact ⟨9046, by decide, (exact_count _).trans count_83⟩
  · exact ⟨9257, by decide, (exact_count _).trans count_84⟩
  · exact ⟨9376, by decide, (exact_count _).trans count_85⟩
  · exact ⟨10307, by decide, (exact_count _).trans count_86⟩
  · exact ⟨10652, by decide, (exact_count _).trans count_87⟩
  · exact ⟨10432, by decide, (exact_count _).trans count_88⟩
  · exact ⟨10806, by decide, (exact_count _).trans count_89⟩
  · exact ⟨11686, by decide, (exact_count _).trans count_90⟩
  · exact ⟨10377, by decide, (exact_count _).trans count_91⟩
  · exact ⟨10986, by decide, (exact_count _).trans count_92⟩
  · exact ⟨13116, by decide, (exact_count _).trans count_93⟩
  · exact ⟨12427, by decide, (exact_count _).trans count_94⟩
  · exact ⟨13492, by decide, (exact_count _).trans count_95⟩
  · exact ⟨14212, by decide, (exact_count _).trans count_96⟩
  · exact ⟨12941, by decide, (exact_count _).trans count_97⟩
  · exact ⟨13162, by decide, (exact_count _).trans count_98⟩
  · exact ⟨15122, by decide, (exact_count _).trans count_99⟩
  · exact ⟨15676, by decide, (exact_count _).trans count_100⟩

end A254680Certificate

theorem OMA.solution : OMA.R_oeis_a254680_R1.H1 := fun n hn hp =>
  A254680Certificate.finite_range n hn hp

