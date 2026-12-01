import Mathlib

namespace NonorthogonalSums

/-- A unit pairing gives unique coordinates along the selected directions.
Subtracting these two components leaves a point orthogonal to both. -/
theorem unit_plane_coordinates {R G : Type*} [CommRing R] [AddCommGroup G]
    [Module R G] (B : G →ₗ[R] G →ₗ[R] R) (alt : ∀ x, B x x = 0)
    (q₁ q₂ : G) (c : Rˣ) (hc : B q₁ q₂ = (c : R)) (x : G) :
    ∃! y : R × R,
      B (x - (y.1 • q₁ + y.2 • q₂)) q₁ = 0 ∧
        B (x - (y.1 • q₁ + y.2 • q₂)) q₂ = 0 := by
  have skew : B q₂ q₁ = -(c : R) := by
    have h := alt (q₂ + q₁)
    simp only [map_add, LinearMap.add_apply, alt, zero_add, add_zero, hc] at h
    exact eq_neg_of_add_eq_zero_right h
  have inv : (↑(c⁻¹) : R) * (c : R) = 1 := by simp
  have hfirst (a b : R) :
      B (x - (a • q₁ + b • q₂)) q₁ = B x q₁ + b * (c : R) := by
    simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul, alt, skew, mul_zero, zero_add, mul_neg, sub_neg_eq_add]
  have hsecond (a b : R) :
      B (x - (a • q₁ + b • q₂)) q₂ = B x q₂ - a * (c : R) := by
    simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul, alt, hc, mul_zero, add_zero]
  refine ⟨((↑(c⁻¹) : R) * B x q₂, -(↑(c⁻¹) : R) * B x q₁), ?_, ?_⟩
  · constructor
    · rw [hfirst]
      rw [neg_mul, neg_mul, mul_right_comm (↑(c⁻¹) : R), inv, one_mul, add_neg_cancel]
    · rw [hsecond, mul_right_comm (↑(c⁻¹) : R), inv, one_mul, sub_self]
  · rintro ⟨a,b⟩ ⟨h₁,h₂⟩
    have ha : a * (c : R) = B x q₂ := (sub_eq_zero.mp ((hsecond a b).symm ▸ h₂)).symm
    have hb : b * (c : R) = -(B x q₁) := eq_neg_of_add_eq_zero_right ((hfirst a b).symm ▸ h₁)
    apply Prod.ext
    · change a = (↑(c⁻¹) : R) * B x q₂
      rw [← ha, mul_left_comm, inv, mul_one]
    · change b = -(↑(c⁻¹) : R) * B x q₁
      rw [neg_mul, ← mul_neg, ← hb, mul_left_comm, inv, mul_one]

end NonorthogonalSums

#print axioms NonorthogonalSums.unit_plane_coordinates
