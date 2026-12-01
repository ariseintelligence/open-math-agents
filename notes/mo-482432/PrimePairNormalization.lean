import ProfileTransport

namespace NonorthogonalSums

/-- A single unit modulo the product can normalize one nonzero value
from each of the two primary components. -/
theorem normalize_prime_pair_values {p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (cop : p.Coprime r) (x y : ZMod (p*r))
    (hx : x ≠ 0) (hxP : p • x = 0) (hy : y ≠ 0) (hyR : r • y = 0) :
    ∃ u : (ZMod (p*r))ˣ, (u : ZMod (p*r)) * x = (r : ZMod (p*r)) ∧
      (u : ZMod (p*r)) * y = (p : ZMod (p*r)) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact r.Prime := ⟨hr⟩
  let C := ZMod.chineseRemainder cop
  have rNe : (r : ZMod p) ≠ 0 := ((ZMod.isUnit_iff_coprime r p).mpr cop.symm).ne_zero
  have pNe : (p : ZMod r) ≠ 0 := ((ZMod.isUnit_iff_coprime p r).mpr cop).ne_zero
  have hxP' : p • C x = 0 := by
    simpa only [map_nsmul,map_zero] using congrArg C hxP
  have hyR' : r • C y = 0 := by
    simpa only [map_nsmul,map_zero] using congrArg C hyR
  have hx₂ : (C x).2 = 0 := by
    have h : p • (C x).2 = 0 := congrArg (fun z : ZMod p × ZMod r => z.2) hxP'
    rw [nsmul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left pNe
  have hy₁ : (C y).1 = 0 := by
    have h : r • (C y).1 = 0 := congrArg (fun z : ZMod p × ZMod r => z.1) hyR'
    rw [nsmul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left rNe
  have hx₁ : (C x).1 ≠ 0 := by
    intro h
    exact hx (C.injective ((Prod.ext h hx₂).trans (map_zero C).symm))
  have hy₂ : (C y).2 ≠ 0 := by
    intro h
    exact hy (C.injective ((Prod.ext hy₁ h).trans (map_zero C).symm))
  let a : ZMod p × ZMod r := ((r : ZMod p) / (C x).1,(p : ZMod r) / (C y).2)
  have hUnit : IsUnit a := Prod.isUnit_iff.mpr
    ⟨isUnit_iff_ne_zero.mpr (div_ne_zero rNe hx₁),
      isUnit_iff_ne_zero.mpr (div_ne_zero pNe hy₂)⟩
  obtain ⟨u,hu⟩ := hUnit.map C.symm.toMonoidHom
  change (u : ZMod (p*r)) = C.symm a at hu
  refine ⟨u,?_,?_⟩
  · apply C.injective
    rw [hu,map_mul,C.apply_symm_apply,map_natCast]
    apply Prod.ext
    · change ((r : ZMod p) / (C x).1) * (C x).1 = (r : ZMod p)
      exact div_mul_cancel₀ _ hx₁
    · change a.2 * (C x).2 = (r : ZMod r)
      simp [hx₂]
  · apply C.injective
    rw [hu,map_mul,C.apply_symm_apply,map_natCast]
    apply Prod.ext
    · change a.1 * (C y).1 = (p : ZMod p)
      simp [hy₁]
    · change ((p : ZMod r) / (C y).2) * (C y).2 = (p : ZMod r)
      exact div_mul_cancel₀ _ hy₂

end NonorthogonalSums

#print axioms NonorthogonalSums.normalize_prime_pair_values