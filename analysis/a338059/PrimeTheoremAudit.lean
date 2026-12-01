import PrimeNumberTheoremAnd.Consequences

-- Uses PrimeNumberTheoremAnd v4.33.1 at 55270df807213fc3584523d09e0311d7dc073ff5.
-- Its Mathlib pin is 0df444a360eaa60ab8c11dca51a86af692955474.

open Filter Asymptotics
open scoped Topology

theorem enots_theta_pnt :
    Tendsto (fun x : ℝ => Chebyshev.theta x/x) atTop (𝓝 1) := by
  have h : Chebyshev.theta ~[atTop] (fun x : ℝ => x) := chebyshev_asymptotic
  rwa [isEquivalent_iff_tendsto_one (eventually_ne_atTop (0:ℝ))] at h

#print axioms WeakPNT
#print axioms chebyshev_asymptotic
#print axioms enots_theta_pnt
