import WeightedCompletion
import PrimeTheoremAudit

/-- The full pinned A338059 statement, with the prime number theorem discharged. -/
theorem full_A338059 : type_of% @OMA.S_oeis_a338059.main :=
  EnotsWolleyPrimeRuns.full_A338059_of_prime_number_theorem enots_theta_pnt

#print axioms full_A338059
