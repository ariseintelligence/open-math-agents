import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Maximum strength of spherical designs in four dimensions

Source: https://oeis.org/A076869 (N. J. A. Sloane).
The table lists the proposed maximum strength for each number of points from 1 to 42.
A design consists of distinct points of the unit sphere in four-dimensional Euclidean
space with equal weights. The average of every polynomial of total degree at most the
strength must equal its normalized surface average.
-/

namespace OMA.S_oeis_a076869

open MeasureTheory

abbrev Ambient := EuclideanSpace ℝ (Fin 4)
abbrev Sphere := ↥(Metric.sphere (0 : Ambient) 1)

noncomputable def surface : Measure Sphere :=
  (volume : Measure Ambient).toSphere

def IsDesign (s : Finset Sphere) (t : ℕ) : Prop :=
  ∀ p : MvPolynomial (Fin 4) ℝ, p.totalDegree ≤ t →
    (∑ x ∈ s, p.eval (fun j => (x : Ambient) j)) / s.card =
      (∫ x : Sphere, p.eval (fun j => (x : Ambient) j) ∂surface) /
        (surface Set.univ).toReal

def proposedStrengths : List ℕ :=
  [0, 1, 1, 1, 2, 2, 2, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4,
    4, 4, 5, 4, 4, 4, 5, 4, 5, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6]

theorem main : ∀ i : Fin proposedStrengths.length,
    IsGreatest {t : ℕ | ∃ s : Finset Sphere, s.card = i.val + 1 ∧ IsDesign s t}
      (proposedStrengths.get i) := by
  sorry

end OMA.S_oeis_a076869
