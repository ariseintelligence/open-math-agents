# Enots–Wolley permutation

`FullPermutation.lean` proves the exact A338059 statement in the catalogue. The argument for surjectivity formalizes Nathan Myles Nichols's [Surjectivity of the Enots–Wolley Sequence](https://arxiv.org/abs/2609.18054v5). The two catalogue reductions supply the final recurrence and permutation steps.

The proof was checked with Lean `v4.33.1` and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. The axiom report for `full_A338059` contains `propext`, `Classical.choice`, and `Quot.sound`.

## Reproducing the check

Build `PrimeNumberTheoremAnd.Consequences` from [PrimeNumberTheoremAnd v4.33.1](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/55270df807213fc3584523d09e0311d7dc073ff5) and add its build library and dependency build libraries to Lean's search path. The package's `lake env` exposes the required paths.

Prepare the catalogue modules below from this checkout using the same filename mapping as `tools/check.sh`.

| Source file | Lean module |
| --- | --- |
| `statements/oeis-a338059.lean` | `OMAStatements.S_oeis_a338059` |
| `reductions/oeis-a338059.R1.lean` | `OMAReductions.R_oeis_a338059_R1` |
| `reductions/oeis-a338059.R1.H2.R1.lean` | `OMAReductions.R_oeis_a338059_R1_H2_R1` |

Add this directory to the search path and compile the modules below in order, producing an `.olean` for each dependency. Run Lean on `FullPermutation.lean` to check the original statement and print its axiom report.

```text
EnotsInjectivity
CofactorCount
ExchangeBounds
PrimeReciprocalBound
ModulusDensity
PrimeExchange
BernoulliFourthMoment
PrimeExceptions
ExceptionAsymptotics
CoverageBridge
PrimeWindowEstimates
ExchangeWeightArithmetic
WeightedExchangeGraph
RecordExchange
WeightedCompletion
PrimeTheoremAudit
FullPermutation
```
