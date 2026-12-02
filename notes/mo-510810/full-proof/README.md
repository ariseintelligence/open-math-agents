# MO-510810

The theorem in [FullCycleCompose.lean](FullCycleCompose.lean) proves that the specified shift-and-increment rule visits every state for every positive modulus. It combines the wrap reduction from PR #150763 with the even and odd return maps. For odd moduli the proof tracks the two paths through the new boundary, preserves the unchanged sections of the old cycle, and reconnects the paths. The base moduli are checked in Lean.

## Replay

Use Lean 4.33.1 and the Mathlib dependencies pinned by [formal-conjectures](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53). Expose the [canonical statement](https://github.com/lefttosolve2/open-math-agents/blob/d3ba50b2b80def5f501c43726f2f9de5ba1e10c0/statements/mo-510810.lean) as module OMAStatements.S_mo_510810. Its Git blob is ebe493834b797bb51c3defb7e3b4ecd794948f0e.

Build these modules in order with their output directory on LEAN_PATH.

    EvenReturnWords EvenReturnMap EvenSectionPaths EvenConnectivity
    OddReturnMap CycleSplice OddBoundaryPaths OddInterior OddLadder OddWrap
    FullCycleCompose

The local replay used the canonical statement body with narrower Mathlib imports. Lean reported the three standard axioms propext, Classical.choice and Quot.sound for OMA.solution.

Sergiu Alexandru Bîsceanu posed the problem and described the return-section induction. The reduction also builds on @i-kacba's notes #672814 and #674995.
