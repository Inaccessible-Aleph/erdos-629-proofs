# Formal Proofs for Erdős Problem 629 (Palomar-ready Lean 4)

Standalone, sorry-free Lean 4 (`module` system) formalizations for
[Erdős Problem 629](https://www.erdosproblems.com/629), structured as Palomar Challenge/Solution
pairs depending only on canonical Mathlib (`v4.36.0`), with definitions copied verbatim from
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Coloring/List.lean` and
`FormalConjectures/ErdosProblems/629.lean` (`e1528c85e79cbeb98f16943eeef9079c068c79e7`).

## Entries

1. **Hanson–MacGillivray–Toft recursion (`Erdos629.erdos_629.variants.hmt_recursion`)**:
   - Challenge: `Erdos629Proofs/HMTRecursion/Challenge.lean`
   - Solution: `Erdos629Proofs/HMTRecursion/Solution.lean`
   - Comparator config: `Erdos629Proofs/HMTRecursion/comparator.json`
   - Metadata: `Erdos629Proofs/HMTRecursion/formalization.yaml`
   - Statement: `∀ (k : ℕ), 2 ≤ k → Erdos629.n k ≤ k * Erdos629.n (k - 2) + 2 ^ k`
     (Hanson–MacGillivray–Toft, 1996; with boundary convention `n(0) = 1`).

## Build & Verify

```bash
lake exe cache get
lake --wfail build
```

All proved theorems depend only on `[propext, Classical.choice, Quot.sound]`.

## License

Apache-2.0
