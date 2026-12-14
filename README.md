# No least class of operations for reversible entanglement manipulation

Yu-Xuan Zhang, [No least class of operations for reversible entanglement manipulation](https://doi.org/10.5281/zenodo.25183300).

[Proof map](ProofMap.md)

## Theorem 1: Reversible classes and the inclusion order

The Lean formalization proves Theorem 1 of the note. For every `0 ≤ t < 1`, the class of deterministic asymptotic protocols associated with `(1 − t) E_sq + t R^∞` contains LOCC sequences, has the closure properties stated in the note, and is uniformly asymptotically non-entangling in trace distance with arbitrary finite local spectators. Its optimal conversion rates are the ratios of this measure. Every common subclass of the classes at `t = 0` and `t = 1/2` has a pair of entangled states with round-trip rate at most `1/2`. Consequently there is no least reversible class under inclusion, even with the stated closure, LOCC and trace-distance requirements.

The main theorem is `Vienna20.Operational.theorem_one_of_measures`. The Palomar comparison is configured in [comparator.json](comparator.json).

## Further results

- [Tiles PPT entanglement](Vienna20/TilesDensity.lean) and [Bell-pair entanglement](Vienna20/BellDensity.lean).
- [Trace distance](Vienna20/TraceDistance.lean), [local product tomography](Vienna20/TomographyNorm.lean), and [partial trace](Vienna20/PartialTrace.lean).
- [Sampling without replacement](Vienna20/WithoutReplacementTail.lean) and [conditional quantum sampling](Vienna20/QuantumSampling.lean).

## Build

With Lean 4.35.0 and the pinned Mathlib revision:

```sh
lake exe cache get
lake build
```
