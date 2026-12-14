# No least class of operations for reversible entanglement manipulation

Yu-Xuan Zhang, [No least class of operations for reversible entanglement manipulation](https://doi.org/10.5281/zenodo.25183300).

[Proof map](ProofMap.md)

## Theorem 1: Reversible classes and the inclusion order

For each `0 ≤ t < 1`, the theorem identifies the concrete class `currencyClass (interpolate E_sq R^∞ t)`. Its membership conditions are vanishing gain in the interpolated measure and vanishing trace-distance error on separable inputs, both uniform over arbitrary finite local spectators. The class contains LOCC sequences and is closed under finite serial and parallel composition, adjoining local spectators, and shared random mixtures. Its optimal conversion rates are the ratios of the interpolated measure for every pair of finite-dimensional bipartite entangled states, pure or mixed.

Every common subclass of the classes at `t = 0` and `t = 1/2` has a pair of entangled states with round-trip rate at most `1/2`. There is no least reversible class under inclusion among all reversible classes, among the uniformly asymptotically non-entangling classes, or among the classes also subject to the stated closure and LOCC requirements.

[Comparator targets](comparator.json):

- `Vienna20.Operational.theorem_one_of_measures`: Theorem 1, including all three no-least conclusions.
- `Vienna20.Operational.concrete_currency_classes`: rate formula and round-trip bound for the specified operational family.
- `Vienna20.Operational.witness_values`: the Bell pair has squashed entanglement and regularized Rains relative entropy both equal to 1; the Tiles PPT entangled state has regularized Rains relative entropy 0.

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
