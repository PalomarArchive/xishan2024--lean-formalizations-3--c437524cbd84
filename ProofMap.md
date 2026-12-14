# Proof map

The numbering below follows the [research note](https://doi.org/10.5281/zenodo.25183300).

| Paper | Lean |
| --- | --- |
| Theorem 1: full statement | [Vienna20.lean](Vienna20.lean): `Vienna20.Operational.theorem_one_of_measures`. The statement includes the rate formula for all finite-dimensional bipartite entangled pairs, closure and LOCC inclusion, the round-trip bound, and nonexistence of a least class in the unrestricted, uniformly non-entangling, and closure-/LOCC-restricted collections. |
| Concrete classes, rate formula and round-trip bound | [Vienna20.lean](Vienna20.lean): `Vienna20.Operational.concrete_currency_classes` identifies the family as `fun t => currencyClass (interpolate E_sq R^∞ t)`. [OperationalGain.lean](Vienna20/OperationalGain.lean) defines class membership by uniform gain and trace-distance bounds. [ProtocolTheory.lean](Vienna20/ProtocolTheory.lean) proves `class_formula` and `separate_classes`. [Entanglement.lean](Vienna20/Entanglement.lean) proves the required properties of squashed entanglement and regularized Rains relative entropy. |
| PPT entangled state and the Bell pair | [TilesDensity.lean](Vienna20/TilesDensity.lean): `Vienna20.Tiles.tiles_is_PPT_entangled`; [BellDensity.lean](Vienna20/BellDensity.lean): `Vienna20.Operational.bellMatrix_entangled`. |
| Witness values | [Vienna20.lean](Vienna20.lean): `Vienna20.Operational.witness_values`. On the Bell pair both measures equal 1; on the Tiles PPT entangled state regularized Rains relative entropy equals 0. |
| Trace distance and local tomography | [TraceDistance.lean](Vienna20/TraceDistance.lean): `Vienna20.Operational.traceDistance_eq_effectDistance` and `Vienna20.Operational.traceDistance_contracts`; [TomographyNorm.lean](Vienna20/TomographyNorm.lean): `Vienna20.Operational.traceDistance_tomography_bound`. |
| Correlated inputs, sampling and conditioning | [WithoutReplacementTail.lean](Vienna20/WithoutReplacementTail.lean), [ConditionalTest.lean](Vienna20/ConditionalTest.lean), [QuantumSampling.lean](Vienna20/QuantumSampling.lean). |
| Physical achievability, converse and closure of the constructed classes | [ProtocolTheory.lean](Vienna20/ProtocolTheory.lean): `operational_rates` and `currency_eligible`. |
