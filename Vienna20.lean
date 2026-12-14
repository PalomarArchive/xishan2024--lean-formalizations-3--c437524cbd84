module

public import Vienna20.RateSeparation
public import Vienna20.SamplingBudget
public import Vienna20.AsymptoticBounds
public import Vienna20.Tiles
public import Vienna20.PPTWitness
public import Vienna20.QuantumChannel
public import Vienna20.MeasurePrepare
public import Vienna20.WithoutReplacement
public import Vienna20.WithoutReplacementTail
public import Vienna20.SampleRemainder
public import Vienna20.ConditionalTest
public import Vienna20.BornLink
public import Vienna20.QuantumSampling
public import Vienna20.LocalTomography
public import Vienna20.SamplingCutoff
public import Vienna20.ProductTomography
public import Vienna20.TilesDensity
public import Vienna20.OperationalModel
public import Vienna20.PhysicalWitnesses
public import Vienna20.OperationalGain
public import Vienna20.BellDensity
public import Vienna20.ChannelComposition
public import Vienna20.EffectDistance
public import Vienna20.TraceDual
public import Vienna20.TraceDistance

public import Vienna20.TomographyNorm
public import Vienna20.TensorPowerState
public import Vienna20.PartialTrace
public import Vienna20.ProtocolTheory
public import Vienna20.Entanglement

@[expose] public section

namespace Vienna20.Operational
noncomputable section

def TheoremOne : Prop := FamilyTheorem squashedEntanglement regularizedRains

theorem theorem_one_of_measures : TheoremOne :=
  family_theorem Squash.squashed_measure Rains.rains_measure Faith.squashed_faithful squashed_bell regularizedRains_bell regularizedRains_tiles

/-- The classes witnessing Theorem 1 are the operational classes defined by
uniform gain and separability-error bounds for the interpolated measures. -/
theorem concrete_currency_classes :
    ClassFormula squashedEntanglement regularizedRains
      (fun t => currencyClass (interpolate squashedEntanglement regularizedRains t)) ∧
    Separation (fun t => currencyClass (interpolate squashedEntanglement regularizedRains t)) := by
  have hc := class_formula Squash.squashed_measure Rains.rains_measure Faith.squashed_faithful
  exact ⟨hc, separate_classes hc Faith.squashed_faithful squashed_bell regularizedRains_bell regularizedRains_tiles⟩

theorem witness_values :
    squashedEntanglement bellState.val = 1 ∧ regularizedRains bellState.val = 1 ∧
      regularizedRains tilesState.val = 0 :=
  ⟨squashed_bell,regularizedRains_bell,regularizedRains_tiles⟩

end
end Vienna20.Operational
