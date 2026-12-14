module
public import Lean
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.Order.Group
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.ByContra
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.GCongr
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Tactic.Module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Topology.Sion
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

public import Vienna20.OperationalGain

@[expose] public section


namespace Vienna20.Operational
open scoped BigOperators Matrix
open Matrix Finset
variable {d i o m : Dim}

theorem kraus_product_complete {α β : Type*} [Fintype α] [Fintype β]
    (K : α → Matrix (Wire m) (Wire i) ℂ) (L : β → Matrix (Wire o) (Wire m) ℂ)
    (hK : (∑ a, (K a)ᴴ*K a) = 1) (hL : (∑ a, (L a)ᴴ*L a) = 1) :
    (∑ a : α × β, (L a.2 * K a.1)ᴴ * (L a.2 * K a.1)) = 1 := by
  rw [Fintype.sum_prod_type]
  have h (k : α) (l : β) :
      (L l * K k)ᴴ * (L l * K k) = (K k)ᴴ * ((L l)ᴴ * L l) * K k := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  simp_rw [h]
  calc
    _ = ∑ k, (K k)ᴴ * (∑ l, (L l)ᴴ * L l) * K k := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Matrix.mul_sum, Matrix.sum_mul]
    _ = 1 := by rw [hL]; simpa only [Matrix.mul_one] using hK

theorem kraus_product_action {α β : Type*} [Fintype α] [Fintype β]
    (K : α → Matrix (Wire m) (Wire i) ℂ) (L : β → Matrix (Wire o) (Wire m) ℂ) (X : Sq i) :
    Quantum.krausMap L (Quantum.krausMap K X) =
      Quantum.krausMap (fun a : α × β => L a.2 * K a.1) X := by
  unfold Quantum.krausMap
  rw [Fintype.sum_prod_type, sum_comm]
  simp_rw [Matrix.mul_sum, Matrix.sum_mul, conjTranspose_mul, Matrix.mul_assoc]

def Channel.serial (L : Channel m o) (K : Channel i m) : Channel i o where
  action := L.action.comp K.action
  cptp := by
    obtain ⟨r,K,hK,haK⟩ := K.cptp
    obtain ⟨s,L,hL,haL⟩ := L.cptp
    let e : Fin r × Fin s ≃ Fin (r*s) := finProdFinEquiv
    let A : Fin r × Fin s → Matrix (Wire o) (Wire i) ℂ := fun j => L j.2 * K j.1
    refine ⟨r*s,A ∘ e.symm,?_ ,?_⟩
    · exact (e.symm.sum_comp (fun a => (A a)ᴴ * A a)).trans (kraus_product_complete K L hK hL)
    · intro X
      simp only [LinearMap.comp_apply, haK, haL, kraus_product_action]
      exact (e.symm.sum_comp fun a => A a * X * (A a)ᴴ).symm

theorem split_join {d s : Dim} (a : Wire d × Wire s) :
    splitWire (d:=d) (s:=s) (joinWire a) = a :=
  (splitWireEquiv d s).apply_symm_apply a

theorem serial_withSpectators (L : Channel m o) (K : Channel i m) (s : Dim)
    (X : Sq (tensorDim i s)) :
    (L.serial K).withSpectators s X = L.withSpectators s (K.withSpectators s X) := by
  ext a b
  simp only [Channel.withSpectators, Channel.serial, split_join]
  rfl

theorem serial_mapDensityWithSpectators (L : Channel m o) (K : Channel i m) (s : Dim)
    (X : Density (tensorDim i s)) :
    (L.serial K).mapDensityWithSpectators s X =
      L.mapDensityWithSpectators s (K.mapDensityWithSpectators s X) := by
  cases X
  simp only [Channel.mapDensityWithSpectators, serial_withSpectators]

theorem serial_pointwise_gain (E : EntanglementFunctional) (L : Channel m o) (K : Channel i m)
    (s : Dim) (X : Density (tensorDim i s)) (ε₁ ε₂ : ℝ)
    (hK : E ⟨_,K.mapDensityWithSpectators s X⟩ - E ⟨_,X⟩ ≤ ε₁)
    (hL : E ⟨_,L.mapDensityWithSpectators s (K.mapDensityWithSpectators s X)⟩ -
      E ⟨_,K.mapDensityWithSpectators s X⟩ ≤ ε₂) :
    E ⟨_,(L.serial K).mapDensityWithSpectators s X⟩ - E ⟨_,X⟩ ≤ ε₁+ε₂ := by
  rw [serial_mapDensityWithSpectators]
  linarith

end Vienna20.Operational
