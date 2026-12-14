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

public import Vienna20.PhysicalWitnesses

@[expose] public section


namespace Vienna20.Operational
open scoped BigOperators Matrix
open Matrix Finset

noncomputable def bellAmplitude : ℂ := (Real.sqrt (1/2 : ℝ) : ℝ)

noncomputable def bellColumn : Matrix (Wire (2,2)) (Fin 1) ℂ :=
  fun a _ => if a.1 = a.2 then bellAmplitude else 0

noncomputable def bellMatrix : Sq (2,2) := bellColumn * bellColumnᴴ

theorem bell_amplitude_sq : bellAmplitude * star bellAmplitude = 1/2 := by
  change (Real.sqrt (1/2 : ℝ) : ℂ) * (starRingEnd ℂ) (Real.sqrt (1/2 : ℝ) : ℂ) = _
  rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  norm_num

theorem bellMatrix_trace : trace bellMatrix = 1 := by
  unfold trace Matrix.diag bellMatrix
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_unique,
    Fintype.sum_prod_type]
  simp [bellColumn]
  change 2 * (bellAmplitude * star bellAmplitude) = 1
  rw [bell_amplitude_sq]
  norm_num

theorem bellMatrix_gram : Quantum.GramPositive bellMatrix := ⟨1,bellColumn,rfl⟩

theorem basis_sandwich_one {D E : Type*} [Fintype D] [DecidableEq D]
    (Y : Matrix D E ℂ) (d : D) (j : E) :
    (Yᴴ * Quantum.basisColumn d) j () = star (Y d j) := by
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Quantum.basisColumn, mul_ite]

theorem bellMatrix_entangled : ¬ Separable bellMatrix := by
  rintro ⟨r,A,B,h⟩
  let Y : Matrix (Wire (2,2)) (Fin r) ℂ := fun k j => A j k.1 * B j k.2
  have hY : Y * Yᴴ = bellMatrix := h.symm
  have hkernel (v : Matrix (Wire (2,2)) Unit ℂ) (h : bellColumnᴴ * v = 0) : Yᴴ * v = 0 := by
    apply Tiles.gram_kernel Y
    rw [hY, bellMatrix, Matrix.mul_assoc, h, Matrix.mul_zero]
  have hs (d : Wire (2,2)) (h : d.1 ≠ d.2) :
      bellColumnᴴ * Quantum.basisColumn d = 0 := by
    ext j u
    cases u
    simp [basis_sandwich_one, bellColumn, h]
  have hd : bellColumnᴴ * (Quantum.basisColumn ((0,0) : Wire (2,2)) - Quantum.basisColumn ((1,1) : Wire (2,2))) = 0 := by
    ext j u
    cases u
    simp [Matrix.mul_sub, Matrix.sub_apply, basis_sandwich_one, bellColumn]
  have ho (j : Fin r) : Y (0,1) j = 0 := by
    have h := congrArg (fun M : Matrix (Fin r) Unit ℂ => star (M j ()))
      (hkernel (Quantum.basisColumn (0,1)) (hs (0,1) (by decide)))
    simpa only [basis_sandwich_one, star_star, Matrix.zero_apply, star_zero] using h
  have hp (j : Fin r) : Y (1,0) j = 0 := by
    have h := congrArg (fun M : Matrix (Fin r) Unit ℂ => star (M j ()))
      (hkernel (Quantum.basisColumn (1,0)) (hs (1,0) (by decide)))
    simpa only [basis_sandwich_one, star_star, Matrix.zero_apply, star_zero] using h
  have hq (j : Fin r) : Y (0,0) j = Y (1,1) j := by
    have h := congrArg (fun M : Matrix (Fin r) Unit ℂ => star (M j ())) (hkernel _ hd)
    simp only [Matrix.mul_sub, Matrix.sub_apply, basis_sandwich_one, star_sub, star_star,
      Matrix.zero_apply, star_zero] at h
    exact sub_eq_zero.mp h
  have h00 (j : Fin r) : Y (0,0) j = 0 := by
    have hm : Y (0,0) j * Y (1,1) j = Y (0,1) j * Y (1,0) j := by dsimp [Y]; ring
    rw [← hq j, ho j, hp j, zero_mul, mul_eq_zero] at hm
    exact hm.elim id id
  have hz : Y = 0 := by
    ext ⟨i,j⟩ k
    fin_cases i <;> fin_cases j
    · exact h00 k
    · exact ho k
    · exact hp k
    · exact (hq k).symm.trans (h00 k)
  have htr := congrArg Matrix.trace hY
  rw [hz, Matrix.zero_mul, Matrix.trace_zero, bellMatrix_trace] at htr
  exact zero_ne_one htr

noncomputable def bellState : Entangled :=
  ⟨⟨(2,2),⟨bellMatrix,bellMatrix_gram,bellMatrix_trace⟩⟩,bellMatrix_entangled⟩

end Vienna20.Operational
