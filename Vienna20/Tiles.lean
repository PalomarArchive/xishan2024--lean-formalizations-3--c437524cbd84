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

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.Ring

@[expose] public section


/-! Exact coordinate checks for the Tiles directions used in Vienna #20.
This module proves unextendibility. The density operator and its partial transpose
are handled in `PPTWitness` and `TilesDensity`. -/

namespace Vienna20.Tiles

def V : Fin 5 → Fin 3 → ℤ :=
  ![![1, 0, 0], ![1, -1, 0], ![0, 0, 1], ![0, 1, -1], ![1, 1, 1]]

def perm : Fin 5 → Fin 5 := ![1, 2, 3, 0, 4]

def det3 {R : Type*} [CommRing R] (a b c : Fin 3 → R) : R :=
  a 0 * (b 1 * c 2 - b 2 * c 1) -
    a 1 * (b 0 * c 2 - b 2 * c 0) +
    a 2 * (b 0 * c 1 - b 1 * c 0)

def dot3 {R : Type*} [CommRing R] (a b : Fin 3 → R) : R :=
  a 0 * b 0 + a 1 * b 1 + a 2 * b 2

theorem every_three_det_nonzero :
    ∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k → det3 (V i) (V j) (V k) ≠ 0 := by
  decide

theorem perm_injective : Function.Injective perm := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

theorem product_orthogonal :
    ∀ i j : Fin 5, i ≠ j →
      dot3 (V i) (V j) * dot3 (V (perm i)) (V (perm j)) = 0 := by
  decide

theorem all_directions_nonzero : ∀ i : Fin 5, ∃ j, V i j ≠ 0 := by
  decide

def pairing (i : Fin 5) (x : Fin 3 → ℂ) : ℂ :=
  dot3 (fun l => (V i l : ℂ)) x

/-- A nonzero determinant and three vanishing row pairings force x = 0. -/
theorem cramer_zero {R : Type*} [Field R] (a b c x : Fin 3 → R)
    (hd : det3 a b c ≠ 0) (ha : dot3 a x = 0)
    (hb : dot3 b x = 0) (hc : dot3 c x = 0) : x = 0 := by
  funext i
  change x i = 0
  apply (mul_eq_zero.mp (show det3 a b c * x i = 0 from ?_)).resolve_left hd
  have h₀ : det3 a b c * x 0 =
      (b 1 * c 2 - b 2 * c 1) * dot3 a x +
      (a 2 * c 1 - a 1 * c 2) * dot3 b x +
      (a 1 * b 2 - a 2 * b 1) * dot3 c x := by
    unfold det3 dot3; ring
  have h₁ : det3 a b c * x 1 =
      (b 2 * c 0 - b 0 * c 2) * dot3 a x +
      (a 0 * c 2 - a 2 * c 0) * dot3 b x +
      (a 2 * b 0 - a 0 * b 2) * dot3 c x := by
    unfold det3 dot3; ring
  have h₂ : det3 a b c * x 2 =
      (b 0 * c 1 - b 1 * c 0) * dot3 a x +
      (a 1 * c 0 - a 0 * c 1) * dot3 b x +
      (a 0 * b 1 - a 1 * b 0) * dot3 c x := by
    unfold det3 dot3; ring
  fin_cases i
  · simpa [ha, hb, hc] using h₀
  · simpa [ha, hb, hc] using h₁
  · simpa [ha, hb, hc] using h₂

theorem annihilator_card_le_two (x : Fin 3 → ℂ) (hx : x ≠ 0)
    (f : Fin 5 → Fin 5) (hf : Function.Injective f) :
    ((Finset.univ : Finset (Fin 5)).filter (fun i => pairing (f i) x = 0)).card ≤ 2 := by
  classical
  by_contra! h
  obtain ⟨i, j, k, hi, hj, hk, hij, hik, hjk⟩ := Finset.two_lt_card_iff.mp h
  have hInt := every_three_det_nonzero (f i) (f j) (f k)
    (fun q => hij (hf q)) (fun q => hik (hf q)) (fun q => hjk (hf q))
  have hComplex : det3 (fun l => (V (f i) l : ℂ))
      (fun l => (V (f j) l : ℂ)) (fun l => (V (f k) l : ℂ)) ≠ 0 := by
    unfold det3 at *
    dsimp only
    exact_mod_cast hInt
  exact hx (cramer_zero _ _ _ _ hComplex (Finset.mem_filter.mp hi).2
    (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hk).2)

/-- No nonzero product vector is orthogonal to all five Tiles directions.
All listed coordinates are real, so pairing is the usual bra-ket pairing
with the listed vector in the bra. Unit normalization does not change zero. -/
theorem tiles_unextendible (x y : Fin 3 → ℂ) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ i : Fin 5, pairing i x * pairing (perm i) y ≠ 0 := by
  classical
  by_contra! h
  let A := (Finset.univ : Finset (Fin 5)).filter (fun i => pairing i x = 0)
  let B := (Finset.univ : Finset (Fin 5)).filter (fun i => pairing (perm i) y = 0)
  have hA : A.card ≤ 2 := annihilator_card_le_two x hx id (fun _ _ q => q)
  have hB : B.card ≤ 2 := annihilator_card_le_two y hy perm perm_injective
  have hh : (Finset.univ : Finset (Fin 5)) ⊆ A ∪ B := by
    intro i hi
    rcases (@mul_eq_zero ℂ _ (@IsDomain.to_noZeroDivisors ℂ Complex.instSemiring (@Field.isDomain ℂ Complex.instField)) _ _).mp (h i) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, h⟩)
  have hfive : 5 ≤ (A ∪ B).card := by
    simpa using Finset.card_le_card hh
  have hsum := Finset.card_union_le A B
  exact (Nat.not_succ_le_self 4) (hfive.trans (hsum.trans (Nat.add_le_add hA hB)))

end Vienna20.Tiles
