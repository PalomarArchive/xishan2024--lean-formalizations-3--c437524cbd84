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

public import Vienna20.PPTWitness
public import Vienna20.ProductTomography

@[expose] public section


namespace Vienna20.Tiles
open Matrix Finset
open scoped BigOperators Matrix
open Vienna20.Quantum

theorem sum_ix {R : Type*} [AddCommMonoid R] (f : Ix → R) :
    ∑ k : Ix, f k =
      f (0,0) + f (0,1) + f (0,2) + f (1,0) + f (1,1) + f (1,2) +
        f (2,0) + f (2,1) + f (2,2) := by
  rw [sum_prod_type_explicit]
  simp [Fin.sum_univ_succ, add_assoc]

theorem Q_gram_sum (a b : Ix) : ∑ k : Ix, Q k a * Q k b = 18 * Q a b := by
  simpa [sum_ix, sum9] using Q_gram a b

noncomputable def tilesDensity : Matrix Ix Ix ℂ := fun a b => (Q a b : ℂ) / 72

theorem tilesDensity_trace : trace tilesDensity = 1 := by
  have hs : (∑ a : Ix, Q a a) = 72 := by simpa [sum_ix, sum9] using Q_trace
  have hi : (∑ a : Ix, (Q a a : ℂ)) = 72 := by exact_mod_cast hs
  unfold trace Matrix.diag tilesDensity
  rw [← sum_div, hi]
  norm_num

theorem tilesDensity_ppt (a b : Ix) :
    tilesDensity (a.1,b.2) (b.1,a.2) = tilesDensity a b := by
  simp [tilesDensity, Q_partial_transpose]

theorem tilesDensity_gram : GramPositive tilesDensity := by
  let e : Ix ≃ Fin 9 := finProdFinEquiv
  let H : Matrix Ix (Fin 9) ℂ := fun a k => (Q a (e.symm k) : ℂ) / 36
  refine ⟨9,H,?_⟩
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  dsimp only [H]
  have hr (k : Fin 9) : star ((Q b (e.symm k) : ℂ) / 36) = (Q b (e.symm k) : ℂ) / 36 := by
    simp
  simp only [hr]
  rw [← e.sum_comp (fun k : Fin 9 => ((Q a (e.symm k) : ℂ) / 36) * ((Q b (e.symm k) : ℂ) / 36))]
  simp only [Equiv.symm_apply_apply, div_mul_div_comm]
  rw [← sum_div]
  have hq : (∑ k : Ix, (Q a k : ℂ) * (Q b k : ℂ)) = 18 * (Q a b : ℂ) := by
    have h := Q_gram_sum a b
    simp_rw [Q_symmetric a, Q_symmetric b]
    exact_mod_cast h
  rw [hq, tilesDensity]
  ring

def tilesColumn (i : Fin 5) : Matrix Ix Unit ℂ := fun k _ => (w i k : ℂ)

theorem tilesDensity_kills (i : Fin 5) : tilesDensity * tilesColumn i = 0 := by
  ext a u
  have hs : (∑ b : Ix, Q a b * w i b) = 0 := by simpa [sum_ix, sum9] using Q_kills_tiles a i
  have hi : (∑ b : Ix, (Q a b : ℂ) * (w i b : ℂ)) = 0 := by exact_mod_cast hs
  simp only [Matrix.mul_apply, tilesDensity, tilesColumn, div_mul_eq_mul_div, Matrix.zero_apply]
  rw [← sum_div, hi, zero_div]


/-- A finite conic sum of rank-one projectors onto product vectors.
The nonnegative convex weights may be absorbed into the columns. -/
def ProductGram (X : Matrix Ix Ix ℂ) : Prop :=
  ∃ r : ℕ, ∃ A B : Fin r → Fin 3 → ℂ,
    let Y : Matrix Ix (Fin r) ℂ := fun k j => A j k.1 * B j k.2
    X = Y *
      Yᴴ

theorem gram_kernel {D E : Type*} [Fintype D] [Fintype E]
    (M : Matrix D E ℂ) (v : Matrix D Unit ℂ) (h : M * Mᴴ * v = 0) :
    Mᴴ * v = 0 := by
  let z := Mᴴ * v
  have hz : zᴴ * z = 0 := by
    unfold z
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc M Mᴴ v, h, Matrix.mul_zero]
  have hc : ∑ i : E, Complex.normSq (z i ()) = 0 := by
    have hp := congrArg (fun M : Matrix Unit Unit ℂ => (M () ()).re) hz
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum,
      Matrix.zero_apply, Complex.zero_re] at hp
    have he (x : ℂ) : (x * star x).re = Complex.normSq x := by
      change (x * (starRingEnd ℂ) x).re = _
      rw [Complex.mul_conj, Complex.ofReal_re]
    simpa only [mul_comm (star _), he] using hp
  ext i u
  have hi := (sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ (univ : Finset E)) =>
    Complex.normSq_nonneg (z i ()))).mp hc i (mem_univ i)
  cases u
  exact Complex.normSq_eq_zero.mp hi

theorem tilesColumn_product_pairing (i : Fin 5) (a b : Fin 3 → ℂ) :
    ∑ k : Ix, ((w i k : ℂ) * (a k.1 * b k.2)) = pairing i a * pairing (perm i) b := by
  rw [sum_prod_type_explicit]
  simp only [w, Int.cast_mul, pairing, dot3]
  simp [Fin.sum_univ_succ]
  ring

theorem tilesDensity_not_productGram : ¬ ProductGram tilesDensity := by
  rintro ⟨r,A,B,h⟩
  let Y : Matrix Ix (Fin r) ℂ := fun k j => A j k.1 * B j k.2
  have he : tilesDensity = Y * Yᴴ := h
  have hk (i : Fin 5) : Yᴴ * tilesColumn i = 0 :=
    gram_kernel Y (tilesColumn i) (he ▸ tilesDensity_kills i)
  have hh (i : Fin 5) (j : Fin r) :
      pairing i (A j) * pairing (perm i) (B j) = 0 := by
    rw [← tilesColumn_product_pairing]
    have hj := congrArg (fun M : Matrix (Fin r) Unit ℂ => star (M j ())) (hk i)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at hj
    simpa only [Matrix.zero_apply,
      star_zero, star_sum, StarMul.star_mul, star_star, tilesColumn, Y, star_intCast] using hj
  have hy : Y = 0 := by
    ext ⟨i,k⟩ j
    by_cases ha : A j = 0
    · simp [Y, ha]
    · by_cases hb : B j = 0
      · simp [Y,hb]
      · obtain ⟨m,hm⟩ := tiles_unextendible (A j) (B j) ha hb
        exact False.elim (hm (hh m j))
  rw [hy, Matrix.zero_mul] at he
  have hz := congrArg Matrix.trace he
  rw [tilesDensity_trace, Matrix.trace_zero] at hz
  exact one_ne_zero hz

theorem tiles_is_PPT_entangled :
    GramPositive tilesDensity ∧ trace tilesDensity = 1 ∧
      (∀ a b : Ix, tilesDensity (a.1,b.2) (b.1,a.2) = tilesDensity a b) ∧
      ¬ ProductGram tilesDensity :=
  ⟨tilesDensity_gram, tilesDensity_trace, tilesDensity_ppt, tilesDensity_not_productGram⟩

end Vienna20.Tiles
